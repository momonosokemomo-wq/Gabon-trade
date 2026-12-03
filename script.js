(() => {
  const chartElement = document.getElementById("chart");
  const overlay = document.getElementById("zone-overlay");
  const statusElement = document.getElementById("status");
  const planDetailsElement = document.getElementById("plan-details");
  const detectedZonesElement = document.getElementById("detected-zones");
  const zonesCountElement = document.getElementById("zones-count");
  const analysisStepsElement = document.getElementById("analysis-steps");
  const strategySignalElement = document.getElementById("strategy-signal");
  const screenshotInput = document.getElementById("chart-screenshot");
  const analyzeImageButton = document.getElementById("analyze-image-button");
  const downloadAnnotatedButton = document.getElementById("download-annotated-button");
  const capturesElement = document.getElementById("chart-captures");
  const imageAnalysisResultsElement = document.getElementById("image-analysis-results");
  const annotatedImageOutput = document.getElementById("annotated-image-output");
  const annotatedImagePreview = document.getElementById("annotated-image-preview");
  const annotatedImageDownload = document.getElementById("annotated-image-download");
  const feedForm = document.getElementById("feed-controls");
  const appIdInput = document.getElementById("app-id");
  const symbolInput = document.getElementById("symbol");
  const connectButton = document.getElementById("connect-button");
  const disconnectButton = document.getElementById("disconnect-button");
  const ANALYSIS_TIMEFRAMES = [
    { key: "h1", label: "H1", granularity: 3600, requestId: 101 },
    { key: "m30", label: "M30", granularity: 1800, requestId: 102 },
    { key: "m15", label: "M15", granularity: 900, requestId: 103 },
    { key: "m5", label: "M5", granularity: 300, requestId: 104 },
  ];
  const STEP_TITLES = {
    h1: "Tendance",
    m30: "Confirmation",
    m15: "Zone de précision",
    m5: "Déclencheur",
  };
  const candlesByTimeframe = {
    h1: [],
    m30: [],
    m15: [],
    m5: [],
  };
  let candleSeries = null;
  const candles = candlesByTimeframe.m5;
  let chart = null;
  let socket = null;
  let reconnectTimer = null;
  let connectionTimeout = null;
  let connectionGeneration = 0;
  let reconnectAttempt = 0;
  let shouldReconnect = false;
  let hasLiveCandleUpdate = false;
  let zones = [];
  let tradePlan = null;
  let connectionConfig = null;
  let loadedTimeframes = new Set();
  let screenshotPreviewUrl = null;
  let annotatedImageUrl = null;
  let imageAnalysisGeneration = 0;
  let analyzedImageZones = [];
  let analyzedImageEvents = [];
  let analyzedImageDimensions = null;

  function setStatus(message, isError = false) {
    statusElement.textContent = message;
    statusElement.dataset.error = String(isError);
  }

  function round(value) {
    return Number(value.toFixed(8));
  }

  function detectFairValueGaps(candles) {
    const gaps = [];

    for (let index = 2; index < candles.length; index += 1) {
      const left = candles[index - 2];
      const middle = candles[index - 1];
      const right = candles[index];

      if (middle.close > middle.open && right.low > left.high) {
        gaps.push({
          type: "bullish",
          startTime: middle.time,
          endTime: right.time,
          low: left.high,
          high: right.low,
        });
      } else if (middle.close < middle.open && right.high < left.low) {
        gaps.push({
          type: "bearish",
          startTime: middle.time,
          endTime: right.time,
          low: right.high,
          high: left.low,
        });
      }
    }

    return gaps;
  }

  function detectOrderBlocks(candles, swingLength = 2, lookback = 5, atrPeriod = 14, displacementMultiplier = 1.5) {
    const blocks = [];
    const swingHighs = [];
    const swingLows = [];

    for (let index = swingLength; index < candles.length - swingLength; index += 1) {
      let isSwingHigh = true;
      let isSwingLow = true;

      for (let offset = 1; offset <= swingLength; offset += 1) {
        if (candles[index].high <= candles[index - offset].high
          || candles[index].high <= candles[index + offset].high) isSwingHigh = false;
        if (candles[index].low >= candles[index - offset].low
          || candles[index].low >= candles[index + offset].low) isSwingLow = false;
      }

      if (isSwingHigh) swingHighs.push(index);
      if (isSwingLow) swingLows.push(index);
    }

    for (let index = atrPeriod + 1; index < candles.length; index += 1) {
      const candle = candles[index];
      const bodySize = Math.abs(candle.close - candle.open);
      const atr = averageTrueRange(candles, index, atrPeriod);
      const lastConfirmedSwingHigh = latestConfirmedSwing(swingHighs, index, swingLength);
      const lastConfirmedSwingLow = latestConfirmedSwing(swingLows, index, swingLength);
      const crossedSwingHigh = lastConfirmedSwingHigh !== null
        && candle.close > candles[lastConfirmedSwingHigh].high
        && candles[index - 1].close <= candles[lastConfirmedSwingHigh].high;
      const crossedSwingLow = lastConfirmedSwingLow !== null
        && candle.close < candles[lastConfirmedSwingLow].low
        && candles[index - 1].close >= candles[lastConfirmedSwingLow].low;
      const bullishDisplacement = crossedSwingHigh
        && candle.close > candle.open
        && bodySize >= atr * displacementMultiplier;
      const bearishDisplacement = crossedSwingLow
        && candle.close < candle.open
        && bodySize >= atr * displacementMultiplier;

      if (!bullishDisplacement && !bearishDisplacement) continue;

      const direction = bullishDisplacement ? "bullish" : "bearish";
      const searchStart = Math.max(0, index - lookback);
      let originIndex = -1;

      for (let candidate = index - 1; candidate >= searchStart; candidate -= 1) {
        const origin = candles[candidate];
        const isOppositeCandle = direction === "bullish"
          ? origin.close < origin.open
          : origin.close > origin.open;
        if (isOppositeCandle) {
          originIndex = candidate;
          break;
        }
      }

      if (originIndex === -1) continue;
      const origin = candles[originIndex];
      blocks.push({
        type: direction,
        startTime: origin.time,
        endTime: candle.time,
        low: origin.low,
        high: origin.high,
        bosLevel: direction === "bullish"
          ? candles[lastConfirmedSwingHigh].high
          : candles[lastConfirmedSwingLow].low,
      });
    }

    return blocks;
  }

  function latestConfirmedSwing(swings, currentIndex, confirmationBars) {
    for (let index = swings.length - 1; index >= 0; index -= 1) {
      if (swings[index] + confirmationBars < currentIndex) return swings[index];
    }
    return null;
  }

  function averageTrueRange(candles, endExclusive, period) {
    let total = 0;
    for (let index = endExclusive - period; index < endExclusive; index += 1) {
      const candle = candles[index];
      const previousClose = candles[index - 1].close;
      total += Math.max(
        candle.high - candle.low,
        Math.abs(candle.high - previousClose),
        Math.abs(candle.low - previousClose),
      );
    }
    return total / period;
  }

  function getClosedCandles(sourceCandles, granularity) {
    if (!sourceCandles.length) return [];
    const lastCandle = sourceCandles[sourceCandles.length - 1];
    const currentTime = Math.floor(Date.now() / 1000);
    return lastCandle.time + granularity > currentTime
      ? sourceCandles.slice(0, -1)
      : sourceCandles;
  }

  function findSwingPoints(sourceCandles, swingLength = 2) {
    const highs = [];
    const lows = [];

    for (let index = swingLength; index < sourceCandles.length - swingLength; index += 1) {
      let isSwingHigh = true;
      let isSwingLow = true;

      for (let offset = 1; offset <= swingLength; offset += 1) {
        if (sourceCandles[index].high <= sourceCandles[index - offset].high
          || sourceCandles[index].high <= sourceCandles[index + offset].high) isSwingHigh = false;
        if (sourceCandles[index].low >= sourceCandles[index - offset].low
          || sourceCandles[index].low >= sourceCandles[index + offset].low) isSwingLow = false;
      }

      if (isSwingHigh) highs.push({ index, price: sourceCandles[index].high });
      if (isSwingLow) lows.push({ index, price: sourceCandles[index].low });
    }

    return { highs, lows };
  }

  function analyzeStructure(sourceCandles) {
    const swingLength = 2;
    const { highs, lows } = findSwingPoints(sourceCandles, swingLength);
    let highCursor = 0;
    let lowCursor = 0;
    let activeHigh = null;
    let activeLow = null;
    let lastBreak = null;

    for (let index = 1; index < sourceCandles.length; index += 1) {
      while (highCursor < highs.length && highs[highCursor].index + swingLength < index) {
        activeHigh = highs[highCursor];
        highCursor += 1;
      }
      while (lowCursor < lows.length && lows[lowCursor].index + swingLength < index) {
        activeLow = lows[lowCursor];
        lowCursor += 1;
      }

      const previous = sourceCandles[index - 1];
      const current = sourceCandles[index];
      if (activeHigh && previous.close <= activeHigh.price && current.close > activeHigh.price) {
        lastBreak = { direction: "bullish", index, level: activeHigh.price };
      }
      if (activeLow && previous.close >= activeLow.price && current.close < activeLow.price) {
        lastBreak = { direction: "bearish", index, level: activeLow.price };
      }
    }

    const higherHighs = highs.length >= 2 && highs[highs.length - 1].price > highs[highs.length - 2].price;
    const higherLows = lows.length >= 2 && lows[lows.length - 1].price > lows[lows.length - 2].price;
    const lowerHighs = highs.length >= 2 && highs[highs.length - 1].price < highs[highs.length - 2].price;
    const lowerLows = lows.length >= 2 && lows[lows.length - 1].price < lows[lows.length - 2].price;
    const swingBias = higherHighs && higherLows
      ? "bullish"
      : lowerHighs && lowerLows
        ? "bearish"
        : "neutral";

    return {
      direction: lastBreak ? lastBreak.direction : swingBias,
      source: lastBreak ? "cassure de structure" : "structure des swings",
      lastBreak,
    };
  }

  function findLiquiditySweep(sourceCandles, direction, endIndex, lookback = 10, maxAge = 12) {
    const firstIndex = Math.max(lookback, endIndex - maxAge);

    for (let index = endIndex - 1; index >= firstIndex; index -= 1) {
      const candle = sourceCandles[index];
      const previousCandles = sourceCandles.slice(index - lookback, index);
      if (direction === "bullish") {
        const priorLow = Math.min(...previousCandles.map((item) => item.low));
        if (candle.low < priorLow && candle.close > priorLow) return index;
      } else {
        const priorHigh = Math.max(...previousCandles.map((item) => item.high));
        if (candle.high > priorHigh && candle.close < priorHigh) return index;
      }
    }

    return -1;
  }

  function findM5EntryTrigger(sourceCandles, direction) {
    if (sourceCandles.length < 20) return null;
    const structure = analyzeStructure(sourceCandles);
    const event = structure.lastBreak;
    const latestIndex = sourceCandles.length - 1;
    if (!event || event.direction !== direction || event.index < latestIndex - 2) return null;

    const candle = sourceCandles[event.index];
    const atr = averageTrueRange(sourceCandles, event.index, 14);
    const body = Math.abs(candle.close - candle.open);
    const correctBody = direction === "bullish"
      ? candle.close > candle.open
      : candle.close < candle.open;
    if (!Number.isFinite(atr) || !correctBody || body < atr * 1.2) return null;

    const sweepIndex = findLiquiditySweep(sourceCandles, direction, event.index);
    if (sweepIndex === -1) return null;

    return { event, sweepIndex };
  }

  function findM15SetupZone(sourceCandles, direction) {
    if (sourceCandles.length < 20) return { activeZones: [], setupZone: null };
    const detectedZones = [
      ...detectFairValueGaps(sourceCandles).map((zone) => ({ ...zone, kind: "fvg", timeframe: "M15" })),
      ...detectOrderBlocks(sourceCandles).map((zone) => ({ ...zone, kind: "order-block", timeframe: "M15" })),
    ];
    const activeZones = filterUnmitigatedZones(detectedZones, sourceCandles);
    const lastClose = sourceCandles[sourceCandles.length - 1].close;
    const atr = sourceCandles.length > 15
      ? averageTrueRange(sourceCandles, sourceCandles.length, 14)
      : 0;
    const eligibleZones = activeZones
      .filter((zone) => direction === "neutral" || zone.type === direction)
      .filter((zone) => {
        const distance = lastClose < zone.low
          ? zone.low - lastClose
          : lastClose > zone.high
            ? lastClose - zone.high
            : 0;
        const validSide = direction === "neutral"
          || (direction === "bullish" && lastClose >= zone.low)
          || (direction === "bearish" && lastClose <= zone.high);
        return validSide && distance <= atr * 0.75;
      });

    return {
      activeZones,
      setupZone: eligibleZones.reduce((latest, candidate) => (
        !latest || candidate.endTime > latest.endTime ? candidate : latest
      ), null),
    };
  }

  function renderAnalysisSteps(stages, signal) {
    analysisStepsElement.replaceChildren();

    for (const stage of stages) {
      const item = document.createElement("li");
      item.className = "analysis-step";
      item.dataset.state = stage.state;
      const timeframe = document.createElement("span");
      timeframe.className = "step-timeframe";
      timeframe.textContent = `${stage.label} · ${stage.title}`;
      const detail = document.createElement("span");
      detail.className = "step-detail";
      detail.textContent = stage.detail;
      item.append(timeframe, detail);
      analysisStepsElement.appendChild(item);
    }

    strategySignalElement.textContent = signal.message;
    strategySignalElement.dataset.state = signal.state;
  }

  function renderScreenshotPreview(file) {
    imageAnalysisGeneration += 1;
    if (screenshotPreviewUrl) {
      URL.revokeObjectURL(screenshotPreviewUrl);
      screenshotPreviewUrl = null;
    }

    capturesElement.replaceChildren();
    imageAnalysisResultsElement.replaceChildren();
    annotatedImageOutput.hidden = true;
    annotatedImagePreview.removeAttribute("src");
    annotatedImageDownload.removeAttribute("href");
    if (annotatedImageUrl) {
      URL.revokeObjectURL(annotatedImageUrl);
      annotatedImageUrl = null;
    }
    analyzedImageZones = [];
    analyzedImageEvents = [];
    analyzedImageDimensions = null;
    analyzeImageButton.disabled = !file;
    downloadAnnotatedButton.disabled = true;
    if (!file) {
      const emptyMessage = document.createElement("p");
      emptyMessage.textContent = "Aucune capture sélectionnée. Utilisez le champ d’importation ci-dessus.";
      capturesElement.appendChild(emptyMessage);
      return;
    }

    if (!file.type.startsWith("image/")) {
      screenshotInput.value = "";
      setStatus("Le fichier sélectionné n’est pas une image.", true);
      renderScreenshotPreview(null);
      return;
    }

    const maxFileSize = 10 * 1024 * 1024;
    if (file.size > maxFileSize) {
      screenshotInput.value = "";
      setStatus("La capture dépasse la limite de 10 Mo.", true);
      renderScreenshotPreview(null);
      return;
    }

    screenshotPreviewUrl = URL.createObjectURL(file);
    const figure = document.createElement("figure");
    figure.className = "capture-preview";
    const imageWrap = document.createElement("span");
    imageWrap.className = "capture-image-wrap";
    const image = document.createElement("img");
    image.src = screenshotPreviewUrl;
    image.alt = `Aperçu de la capture d’écran ${file.name}`;
    const analysisOverlay = document.createElementNS("http://www.w3.org/2000/svg", "svg");
    analysisOverlay.classList.add("image-analysis-overlay");
    analysisOverlay.setAttribute("aria-hidden", "true");
    analysisOverlay.setAttribute("focusable", "false");
    image.addEventListener("load", () => {
      if (analyzedImageDimensions) {
        drawImageAnalysisOverlay(
          analyzedImageZones,
          analyzedImageDimensions.width,
          analyzedImageDimensions.height,
        );
      }
    }, { once: true });
    const caption = document.createElement("figcaption");
    caption.textContent = `${file.name} · ${(file.size / (1024 * 1024)).toFixed(2)} Mo`;
    imageWrap.append(image, analysisOverlay);
    figure.append(imageWrap, caption);
    capturesElement.appendChild(figure);
  }

  function isChartCandlePixel(red, green, blue) {
    const maximum = Math.max(red, green, blue);
    const minimum = Math.min(red, green, blue);
    return maximum >= 100
      && maximum - minimum >= 45
      && (green > red * 1.12 || red > green * 1.18);
  }

  function extractImageCandles(imageData, width, height) {
    const mask = new Uint8Array(width * height);
    const columns = Array.from({ length: width }, () => ({
      minY: height,
      maxY: -1,
      coloredPixels: 0,
      bullishPixels: 0,
      bearishPixels: 0,
    }));

    for (let y = 0; y < height; y += 1) {
      for (let x = 0; x < width; x += 1) {
        const offset = (y * width + x) * 4;
        const red = imageData.data[offset];
        const green = imageData.data[offset + 1];
        const blue = imageData.data[offset + 2];
        if (!isChartCandlePixel(red, green, blue)) continue;
        const column = columns[x];
        column.coloredPixels += 1;
        column.minY = Math.min(column.minY, y);
        column.maxY = Math.max(column.maxY, y);
        mask[y * width + x] = 1;
        if (green > red * 1.12) column.bullishPixels += 1;
        if (red > green * 1.18) column.bearishPixels += 1;
      }
    }

    const activeColumns = columns
      .map((column, x) => ({ ...column, x }))
      .filter((column) => column.coloredPixels >= 2 && column.maxY - column.minY >= 7);
    const groups = [];
    for (const column of activeColumns) {
      const group = groups[groups.length - 1];
      if (group && column.x - group.lastX <= 2) {
        group.columns.push(column);
        group.lastX = column.x;
      } else {
        groups.push({ firstX: column.x, lastX: column.x, columns: [column] });
      }
    }

    return groups
      .filter((group) => group.lastX - group.firstX + 1 <= 18)
      .map((group) => {
        const pixelColumns = group.columns;
        const minY = Math.min(...pixelColumns.map((column) => column.minY));
        const maxY = Math.max(...pixelColumns.map((column) => column.maxY));
        const rowCounts = new Uint16Array(height);
        let bullishPixels = 0;
        let bearishPixels = 0;
        for (const column of pixelColumns) {
          bullishPixels += column.bullishPixels;
          bearishPixels += column.bearishPixels;
        }
        for (let y = minY; y <= maxY; y += 1) {
          for (const column of pixelColumns) {
            rowCounts[y] += mask[y * width + column.x];
          }
        }

        const bodyThreshold = Math.max(2, Math.ceil(pixelColumns.length * 0.35));
        let bodyTop = maxY;
        let bodyBottom = minY;
        for (let y = minY; y <= maxY; y += 1) {
          if (rowCounts[y] >= bodyThreshold) {
            bodyTop = Math.min(bodyTop, y);
            bodyBottom = Math.max(bodyBottom, y);
          }
        }

        const isBullish = bullishPixels > bearishPixels;
        const openY = isBullish ? bodyBottom : bodyTop;
        const closeY = isBullish ? bodyTop : bodyBottom;
        return {
          x: (group.firstX + group.lastX) / 2,
          left: group.firstX,
          right: group.lastX,
          high: minY,
          low: maxY,
          openY,
          closeY,
          bodySize: Math.abs(closeY - openY),
          direction: isBullish ? "bullish" : "bearish",
        };
      })
      .filter((candle) => candle.bodySize >= 2 && candle.low > candle.high);
  }

  function findImageSwings(candles, key, isHigh) {
    const swings = [];
    for (let index = 2; index < candles.length - 2; index += 1) {
      let isSwing = true;
      for (let offset = 1; offset <= 2; offset += 1) {
        if (isHigh) {
          if (candles[index][key] >= candles[index - offset][key]
            || candles[index][key] >= candles[index + offset][key]) isSwing = false;
        } else if (candles[index][key] <= candles[index - offset][key]
          || candles[index][key] <= candles[index + offset][key]) isSwing = false;
      }
      if (isSwing) swings.push({ index, price: candles[index][key] });
    }
    return swings;
  }

  function detectScreenshotZones(candles, width, height) {
    const zones = [];
    const events = [];
    const highs = findImageSwings(candles, "high", true);
    const lows = findImageSwings(candles, "low", false);
    const tolerance = Math.max(2, height * 0.008);
    const minSeparation = Math.max(4, Math.floor(candles.length * 0.04));

    for (const [swings, type, label] of [
      [highs, "liquidity-high", "Liquidité potentielle · sommets proches"],
      [lows, "liquidity-low", "Liquidité potentielle · creux proches"],
    ]) {
      for (let index = 0; index < swings.length; index += 1) {
        const group = swings.slice(index + 1).filter((swing) => (
          Math.abs(swing.price - swings[index].price) <= tolerance
          && swing.index - swings[index].index >= minSeparation
        ));
        if (!group.length) continue;

        const matched = [swings[index], ...group];
        const level = matched.reduce((sum, swing) => sum + swing.price, 0) / matched.length;
        const firstCandle = candles[matched[0].index];
        const lastCandle = candles[matched[matched.length - 1].index];
        zones.push({
          type: "liquidity",
          direction: type === "liquidity-high" ? "bearish" : "bullish",
          zoneType: type,
          label,
          x: firstCandle.x,
          y: Math.max(0, level - tolerance),
          width: Math.max(1, width - firstCandle.x),
          height: tolerance * 2,
          color: type === "liquidity-high" ? "#38bdf8" : "#c084fc",
          detail: `${matched.length} sommets/creux proches, écart d’environ ${Math.round(tolerance)} px.`,
          score: matched.length >= 3 ? 55 : 35,
          confidence: matched.length >= 3 ? "moyenne" : "faible",
          startIndex: matched[0].index,
          endIndex: matched[matched.length - 1].index,
          level,
          sourceX: lastCandle.x,
        });
      }
    }

    const bodySizes = candles.map((candle) => candle.bodySize).filter((size) => size > 1).sort((a, b) => a - b);
    const medianBody = bodySizes.length
      ? bodySizes[Math.floor(bodySizes.length / 2)]
      : 0;
    const structureBreaks = [];

    for (let index = 1; index < candles.length; index += 1) {
      const candle = candles[index];
      const previous = candles[index - 1];
      const confirmedHighs = highs.filter((swing) => swing.index + 2 < index);
      const confirmedLows = lows.filter((swing) => swing.index + 2 < index);

      const latestHigh = confirmedHighs[confirmedHighs.length - 1];
      const latestLow = confirmedLows[confirmedLows.length - 1];
      if (latestHigh && candle.high < latestHigh.price) {
        if (candle.closeY >= latestHigh.price && previous.closeY >= latestHigh.price) {
          events.push({
            index,
            type: "wick-only",
            direction: "bearish",
            level: latestHigh.price,
            x: candle.x,
            y: latestHigh.price,
            label: "Mèche au-dessus d’un sommet, clôture en dessous",
            detail: "Balayage potentiel de liquidité : la mèche dépasse le niveau, mais le corps clôture en dessous. Pas de BOS haussier confirmé.",
          });
        } else if (previous.closeY >= latestHigh.price && candle.closeY < latestHigh.price) {
          structureBreaks.push({ index, direction: "bullish", level: latestHigh.price });
        }
      }
      if (latestLow && candle.low > latestLow.price) {
        if (candle.closeY <= latestLow.price && previous.closeY <= latestLow.price) {
          events.push({
            index,
            type: "wick-only",
            direction: "bullish",
            level: latestLow.price,
            x: candle.x,
            y: latestLow.price,
            label: "Mèche sous un creux, clôture au-dessus",
            detail: "Balayage potentiel de liquidité : la mèche dépasse le niveau, mais le corps clôture au-dessus. Pas de BOS baissier confirmé.",
          });
        } else if (previous.closeY <= latestLow.price && candle.closeY > latestLow.price) {
          structureBreaks.push({ index, direction: "bearish", level: latestLow.price });
        }
      }
    }

    const activeLiquiditySweeps = events.filter((event) => event.type === "wick-only");
    for (const liquidity of zones.filter((zone) => zone.type === "liquidity")) {
      const sweep = activeLiquiditySweeps.find((event) => (
        event.index > liquidity.endIndex
        && event.index - liquidity.endIndex <= 12
        && Math.abs(event.level - liquidity.level) <= tolerance * 2
      ));
      if (!sweep) continue;
      liquidity.swept = true;
      liquidity.score = Math.min(95, liquidity.score + 20);
      liquidity.detail += " Niveau balayé par une mèche, sans clôture confirmée au-delà.";
    }

    for (let index = 2; index < candles.length; index += 1) {
      const left = candles[index - 2];
      const middle = candles[index - 1];
      const right = candles[index];
      let direction = null;
      let top;
      let bottom;
      if (middle.direction === "bullish" && right.low < left.high) {
        direction = "bullish";
        top = Math.min(left.high, right.low);
        bottom = Math.max(left.high, right.low);
      } else if (middle.direction === "bearish" && right.high > left.low) {
        direction = "bearish";
        top = Math.min(right.high, left.low);
        bottom = Math.max(right.high, left.low);
      }
      if (!direction || bottom - top < 2) continue;

      const fvg = {
        type: "entry-zone",
        zoneType: "fvg",
        direction,
        label: `FVG ${direction === "bullish" ? "haussière" : "baissière"} potentielle`,
        x: middle.left,
        y: top,
        width: Math.max(1, width - middle.left),
        height: bottom - top,
        color: "#38bdf8",
        detail: "Espace de prix non chevauché entre la mèche de la première bougie et celle de la troisième.",
        score: 15,
        startIndex: index - 2,
        endIndex: index,
        high: top,
        low: bottom,
        reaction: false,
        invalidated: false,
      };
      const relatedBreak = structureBreaks.find((event) => (
        event.direction === direction && event.index >= index - 1 && event.index <= index + 3
      ));
      if (relatedBreak) {
        fvg.score += 25;
        fvg.detail += " Associée à une cassure de structure confirmée par clôture.";
      }
      const relatedSweep = activeLiquiditySweeps.find((event) => (
        event.direction === direction && event.index < index && event.index >= index - 10
      ));
      if (relatedSweep) {
        fvg.score += 20;
        fvg.detail += " Précédée d’un balayage de liquidité.";
      }
      for (let laterIndex = index + 1; laterIndex < candles.length; laterIndex += 1) {
        const later = candles[laterIndex];
        const touched = later.high <= bottom && later.low >= top;
        const wickBeyondInvalidation = direction === "bullish"
          ? later.low > bottom && later.closeY <= bottom
          : later.high < top && later.closeY >= top;
        if (wickBeyondInvalidation) {
          events.push({
            index: laterIndex,
            type: "wick-only",
            direction,
            x: later.x,
            y: direction === "bullish" ? bottom : top,
            label: `${fvg.label} traversée par une mèche seulement`,
            detail: "La mèche dépasse la limite de la zone, mais le corps ne clôture pas au-delà : zone non invalidée selon ce critère.",
          });
        }
        if (touched && !fvg.reaction) {
          const reacted = direction === "bullish"
            ? later.closeY < top
            : later.closeY > bottom;
          if (reacted) {
            fvg.reaction = true;
            fvg.reactionIndex = laterIndex;
            fvg.score += 15;
          }
        }
        const closedThrough = direction === "bullish"
          ? later.closeY > bottom
          : later.closeY < top;
        if (closedThrough) {
          fvg.invalidated = true;
          fvg.invalidatedIndex = laterIndex;
          break;
        }
      }
      if (fvg.invalidated) {
        events.push({
          index: fvg.invalidatedIndex,
          type: "invalidation",
          direction,
          x: candles[fvg.invalidatedIndex].x,
          y: direction === "bullish" ? bottom : top,
          label: `${fvg.label} invalidée par clôture`,
          detail: "Le corps clôture au-delà de la limite opposée de la zone. Ce n’est pas une simple mèche.",
        });
      } else {
        zones.push(fvg);
      }
    }

    for (const structureBreak of structureBreaks) {
      const candle = candles[structureBreak.index];
      const displacement = medianBody > 0 && candle.bodySize >= medianBody * 1.5;
      const oppositeCandleIndex = (() => {
        for (let candidate = structureBreak.index - 1; candidate >= Math.max(0, structureBreak.index - 6); candidate -= 1) {
          if (candles[candidate].direction !== structureBreak.direction) return candidate;
        }
        return -1;
      })();
      events.push({
        index: structureBreak.index,
        type: "bos",
        direction: structureBreak.direction,
        level: structureBreak.level,
        x: candle.x,
        y: structureBreak.level,
        label: `BOS ${structureBreak.direction === "bullish" ? "haussier" : "baissier"} confirmé par clôture`,
        detail: "Clôture du corps au-delà du dernier swing confirmé ; une mèche seule ne valide pas cette cassure.",
      });

      if (oppositeCandleIndex === -1) continue;
      const originIndex = oppositeCandleIndex;
      const origin = candles[originIndex];
      const orderBlock = {
        type: "entry-zone",
        zoneType: "order-block",
        direction: structureBreak.direction,
        label: `Order Block ${structureBreak.direction === "bullish" ? "haussier" : "baissier"} potentiel`,
        x: origin.left,
        y: origin.high,
        width: Math.max(1, width - origin.left),
        height: Math.max(2, origin.low - origin.high),
        color: structureBreak.direction === "bullish" ? "#4ade80" : "#fb7185",
        detail: `Dernière bougie opposée avant un BOS ${displacement ? "avec déplacement" : ""} confirmé par clôture.`,
        startIndex: originIndex,
        endIndex: structureBreak.index,
        high: origin.high,
        low: origin.low,
        bosIndex: structureBreak.index,
        reaction: false,
        invalidated: false,
        score: 25 + (displacement ? 10 : 0),
      };
      const relevantSweep = activeLiquiditySweeps.find((sweep) => (
        sweep.index < structureBreak.index
        && sweep.index >= structureBreak.index - 10
        && sweep.direction === structureBreak.direction
      ));
      if (relevantSweep) {
        orderBlock.score += 20;
        orderBlock.detail += " Précédé d’un balayage de liquidité.";
      }

      for (let laterIndex = structureBreak.index + 1; laterIndex < candles.length; laterIndex += 1) {
        const later = candles[laterIndex];
        const touched = later.high <= orderBlock.low && later.low >= orderBlock.high;
        const wickBeyondInvalidation = structureBreak.direction === "bullish"
          ? later.low > orderBlock.low && later.closeY <= orderBlock.low
          : later.high < orderBlock.high && later.closeY >= orderBlock.high;
        if (wickBeyondInvalidation) {
          events.push({
            index: laterIndex,
            type: "wick-only",
            direction: structureBreak.direction,
            x: later.x,
            y: structureBreak.direction === "bullish" ? orderBlock.low : orderBlock.high,
            label: `${orderBlock.label} traversé par une mèche seulement`,
            detail: "La mèche dépasse la limite d’invalidation, mais la clôture du corps reste du bon côté : l’Order Block n’est pas invalidé par ce critère.",
          });
        }
        if (touched && !orderBlock.reaction) {
          const reacted = structureBreak.direction === "bullish"
            ? later.closeY < orderBlock.high
            : later.closeY > orderBlock.low;
          if (reacted) {
            orderBlock.reaction = true;
            orderBlock.reactionIndex = laterIndex;
            orderBlock.score += 20;
            orderBlock.detail += " Réaction observée après retour dans la zone.";
          }
        }

        const closeInvalidates = structureBreak.direction === "bullish"
          ? later.closeY > orderBlock.low
          : later.closeY < orderBlock.high;
        if (closeInvalidates) {
          orderBlock.invalidated = true;
          orderBlock.invalidatedIndex = laterIndex;
          events.push({
            index: laterIndex,
            type: "invalidation",
            direction: structureBreak.direction,
            x: later.x,
            y: structureBreak.direction === "bullish" ? orderBlock.low : orderBlock.high,
            label: `${orderBlock.label} invalidé par clôture`,
            detail: "Le corps clôture au-delà de la limite d’invalidation. Une mèche seule ne suffit pas.",
          });
          break;
        }
      }

      if (orderBlock.invalidated) continue;
      zones.push(orderBlock);
    }

    for (const zone of zones.filter((candidate) => candidate.type === "entry-zone")) {
      const matchingFvg = zones.some((candidate) => (
        candidate.zoneType === "fvg"
        && candidate.direction === zone.direction
        && candidate.startIndex >= zone.startIndex
        && candidate.startIndex <= zone.endIndex + 3
      ));
      if (matchingFvg && zone.zoneType === "order-block") {
        zone.score += 15;
        zone.detail += " FVG alignée à proximité.";
      }
      zone.score = Math.min(95, zone.score);
      zone.confidence = zone.score >= 70 ? "forte"
        : zone.score >= 45 ? "modérée"
          : "faible";
      zone.scoreLabel = "Score de confluence";
    }

    const uniqueZones = [];
    for (const zone of zones) {
      const duplicate = uniqueZones.some((existing) => (
        existing.zoneType === zone.zoneType
        && existing.direction === zone.direction
        && Math.abs(existing.x - zone.x) < 4
        && Math.abs(existing.y - zone.y) < tolerance
      ));
      if (!duplicate) uniqueZones.push(zone);
    }
    return {
      zones: uniqueZones.slice(-16),
      events: events.sort((left, right) => left.index - right.index).slice(-20),
      candleCount: candles.length,
    };
  }

  function drawImageAnalysisOverlay(zones, width, height) {
    const overlay = capturesElement.querySelector(".image-analysis-overlay");
    if (!overlay) return;
    overlay.setAttribute("viewBox", `0 0 ${width} ${height}`);
    overlay.replaceChildren();

    for (const zone of getVisibleImageZones(zones)) {
      const rectangle = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      rectangle.setAttribute("x", String(zone.x));
      rectangle.setAttribute("y", String(zone.y));
      rectangle.setAttribute("width", String(zone.width));
      rectangle.setAttribute("height", String(zone.height));
      rectangle.setAttribute("fill", zone.color);
      rectangle.setAttribute("fill-opacity", "0.28");
      rectangle.setAttribute("stroke", zone.color);
      rectangle.setAttribute("stroke-width", "2");
      overlay.appendChild(rectangle);
    }
  }

  function getVisibleImageZones(zones) {
    return zones.filter((zone) => (
      (zone.zoneType === "order-block" || zone.zoneType === "fvg")
      && [zone.x, zone.y, zone.width, zone.height].every(Number.isFinite)
      && zone.width > 0
      && zone.height > 0
    ));
  }

  async function analyzeSelectedScreenshot() {
    const file = screenshotInput.files[0];
    if (!file) {
      setStatus("Sélectionnez une capture d’écran avant de lancer l’analyse.", true);
      return;
    }

    const generation = ++imageAnalysisGeneration;
    analyzeImageButton.disabled = true;
    analyzeImageButton.textContent = "Analyse en cours…";
    imageAnalysisResultsElement.replaceChildren();

    try {
      const bitmap = await createImageBitmap(file);
      if (generation !== imageAnalysisGeneration) {
        bitmap.close();
        return;
      }
      const scale = Math.min(1, 1400 / bitmap.width, 1000 / bitmap.height);
      const width = Math.max(1, Math.round(bitmap.width * scale));
      const height = Math.max(1, Math.round(bitmap.height * scale));
      const canvas = document.createElement("canvas");
      canvas.width = width;
      canvas.height = height;
      let imageData;
      try {
        const context = canvas.getContext("2d", { willReadFrequently: true });
        if (!context) throw new Error("Impossible de préparer le traitement de l’image dans ce navigateur.");
        context.drawImage(bitmap, 0, 0, width, height);
        imageData = context.getImageData(0, 0, width, height);
      } finally {
        bitmap.close();
      }

      const candlesInImage = extractImageCandles(imageData, width, height);
      if (generation !== imageAnalysisGeneration) return;
      if (candlesInImage.length < 8) {
        analyzedImageZones = [];
        analyzedImageEvents = [];
        analyzedImageDimensions = { width, height };
        drawImageAnalysisOverlay(analyzedImageZones, width, height);
        const message = document.createElement("p");
        message.className = "empty-state";
        message.textContent = `Seulement ${candlesInImage.length} chandeliers colorés ont été reconnus. Utilisez une capture nette avec des bougies rouges/vertes bien visibles, sans compression excessive.`;
        imageAnalysisResultsElement.replaceChildren(message);
        setStatus("Analyse terminée : pas assez de chandeliers reconnaissables dans l’image.", true);
        return;
      }

      const analysis = detectScreenshotZones(candlesInImage, width, height);
      analyzedImageZones = analysis.zones;
      analyzedImageEvents = analysis.events;
      analyzedImageDimensions = { width, height };
      drawImageAnalysisOverlay(analyzedImageZones, width, height);
      renderImageAnalysisResults(analysis, candlesInImage.length);
      downloadAnnotatedButton.disabled = false;
      setStatus(`Analyse d’image terminée · ${candlesInImage.length} chandeliers approximatifs · ${analyzedImageZones.length} zone(s) candidate(s) · ${analysis.events.length} événement(s) structure/liquidité.`);
    } catch (error) {
      if (generation === imageAnalysisGeneration) {
        setStatus(`Échec de l’analyse de l’image : ${error.message}`, true);
      }
    } finally {
      if (generation === imageAnalysisGeneration) {
        analyzeImageButton.disabled = !screenshotInput.files[0];
        analyzeImageButton.textContent = "Analyser l’image";
      }
    }
  }

  function renderImageAnalysisResults(analysis, candleCount) {
    imageAnalysisResultsElement.replaceChildren();
    const heading = document.createElement("h3");
    heading.textContent = `Zones candidates · ${candleCount} chandeliers approximatifs`;
    const legend = document.createElement("div");
    legend.className = "analysis-legend";
    for (const item of [
      { color: "#38bdf8", text: "FVG / IVG" },
      { color: "#4ade80", text: "Order Block haussier" },
      { color: "#fb7185", text: "Order Block baissier / invalidation" },
      { color: "#38bdf8", text: "Liquidité sur sommets (EQH)" },
      { color: "#c084fc", text: "Liquidité sur creux (EQL)" },
      { color: "#fbbf24", text: "Mèche seule" },
      { color: "#4ade80", text: "BOS confirmé par clôture" },
    ]) {
      const legendItem = document.createElement("span");
      legendItem.className = "analysis-legend-item";
      const swatch = document.createElement("span");
      swatch.className = "analysis-legend-swatch";
      swatch.style.color = item.color;
      const label = document.createElement("span");
      label.textContent = item.text;
      legendItem.append(swatch, label);
      legend.appendChild(legendItem);
    }
    const list = document.createElement("ul");
    list.className = "image-analysis-list";
    const rankedZones = analysis.zones
      .filter((zone) => zone.type === "entry-zone")
      .sort((left, right) => right.score - left.score);
    const liquidityZones = analysis.zones.filter((zone) => zone.type === "liquidity");

    if (!rankedZones.length && !liquidityZones.length) {
      const item = document.createElement("li");
      item.textContent = "Aucune zone candidate détectée dans cette image.";
      list.appendChild(item);
    } else {
      for (const zone of rankedZones) {
        const item = document.createElement("li");
        item.textContent = `${zone.label} — Confluence heuristique : ${zone.score}/100 (${zone.confidence}), pas une probabilité de réussite. ${zone.detail}`;
        list.appendChild(item);
      }
    }

    for (const zone of liquidityZones) {
      const item = document.createElement("li");
      item.textContent = `${zone.label} — ${zone.detail}`;
      list.appendChild(item);
    }

    const eventHeading = document.createElement("h3");
    eventHeading.textContent = "Structure, balayages et invalidations";
    const eventList = document.createElement("ul");
    eventList.className = "image-analysis-list";
    if (analysis.events.length) {
      for (const event of analysis.events) {
        const item = document.createElement("li");
        item.textContent = `${event.label} — ${event.detail}`;
        eventList.appendChild(item);
      }
    } else {
      const item = document.createElement("li");
      item.textContent = "Aucune cassure confirmée par clôture ni mèche seule au-delà d’un swing détecté.";
      eventList.appendChild(item);
    }

    const disclaimer = document.createElement("p");
    disclaimer.className = "image-analysis-disclaimer";
    disclaimer.textContent = "Les prix, bougies et niveaux sont estimés à partir des pixels, sans axe de prix fiable. Le score 0–100 pondère des confluences visuelles ; ce n’est ni une probabilité calibrée ni une promesse de performance. Vérifiez les niveaux manuellement.";
    imageAnalysisResultsElement.append(heading, legend, list, eventHeading, eventList, disclaimer);
  }

  async function downloadAnnotatedImage() {
    const file = screenshotInput.files[0];
    if (!file || !analyzedImageDimensions) {
      setStatus("Analysez une capture avant de télécharger l’image annotée.", true);
      return;
    }

    downloadAnnotatedButton.disabled = true;
    downloadAnnotatedButton.textContent = "Préparation de l’image…";
    let bitmap;
    try {
      bitmap = await createImageBitmap(file);
      const maxDimension = 4000;
      const maxPixels = 16_000_000;
      const scale = Math.min(
        1,
        maxDimension / bitmap.width,
        maxDimension / bitmap.height,
        Math.sqrt(maxPixels / (bitmap.width * bitmap.height)),
      );
      const outputWidth = Math.max(1, Math.round(bitmap.width * scale));
      const outputHeight = Math.max(1, Math.round(bitmap.height * scale));
      const canvas = document.createElement("canvas");
      canvas.width = outputWidth;
      canvas.height = outputHeight;
      const context = canvas.getContext("2d");
      if (!context) throw new Error("Impossible de préparer l’export dans ce navigateur.");
      context.drawImage(bitmap, 0, 0, outputWidth, outputHeight);
      context.scale(
        outputWidth / analyzedImageDimensions.width,
        outputHeight / analyzedImageDimensions.height,
      );
      drawAnnotatedCanvas(context, analyzedImageDimensions.height);

      const blob = await new Promise((resolve) => canvas.toBlob(resolve, "image/png"));
      if (!blob) throw new Error("Le navigateur n’a pas pu encoder l’image annotée.");
      if (annotatedImageUrl) URL.revokeObjectURL(annotatedImageUrl);
      annotatedImageUrl = URL.createObjectURL(blob);
      const filename = `${file.name.replace(/\.[^.]+$/, "")}-annotee.png`;
      annotatedImagePreview.src = annotatedImageUrl;
      annotatedImageDownload.href = annotatedImageUrl;
      annotatedImageDownload.download = filename;
      annotatedImageOutput.hidden = false;
      annotatedImageOutput.scrollIntoView({ behavior: "smooth", block: "nearest" });
      setStatus(`Image annotée prête · PNG ${outputWidth} × ${outputHeight} · téléchargement disponible.`);
    } catch (error) {
      setStatus(`Échec de l’export de l’image annotée : ${error.message}`, true);
    } finally {
      if (bitmap) bitmap.close();
      downloadAnnotatedButton.disabled = false;
      downloadAnnotatedButton.textContent = "Télécharger l’image annotée";
    }
  }

  function drawAnnotatedCanvas(context, height) {
    for (const zone of getVisibleImageZones(analyzedImageZones)) {
      context.save();
      context.globalAlpha = 0.28;
      context.fillStyle = zone.color;
      context.fillRect(zone.x, zone.y, zone.width, zone.height);
      context.globalAlpha = 1;
      context.strokeStyle = zone.color;
      context.lineWidth = Math.max(2, height * 0.004);
      context.strokeRect(zone.x, zone.y, zone.width, zone.height);
      context.restore();
    }
  }

  function filterUnmitigatedZones(zones, candles, maxPerKind = 5) {
    const activeZones = zones.filter((zone) => {
      const laterCandles = candles.filter((candle) => candle.time > zone.endTime);
      return !laterCandles.some((candle) => {
        if (zone.kind === "fvg") {
          return zone.type === "bullish"
            ? candle.low <= zone.low
            : candle.high >= zone.high;
        }
        return zone.type === "bullish"
          ? candle.close <= zone.low
          : candle.close >= zone.high;
      });
    });
    const visibleZones = [];

    for (const kind of ["fvg", "order-block"]) {
      visibleZones.push(
        ...activeZones
          .filter((zone) => zone.kind === kind)
          .slice(-maxPerKind),
      );
    }

    return visibleZones.sort((left, right) => left.startTime - right.startTime);
  }

  function createTradePlan(zones) {
    const zone = zones.reduce((latest, candidate) => (
      !latest || candidate.endTime > latest.endTime ? candidate : latest
    ), null);
    if (!zone) return null;

    const entry = (zone.low + zone.high) / 2;
    const isBullish = zone.type === "bullish";
    const buffer = Math.max((zone.high - zone.low) * 0.1, Math.abs(entry) * 0.00001);
    const invalidation = isBullish ? zone.low - buffer : zone.high + buffer;
    const risk = Math.abs(entry - invalidation);
    const direction = isBullish ? 1 : -1;

    return {
      zone,
      entry,
      invalidation,
      targets: [1, 2, 3].map((multiple) => ({
        multiple,
        price: round(entry + direction * risk * multiple),
      })),
    };
  }

  function renderTradePlan(plan) {
    planDetailsElement.replaceChildren();
    if (!plan) {
      const emptyMessage = document.createElement("p");
      emptyMessage.className = "plan-comment";
      emptyMessage.textContent = "Aucune zone FVG ou Order Block non mitigée : aucun niveau d’entrée, d’invalidation ou d’objectif à afficher.";
      planDetailsElement.appendChild(emptyMessage);
      return;
    }

    const formatPrice = new Intl.NumberFormat("fr-FR", {
      minimumFractionDigits: 2,
      maximumFractionDigits: 8,
    });
    const format = (price) => formatPrice.format(price);
    const grid = document.createElement("dl");
    grid.className = "plan-grid";

    const items = [
      {
        label: `Entrée — zone ${plan.zone.kind === "fvg" ? "FVG" : "Order Block"}`,
        value: `${format(plan.zone.low)} – ${format(plan.zone.high)} (milieu ${format(plan.entry)})`,
        className: "plan-entry",
      },
      {
        label: "Invalidation",
        value: format(plan.invalidation),
        className: "plan-invalidation",
      },
      ...plan.targets.map((target) => ({
        label: `Objectif ${target.multiple}R`,
        value: format(target.price),
        className: "plan-target",
      })),
    ];

    for (const item of items) {
      const container = document.createElement("div");
      container.className = `plan-item ${item.className}`;
      const label = document.createElement("dt");
      label.textContent = item.label;
      const value = document.createElement("dd");
      value.textContent = item.value;
      container.append(label, value);
      grid.appendChild(container);
    }
    planDetailsElement.appendChild(grid);

    const direction = plan.zone.type === "bullish" ? "haussier" : "baissier";
    const zoneType = plan.zone.kind === "fvg" ? "Fair Value Gap" : "Order Block";
    const risk = Math.abs(plan.entry - plan.invalidation);
    const explanation = document.createElement("p");
    explanation.className = "plan-comment";
    explanation.textContent = `Plan ${direction} basé sur le ${zoneType} non mitigé le plus récent. L’entrée correspond au milieu de la zone (${format(plan.entry)}), l’invalidation est placée au-delà de son bord opposé ; le risque R vaut ${format(risk)}. Les objectifs sont calculés à 1R, 2R et 3R dans le sens du plan.`;
    planDetailsElement.appendChild(explanation);
  }

  function renderDetectedZones(detectedZones) {
    detectedZonesElement.replaceChildren();
    zonesCountElement.textContent = String(detectedZones.length);

    if (!detectedZones.length) {
      const emptyMessage = document.createElement("p");
      emptyMessage.className = "empty-state";
      emptyMessage.textContent = "Aucune zone active détectée pour le moment.";
      detectedZonesElement.appendChild(emptyMessage);
      return;
    }

    const formatPrice = new Intl.NumberFormat("fr-FR", {
      minimumFractionDigits: 2,
      maximumFractionDigits: 8,
    });
    const list = document.createElement("ul");
    list.className = "zone-list";

    for (const zone of detectedZones) {
      const item = document.createElement("li");
      item.className = "zone-card";
      item.dataset.direction = zone.type;

      const heading = document.createElement("div");
      heading.className = "zone-card-heading";
      const name = document.createElement("span");
      name.className = "zone-name";
      name.textContent = zone.kind === "fvg" ? "Fair Value Gap" : "Order Block";
      const direction = document.createElement("span");
      direction.className = "zone-direction";
      direction.textContent = zone.type === "bullish" ? "Haussière" : "Baissière";
      heading.append(name, direction);

      const meta = document.createElement("div");
      meta.className = "zone-card-meta";
      const range = document.createElement("span");
      range.textContent = `${formatPrice.format(zone.low)} – ${formatPrice.format(zone.high)}`;
      const probability = document.createElement("span");
      probability.className = "probability-badge";
      probability.textContent = zone.timeframe || "M15";
      meta.append(range, probability);

      item.append(heading, meta);
      list.appendChild(item);
    }

    detectedZonesElement.appendChild(list);
  }

  function buildMultiTimeframeAnalysis() {
    const closedCandles = Object.fromEntries(ANALYSIS_TIMEFRAMES.map((timeframe) => [
      timeframe.key,
      getClosedCandles(candlesByTimeframe[timeframe.key], timeframe.granularity),
    ]));
    const h1Candles = closedCandles.h1;
    const m30Candles = closedCandles.m30;
    const m15Candles = closedCandles.m15;
    const m5Candles = closedCandles.m5;
    const stages = [];
    const minimumBars = 30;

    if (h1Candles.length < minimumBars) {
      stages.push({
        label: "H1",
        title: "Tendance",
        state: "waiting",
        detail: `Historique insuffisant (${h1Candles.length}/${minimumBars} bougies clôturées).`,
      });
    } else {
      const h1Structure = analyzeStructure(h1Candles);
      stages.push({
        label: "H1",
        title: "Tendance",
        state: h1Structure.direction === "neutral" ? "blocked" : "confirmed",
        detail: h1Structure.direction === "neutral"
          ? "Biais neutre : aucun BOS/CHOCH ou séquencement de swings clair."
          : `Biais ${h1Structure.direction === "bullish" ? "haussier" : "baissier"} · ${h1Structure.source}.`,
      });
    }

    const h1Direction = h1Candles.length >= minimumBars
      ? analyzeStructure(h1Candles).direction
      : "neutral";
    let m30Confirmed = false;
    let direction = h1Direction;

    if (m30Candles.length < minimumBars) {
      stages.push({
        label: "M30",
        title: "Confirmation",
        state: "waiting",
        detail: `Historique insuffisant (${m30Candles.length}/${minimumBars} bougies clôturées).`,
      });
    } else if (h1Direction === "neutral") {
      stages.push({
        label: "M30",
        title: "Confirmation",
        state: "blocked",
        detail: "Impossible de confirmer tant que le biais H1 est indéterminé.",
      });
    } else {
      const m30Direction = analyzeStructure(m30Candles).direction;
      m30Confirmed = m30Direction === h1Direction;
      stages.push({
        label: "M30",
        title: "Confirmation",
        state: m30Confirmed ? "confirmed" : "blocked",
        detail: m30Confirmed
          ? `Structure M30 alignée avec le biais ${h1Direction === "bullish" ? "haussier" : "baissier"} H1.`
          : `Structure M30 ${m30Direction === "neutral" ? "neutre" : `orientée ${m30Direction === "bullish" ? "à la hausse" : "à la baisse"}`} : pas d’alignement H1.`,
      });
    }

    let setupZone = null;
    let activeZones = [];
    if (m15Candles.length < minimumBars) {
      stages.push({
        label: "M15",
        title: "Zone de précision",
        state: "waiting",
        detail: `Historique insuffisant (${m15Candles.length}/${minimumBars} bougies clôturées).`,
      });
    } else if (!m30Confirmed) {
      activeZones = findM15SetupZone(m15Candles, direction).activeZones;
      stages.push({
        label: "M15",
        title: "Zone de précision",
        state: "blocked",
        detail: "En attente de la confirmation de structure M30.",
      });
    } else {
      const setup = findM15SetupZone(m15Candles, direction);
      activeZones = setup.activeZones;
      setupZone = setup.setupZone;
      stages.push({
        label: "M15",
        title: "Zone de précision",
        state: setupZone ? "confirmed" : "blocked",
        detail: setupZone
          ? `Zone ${setupZone.kind === "fvg" ? "FVG" : "Order Block"} ${direction === "bullish" ? "haussière" : "baissière"} non mitigée, à moins de 0,75 ATR du cours.`
          : `Aucune zone FVG / Order Block M15 non mitigée et proche du cours dans le sens ${direction === "bullish" ? "haussier" : "baissier"}.`,
      });
    }

    let entryTrigger = null;
    if (m5Candles.length < minimumBars) {
      stages.push({
        label: "M5",
        title: "Déclencheur",
        state: "waiting",
        detail: `Historique insuffisant (${m5Candles.length}/${minimumBars} bougies clôturées).`,
      });
    } else if (!setupZone) {
      stages.push({
        label: "M5",
        title: "Déclencheur",
        state: "blocked",
        detail: "En attente d’une zone M15 valide avant de rechercher une entrée.",
      });
    } else {
      entryTrigger = findM5EntryTrigger(m5Candles, direction);
      stages.push({
        label: "M5",
        title: "Déclencheur",
        state: entryTrigger ? "signal" : "blocked",
        detail: entryTrigger
          ? "BOS récent avec bougie de déplacement et balayage de liquidité préalable."
          : "Aucun BOS M5 récent avec déplacement et balayage de liquidité préalable.",
      });
    }

    const signal = entryTrigger && setupZone
      ? {
        state: "signal",
        message: `Signal technique potentiel ${direction === "bullish" ? "haussier" : "baissier"} : confluence H1/M30, zone M15 et déclencheur M5 détectés. À valider manuellement.`,
      }
      : {
        state: "waiting",
        message: "Pas de signal complet : les quatre conditions H1 → M30 → M15 → M5 doivent être réunies.",
      };

    return {
      stages,
      signal,
      zones: activeZones,
      tradePlan: entryTrigger && setupZone ? createTradePlan([setupZone]) : null,
    };
  }

  function parseCandle(data) {
    const time = Number(data.epoch ?? data.time);
    const candle = {
      time,
      open: Number(data.open),
      high: Number(data.high),
      low: Number(data.low),
      close: Number(data.close),
    };

    if (!Number.isFinite(time)
      || !Number.isFinite(candle.open)
      || !Number.isFinite(candle.high)
      || !Number.isFinite(candle.low)
      || !Number.isFinite(candle.close)
      || candle.high < candle.low) {
      return null;
    }

    return candle;
  }

  function refreshMarketAnalysis() {
    const analysis = buildMultiTimeframeAnalysis();
    zones = analysis.zones;
    tradePlan = analysis.tradePlan;
    renderAnalysisSteps(analysis.stages, analysis.signal);
    renderDetectedZones(zones);
    renderTradePlan(tradePlan);
    drawZones(chart, candleSeries, candles, zones, tradePlan);

    if (connectionConfig) {
      const feedStatus = hasLiveCandleUpdate
        ? "Flux de marché en direct"
        : "Historique multi-unité reçu · en attente du flux temps réel";
      const loadedCount = loadedTimeframes.size;
      setStatus(
        `${feedStatus} · ${connectionConfig.symbol} · ${loadedCount}/4 unités · M5 ${candles.length} bougies · ${zones.length} zones M15 actives`,
      );
    }
  }

  function loadCandleHistory(rawCandles, timeframeKey) {
    const targetCandles = candlesByTimeframe[timeframeKey];
    const alreadyLoadedHistory = targetCandles.length > 0;
    const normalized = rawCandles.map(parseCandle).filter(Boolean);
    const sorted = normalized
      .sort((left, right) => left.time - right.time)
      .filter((candle, index, list) => index === 0 || candle.time !== list[index - 1].time)
      .slice(-500);

    if (!sorted.length) throw new Error("Deriv n’a renvoyé aucune bougie exploitable pour ce symbole.");
    targetCandles.splice(0, targetCandles.length, ...sorted);
    if (timeframeKey === "m5") {
      candleSeries.setData(candles);
      if (!alreadyLoadedHistory) chart.timeScale().fitContent();
    }
    loadedTimeframes.add(timeframeKey);
    refreshMarketAnalysis();
  }

  function updateLiveCandle(rawCandle, timeframeKey) {
    const candle = parseCandle(rawCandle);
    if (!candle) return;
    const targetCandles = candlesByTimeframe[timeframeKey];

    if (!targetCandles.length) {
      targetCandles.push(candle);
      if (timeframeKey === "m5") candleSeries.update(candle);
      refreshMarketAnalysis();
      return;
    }

    const lastCandle = targetCandles[targetCandles.length - 1];
    if (candle.time < lastCandle.time) return;

    if (candle.time === lastCandle.time) {
      targetCandles[targetCandles.length - 1] = candle;
    } else {
      targetCandles.push(candle);
    }

    if (targetCandles.length > 500) {
      targetCandles.shift();
      if (timeframeKey === "m5") candleSeries.setData(candles);
    } else if (timeframeKey === "m5") {
      candleSeries.update(candle);
    }

    if (timeframeKey === "m5" && candle.time !== lastCandle.time) {
      const visibleRange = chart.timeScale().getVisibleLogicalRange();
      const wasFollowingLatest = !visibleRange || visibleRange.to >= candles.length - 2;
      if (wasFollowingLatest) chart.timeScale().scrollToRealTime();
    }
    if (loadedTimeframes.size < ANALYSIS_TIMEFRAMES.length) loadedTimeframes.add(timeframeKey);
    refreshMarketAnalysis();
  }

  function clearConnectionTimers() {
    if (reconnectTimer !== null) {
      clearTimeout(reconnectTimer);
      reconnectTimer = null;
    }
    if (connectionTimeout !== null) {
      clearTimeout(connectionTimeout);
      connectionTimeout = null;
    }
  }

  function openDerivSocket(generation, attempt) {
    if (generation !== connectionGeneration || !shouldReconnect || !connectionConfig) return;
    clearConnectionTimers();
    setStatus(`Connexion à Deriv pour ${connectionConfig.symbol}…`);
    hasLiveCandleUpdate = false;

    const url = `wss://ws.derivws.com/websockets/v3?app_id=${encodeURIComponent(connectionConfig.appId)}`;
    const currentSocket = new WebSocket(url);
    socket = currentSocket;
    const startResponseTimeout = (message) => {
      if (connectionTimeout !== null) clearTimeout(connectionTimeout);
      connectionTimeout = setTimeout(() => {
        if (generation === connectionGeneration && loadedTimeframes.size < ANALYSIS_TIMEFRAMES.length) {
          setStatus(message, true);
          currentSocket.close();
        }
      }, 15000);
    };
    startResponseTimeout("Délai dépassé lors de la négociation WebSocket avec Deriv. Vérifiez l’App ID et la connexion réseau.");

    currentSocket.addEventListener("open", () => {
      if (generation !== connectionGeneration) {
        currentSocket.close();
        return;
      }

      try {
        for (const timeframe of ANALYSIS_TIMEFRAMES) {
          currentSocket.send(JSON.stringify({
            ticks_history: connectionConfig.symbol,
            style: "candles",
            granularity: timeframe.granularity,
            count: 500,
            end: "latest",
            subscribe: 1,
            req_id: timeframe.requestId,
          }));
        }
      } catch (error) {
        setStatus(`Impossible d’envoyer la requête à Deriv : ${error.message}`, true);
        clearConnectionTimers();
        shouldReconnect = false;
        currentSocket.close();
        connectButton.disabled = false;
        disconnectButton.disabled = true;
        return;
      }
      setStatus(`WebSocket connecté · chargement de ${connectionConfig.symbol}…`);
      startResponseTimeout("Historique multi-unité incomplet après 15 secondes. Vérifiez l’App ID, le symbole et la connexion réseau.");
    });

    currentSocket.addEventListener("message", (event) => {
      if (generation !== connectionGeneration) return;

      let message;
      try {
        message = JSON.parse(event.data);
      } catch {
        setStatus("Réponse WebSocket Deriv illisible.", true);
        clearConnectionTimers();
        shouldReconnect = false;
        connectButton.disabled = false;
        disconnectButton.disabled = true;
        currentSocket.close();
        return;
      }

      if (message.error) {
        const requestTimeframe = ANALYSIS_TIMEFRAMES.find((item) => item.requestId === Number(message.req_id));
        const timeframeContext = requestTimeframe ? ` (${requestTimeframe.label})` : "";
        const errorMessage = message.error.message || "Erreur inconnue de l’API Deriv.";
        setStatus(`Erreur Deriv${timeframeContext} : ${errorMessage}`, true);
        clearConnectionTimers();
        shouldReconnect = false;
        currentSocket.close();
        connectButton.disabled = false;
        disconnectButton.disabled = true;
        return;
      }

      if (message.msg_type === "candles" && Array.isArray(message.candles)) {
        try {
          const timeframe = ANALYSIS_TIMEFRAMES.find((item) => item.requestId === Number(message.req_id));
          if (!timeframe) throw new Error("Impossible d’identifier l’unité de temps de l’historique Deriv.");
          loadCandleHistory(message.candles, timeframe.key);
          if (loadedTimeframes.size === ANALYSIS_TIMEFRAMES.length) {
            clearConnectionTimers();
            reconnectAttempt = 0;
          }
        } catch (error) {
          setStatus(error.message, true);
          clearConnectionTimers();
          shouldReconnect = false;
          currentSocket.close();
          connectButton.disabled = false;
          disconnectButton.disabled = true;
        }
      } else if (message.msg_type === "ohlc" && message.ohlc) {
        const granularity = Number(message.ohlc.granularity);
        const timeframe = ANALYSIS_TIMEFRAMES.find((item) => item.granularity === granularity);
        if (!timeframe) {
          setStatus(`Unité de temps inattendue dans le flux Deriv : ${granularity || "inconnue"}.`, true);
          return;
        }
        hasLiveCandleUpdate = true;
        updateLiveCandle(message.ohlc, timeframe.key);
        if (loadedTimeframes.size === ANALYSIS_TIMEFRAMES.length) {
          clearConnectionTimers();
          reconnectAttempt = 0;
        }
      }
    });

    currentSocket.addEventListener("error", () => {
      if (generation === connectionGeneration) {
        setStatus("Erreur de connexion WebSocket Deriv. Nouvelle tentative en cours…", true);
      }
    });

    currentSocket.addEventListener("close", () => {
      if (generation !== connectionGeneration || !shouldReconnect) return;
      clearConnectionTimers();
      const delay = Math.min(1000 * (2 ** attempt), 30000);
      reconnectAttempt = attempt + 1;
      setStatus(`Connexion interrompue. Nouvelle tentative dans ${Math.round(delay / 1000)} s…`, true);
      reconnectTimer = setTimeout(() => openDerivSocket(generation, reconnectAttempt), delay);
    });
  }

  function connectToDeriv(appId, symbol) {
    connectionGeneration += 1;
    const generation = connectionGeneration;
    clearConnectionTimers();
    shouldReconnect = true;
    reconnectAttempt = 0;
    connectionConfig = { appId, symbol };
    if (socket && socket.readyState < WebSocket.CLOSING) socket.close();
    socket = null;
    for (const timeframe of ANALYSIS_TIMEFRAMES) {
      candlesByTimeframe[timeframe.key].splice(0, candlesByTimeframe[timeframe.key].length);
    }
    loadedTimeframes = new Set();
    zones = [];
    tradePlan = null;
    candleSeries.setData([]);
    renderDetectedZones(zones);
    renderTradePlan(null);
    renderAnalysisSteps(ANALYSIS_TIMEFRAMES.map((timeframe) => ({
      label: timeframe.label,
      title: STEP_TITLES[timeframe.key],
      state: "waiting",
      detail: "Chargement des bougies…",
    })), { state: "waiting", message: "Chargement des données H1, M30, M15 et M5." });
    overlay.replaceChildren();
    connectButton.disabled = true;
    disconnectButton.disabled = false;
    openDerivSocket(generation, 0);
  }

  function disconnectFromDeriv() {
    connectionGeneration += 1;
    shouldReconnect = false;
    clearConnectionTimers();
    if (socket && socket.readyState < WebSocket.CLOSING) socket.close();
    socket = null;
    connectButton.disabled = false;
    disconnectButton.disabled = true;
    setStatus("Connexion Deriv arrêtée.");
  }

  function drawZones(chart, candleSeries, candles, zones, plan = tradePlan) {
    const width = chartElement.clientWidth;
    const height = chartElement.clientHeight;
    overlay.setAttribute("viewBox", `0 0 ${width} ${height}`);
    overlay.replaceChildren();
    if (!candles.length) return;
    const timeScale = chart.timeScale();
    const lastCandleX = timeScale.timeToCoordinate(candles[candles.length - 1].time);
    if (lastCandleX === null) return;

    const rightEdge = Math.min(width, lastCandleX + (timeScale.options().barSpacing ?? 6));
    for (const zone of zones) {
      const startX = timeScale.timeToCoordinate(zone.startTime);
      const endX = rightEdge;
      const topY = candleSeries.priceToCoordinate(zone.high);
      const bottomY = candleSeries.priceToCoordinate(zone.low);
      if (startX === null || endX === null || topY === null || bottomY === null) continue;

      const left = Math.min(startX, endX);
      const right = Math.max(startX, endX);
      if (right < 0 || left > width) continue;

      const rectangle = document.createElementNS("http://www.w3.org/2000/svg", "rect");
      rectangle.setAttribute("x", String(left));
      rectangle.setAttribute("y", String(Math.min(topY, bottomY)));
      rectangle.setAttribute("width", String(Math.max(1, right - left)));
      rectangle.setAttribute("height", String(Math.max(1, Math.abs(bottomY - topY))));
      rectangle.setAttribute("fill", zone.kind === "fvg" ? "#38bdf8" : "#f59e0b");
      rectangle.setAttribute("fill-opacity", zone.kind === "fvg" ? "0.24" : "0.22");
      rectangle.setAttribute("stroke", zone.kind === "fvg" ? "#38bdf8" : "#fbbf24");
      rectangle.setAttribute("stroke-opacity", "0.95");
      rectangle.setAttribute("stroke-width", "2");
      overlay.appendChild(rectangle);
    }

    if (!plan) return;

    const startX = timeScale.timeToCoordinate(plan.zone.startTime);
    const entryTop = candleSeries.priceToCoordinate(plan.zone.high);
    const entryBottom = candleSeries.priceToCoordinate(plan.zone.low);
    if (startX === null || entryTop === null || entryBottom === null) return;

    const entryBox = createSvgElement("rect", {
      x: String(Math.min(startX, rightEdge)),
      y: String(Math.min(entryTop, entryBottom)),
      width: String(Math.max(1, rightEdge - startX)),
      height: String(Math.max(1, Math.abs(entryBottom - entryTop))),
      fill: "#ef4444",
      "fill-opacity": "0.06",
      stroke: "#ef4444",
      "stroke-width": "1.5",
    });
    overlay.appendChild(entryBox);

    drawPlanLevels(overlay, candleSeries, [
      { price: plan.invalidation, color: "#f59e0b", dashArray: "7 4", label: "INVALIDATION" },
      ...plan.targets.map((planTarget) => ({
        price: planTarget.price,
        color: "#4ade80",
        dashArray: null,
        label: `TP ${planTarget.multiple}R`,
      })),
    ]);
  }

  function drawPlanLevels(svg, candleSeries, levels) {
    const width = chartElement.clientWidth;
    const height = chartElement.clientHeight;
    const labelX = 8;
    const labelWidth = 142;
    const lineStartX = labelX + labelWidth + 8;
    const minY = 14;
    const maxY = height - 14;
    const minGap = 22;
    const formatPrice = new Intl.NumberFormat("fr-FR", {
      minimumFractionDigits: 2,
      maximumFractionDigits: 8,
    });

    const positioned = levels
      .map((level) => ({ ...level, actualY: candleSeries.priceToCoordinate(level.price) }))
      .filter((level) => level.actualY !== null && level.actualY >= 0 && level.actualY <= height)
      .sort((left, right) => left.actualY - right.actualY);

    positioned.forEach((level, index) => {
      level.labelY = Math.max(minY, Math.min(maxY, level.actualY));
      if (index > 0) level.labelY = Math.max(level.labelY, positioned[index - 1].labelY + minGap);
    });

    if (positioned.length && positioned[positioned.length - 1].labelY > maxY) {
      const overflow = positioned[positioned.length - 1].labelY - maxY;
      positioned.forEach((level) => { level.labelY -= overflow; });
      for (let index = positioned.length - 2; index >= 0; index -= 1) {
        positioned[index].labelY = Math.min(positioned[index].labelY, positioned[index + 1].labelY - minGap);
      }
    }

    for (const level of positioned) {
      const line = createSvgElement("line", {
        x1: String(lineStartX),
        x2: String(width),
        y1: String(level.actualY),
        y2: String(level.actualY),
        stroke: level.color,
        "stroke-width": "2",
      });
      if (level.dashArray) line.setAttribute("stroke-dasharray", level.dashArray);
      svg.appendChild(line);

      if (Math.abs(level.labelY - level.actualY) > 2) {
        svg.appendChild(createSvgElement("line", {
          x1: String(lineStartX),
          x2: String(lineStartX),
          y1: String(level.actualY),
          y2: String(level.labelY),
          stroke: level.color,
          "stroke-width": "1.5",
          "stroke-dasharray": "2 2",
          opacity: "0.8",
        }));
      }

      const labelBackground = createSvgElement("rect", {
        x: String(labelX),
        y: String(level.labelY - 9),
        width: String(labelWidth),
        height: "18",
        rx: "4",
        fill: "#0f172a",
        "fill-opacity": "0.98",
        stroke: level.color,
        "stroke-width": "1",
      });
      svg.appendChild(labelBackground);

      const text = createSvgElement("text", {
        x: String(labelX + 8),
        y: String(level.labelY + 4),
        fill: level.color,
        "font-size": "10",
        "font-weight": "700",
      });
      text.textContent = `${level.label}  ${formatPrice.format(level.price)}`;
      svg.appendChild(text);
    }
  }

  function createSvgElement(name, attributes) {
    const element = document.createElementNS("http://www.w3.org/2000/svg", name);
    for (const [attribute, value] of Object.entries(attributes)) {
      element.setAttribute(attribute, value);
    }
    return element;
  }

  function start() {
    if (!window.LightweightCharts) {
      setStatus("Impossible de charger Lightweight Charts. Vérifiez votre connexion Internet.", true);
      return;
    }

    const { createChart, CandlestickSeries, ColorType } = window.LightweightCharts;
    chart = createChart(chartElement, {
      width: chartElement.clientWidth,
      height: chartElement.clientHeight,
      layout: {
        background: { type: ColorType.Solid, color: "#0f172a" },
        textColor: "#cbd5e1",
        attributionLogo: false,
      },
      grid: {
        vertLines: { color: "#1e293b" },
        horzLines: { color: "#1e293b" },
      },
      rightPriceScale: { borderColor: "#334155" },
      timeScale: { borderColor: "#334155", timeVisible: true, secondsVisible: false },
      localization: { locale: "fr-FR" },
    });

    candleSeries = chart.addSeries(CandlestickSeries, {
      upColor: "#22c55e",
      downColor: "#f43f5e",
      borderUpColor: "#22c55e",
      borderDownColor: "#f43f5e",
      wickUpColor: "#22c55e",
      wickDownColor: "#f43f5e",
    });
    screenshotInput.addEventListener("change", () => {
      renderScreenshotPreview(screenshotInput.files[0] || null);
    });
    analyzeImageButton.addEventListener("click", analyzeSelectedScreenshot);
    downloadAnnotatedButton.addEventListener("click", downloadAnnotatedImage);
    feedForm.addEventListener("submit", (event) => {
      event.preventDefault();
      if (!feedForm.reportValidity()) return;

      const appId = appIdInput.value.trim();
      const symbol = symbolInput.value.trim();
      if (!/^\d+$/.test(appId)) {
        setStatus("L’App ID Deriv doit contenir uniquement des chiffres.", true);
        return;
      }
      if (!/^[A-Za-z0-9_]{2,30}$/.test(symbol)) {
        setStatus("Le symbole Deriv doit contenir 2 à 30 caractères alphanumériques ou « _ ».", true);
        return;
      }
      connectToDeriv(appId, symbol);
    });

    disconnectButton.addEventListener("click", disconnectFromDeriv);

    const redraw = () => drawZones(chart, candleSeries, candles, zones);
    chart.timeScale().subscribeVisibleLogicalRangeChange(redraw);
    chart.timeScale().subscribeVisibleTimeRangeChange(redraw);
    chart.subscribeCrosshairMove(redraw);
    const resizeObserver = new ResizeObserver(() => {
      chart.applyOptions({
        width: chartElement.clientWidth,
        height: chartElement.clientHeight,
      });
      redraw();
    });
    resizeObserver.observe(chartElement);
    renderTradePlan(null);
    renderDetectedZones([]);
  }

  if (document.readyState === "loading") {
    document.addEventListener("DOMContentLoaded", start, { once: true });
  } else {
    start();
  }
})();
