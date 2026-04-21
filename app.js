const stateGrid = document.getElementById("stateGrid");
const toggleAlgo = document.getElementById("toggleAlgo");
const algoLabel = document.getElementById("algoLabel");
const stateContainer = document.getElementById("stateContainer");
const hudTooltip = document.getElementById("hudTooltip");
const binLanes = document.getElementById("binLanes");
const logStream = document.getElementById("logStream");
const backendSelect = document.getElementById("backendSelect");
const keyInput = document.getElementById("keyInput");
const nonceInput = document.getElementById("nonceInput");
const adInput = document.getElementById("adInput");
const ptInput = document.getElementById("ptInput");
const generateBtn = document.getElementById("generateBtn");
const encryptBtn = document.getElementById("encryptBtn");
const decryptBtn = document.getElementById("decryptBtn");
const cipherOutput = document.getElementById("cipherOutput");
const decryptOutput = document.getElementById("decryptOutput");
const laneStrip = document.getElementById("laneStrip");
const bitView = document.getElementById("bitView");
const prevSnapshot = document.getElementById("prevSnapshot");
const nextSnapshot = document.getElementById("nextSnapshot");
const autoPlay = document.getElementById("autoPlay");
const overlayToggle = document.getElementById("overlayToggle");
const exportBtn = document.getElementById("exportBtn");
const snapshotRange = document.getElementById("snapshotRange");
const speedSelect = document.getElementById("speedSelect");
const snapshotLabel = document.getElementById("snapshotLabel");
const flowDetails = document.getElementById("flowDetails");
const advancedToggle = document.getElementById("advancedToggle");
const advancedContent = document.getElementById("advancedContent");
const runState = document.getElementById("runState");
const sessionBackend = document.getElementById("sessionBackend");
const sessionSnapshots = document.getElementById("sessionSnapshots");
const telemetrySnapshots = document.getElementById("telemetrySnapshots");
const telemetryBackend = document.getElementById("telemetryBackend");
const telemetryAd = document.getElementById("telemetryAd");
const telemetryPt = document.getElementById("telemetryPt");
const telemetryCt = document.getElementById("telemetryCt");
const telemetryTag = document.getElementById("telemetryTag");
const progressFill = document.getElementById("progressFill");
const phaseList = document.getElementById("phaseList");

const MASK64 = (1n << 64n) - 1n;
const logLines = [
  "[14:02:03] PERMUTATION ROUND 1/12: MIX COLUMNS",
  "[14:02:04] LINEAR DIFFUSION: SHIFT LANE +1",
  "[14:02:04] KEY ADDITION: k[2] = 0x93",
  "[14:02:05] STATE NORMALIZED: 25 lanes",
  "[14:02:05] INJECT DOMAIN SEPARATOR: 0x80",
  "[14:02:06] OUTPUT SQUEEZE: 64 bits",
];

let currentAlgo = "ASCON";
let snapshotList = [];
let flowInfo = {};
let currentSnapshotIndex = 0;
let autoplayId = null;

const bitCells = [];
const laneHexLabels = [];
const binBitCells = [];
const LANE_BITS = 64;
let currentLayoutMode = null;
let currentLaneCount = 5;

function normalizeMode(mode) {
  return String(mode || "ascon").toLowerCase() === "keccak" ? "keccak" : "ascon";
}

function isKeccakMode(mode) {
  return normalizeMode(mode) === "keccak";
}

function getLaneCount(mode) {
  return isKeccakMode(mode) ? 25 : 5;
}

function toBigIntLane(value) {
  if (typeof value === "bigint") {
    return value & MASK64;
  }
  if (typeof value === "number") {
    return BigInt(value) & MASK64;
  }
  if (typeof value === "string") {
    const hex = value.trim().replace(/^0x/i, "");
    return hex && /^[0-9a-fA-F]+$/.test(hex) ? BigInt(`0x${hex}`) & MASK64 : 0n;
  }
  return 0n;
}

function sliceHexToLanes(hexInput, laneCount) {
  const clean = String(hexInput || "").replace(/[^0-9a-fA-F]/g, "").toLowerCase();
  const laneHexChars = LANE_BITS / 4;
  const padded = clean.padEnd(laneCount * laneHexChars, "0");
  const lanes = [];
  for (let i = 0; i < laneCount; i += 1) {
    const chunk = padded.slice(i * laneHexChars, (i + 1) * laneHexChars) || "0";
    lanes.push(BigInt(`0x${chunk}`) & MASK64);
  }
  return lanes;
}

function sliceBitStringToLanes(bitInput, laneCount) {
  const clean = String(bitInput || "").replace(/[^01]/g, "");
  const padded = clean.padEnd(laneCount * LANE_BITS, "0");
  const lanes = [];
  for (let i = 0; i < laneCount; i += 1) {
    const chunk = padded.slice(i * LANE_BITS, (i + 1) * LANE_BITS) || "0";
    lanes.push(BigInt(`0b${chunk}`) & MASK64);
  }
  return lanes;
}

function parseStateLanes(state, laneCount) {
  if (Array.isArray(state)) {
    const source = state.map(toBigIntLane);
    if (laneCount === 25 && source.length === 5) {
      const expanded = new Array(25).fill(0n);
      for (let i = 0; i < 5; i += 1) {
        expanded[i] = source[i];
      }
      return expanded;
    }
    const lanes = source.slice(0, laneCount);
    while (lanes.length < laneCount) lanes.push(0n);
    return lanes;
  }
  if (typeof state === "string") {
    const parsed = /^[\s01]+$/.test(state) ? sliceBitStringToLanes(state, laneCount) : sliceHexToLanes(state, laneCount);
    while (parsed.length < laneCount) parsed.push(0n);
    return parsed;
  }
  return new Array(laneCount).fill(0n);
}

function clearStateWarning() {
  const existing = document.getElementById("stateWarning");
  if (existing) existing.remove();
}

function setStateWarning(message) {
  clearStateWarning();
  const warning = document.createElement("div");
  warning.id = "stateWarning";
  warning.className = "state-warning";
  warning.textContent = message;
  stateContainer.prepend(warning);
}

function syncVisualizationLayout(mode) {
  const normalized = normalizeMode(mode);
  const laneCount = getLaneCount(normalized);
  if (normalized === currentLayoutMode && laneCount === currentLaneCount) return;
  currentLayoutMode = normalized;
  currentLaneCount = laneCount;
  stateContainer.dataset.mode = normalized;
  buildStateGrid(laneCount);
  buildLaneStrip(laneCount);
  buildBitView(laneCount);
  seedBinViewer(laneCount);
}

function toHex(bytes) {
  return Array.from(bytes)
    .map((b) => b.toString(16).padStart(2, "0"))
    .join("");
}

function hexToBytes(hex) {
  const clean = hex.replace(/[^0-9a-fA-F]/g, "");
  if (clean.length % 2 !== 0) {
    return null;
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i += 1) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

function concatBytes(...chunks) {
  const total = chunks.reduce((sum, arr) => sum + arr.length, 0);
  const out = new Uint8Array(total);
  let offset = 0;
  chunks.forEach((arr) => {
    out.set(arr, offset);
    offset += arr.length;
  });
  return out;
}

function bytesToIntLE(bytes) {
  let value = 0n;
  for (let i = 0; i < bytes.length; i += 1) {
    value |= BigInt(bytes[i]) << (8n * BigInt(i));
  }
  return value & MASK64;
}

function intToBytesLE(value, nbytes) {
  const out = new Uint8Array(nbytes);
  let temp = value;
  for (let i = 0; i < nbytes; i += 1) {
    out[i] = Number(temp & 0xffn);
    temp >>= 8n;
  }
  return out;
}

function bytesToState(bytes, laneCount = 5) {
  const lanes = [];
  for (let i = 0; i < laneCount; i += 1) {
    lanes.push(bytesToIntLE(bytes.slice(i * 8, i * 8 + 8)));
  }
  return lanes;
}

function zeroBytes(n) {
  return new Uint8Array(n);
}

function ffBytes(n) {
  return new Uint8Array(n).fill(0xff);
}

function rotr(x, r) {
  const shift = BigInt(r);
  return ((x >> shift) | ((x & ((1n << shift) - 1n)) << (64n - shift))) & MASK64;
}

function rol64(x, r) {
  const shift = BigInt(r % 64);
  return ((x << shift) | (x >> (64n - shift))) & MASK64;
}

function asconPermutation(S, rounds = 1) {
  for (let r = 12 - rounds; r < 12; r += 1) {
    S[2] ^= BigInt(0xf0 - r * 0x10 + r * 0x1);
    S[0] ^= S[4];
    S[4] ^= S[3];
    S[2] ^= S[1];
    const T = new Array(5).fill(0n);
    for (let i = 0; i < 5; i += 1) {
      T[i] = (~S[i] & MASK64) & S[(i + 1) % 5];
    }
    for (let i = 0; i < 5; i += 1) {
      S[i] ^= T[(i + 1) % 5];
    }
    S[1] ^= S[0];
    S[0] ^= S[4];
    S[3] ^= S[2];
    S[2] ^= MASK64;
    S[0] ^= rotr(S[0], 19) ^ rotr(S[0], 28);
    S[1] ^= rotr(S[1], 61) ^ rotr(S[1], 39);
    S[2] ^= rotr(S[2], 1) ^ rotr(S[2], 6);
    S[3] ^= rotr(S[3], 10) ^ rotr(S[3], 17);
    S[4] ^= rotr(S[4], 7) ^ rotr(S[4], 41);
  }
}

const RHO_OFFSETS = [
  [0, 36, 3, 41, 18],
  [1, 44, 10, 45, 2],
  [62, 6, 43, 15, 61],
  [28, 55, 25, 21, 56],
  [27, 20, 39, 8, 14],
];

const ROUND_CONSTANTS = [
  0x0000000000000001n, 0x0000000000008082n,
  0x800000000000808an, 0x8000000080008000n,
  0x000000000000808bn, 0x0000000080000001n,
  0x8000000080008081n, 0x8000000000008009n,
  0x000000000000008an, 0x0000000000000088n,
  0x0000000080008009n, 0x000000008000000an,
  0x000000008000808bn, 0x800000000000008bn,
  0x8000000000008089n, 0x8000000000008003n,
  0x8000000000008002n, 0x8000000000000080n,
  0x000000000000800an, 0x800000008000000an,
  0x8000000080008081n, 0x8000000000008080n,
  0x0000000080000001n, 0x8000000080008008n,
];

function keccakF(state, rounds = 24) {
  for (let r = 24 - rounds; r < 24; r += 1) {
    const C = new Array(5).fill(0n);
    const D = new Array(5).fill(0n);
    for (let x = 0; x < 5; x += 1) {
      C[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
    }
    for (let x = 0; x < 5; x += 1) {
      D[x] = C[(x + 4) % 5] ^ rol64(C[(x + 1) % 5], 1);
    }
    for (let x = 0; x < 5; x += 1) {
      for (let y = 0; y < 5; y += 1) {
        state[x + 5 * y] ^= D[x];
      }
    }

    const B = new Array(25).fill(0n);
    for (let x = 0; x < 5; x += 1) {
      for (let y = 0; y < 5; y += 1) {
        const newx = y;
        const newy = (2 * x + 3 * y) % 5;
        const shift = RHO_OFFSETS[x][y];
        B[newx + 5 * newy] = rol64(state[x + 5 * y], shift);
      }
    }

    for (let x = 0; x < 5; x += 1) {
      for (let y = 0; y < 5; y += 1) {
        state[x + 5 * y] = B[x + 5 * y] ^ ((~B[((x + 1) % 5) + 5 * y] & MASK64) & B[((x + 2) % 5) + 5 * y]);
      }
    }

    state[0] ^= ROUND_CONSTANTS[r];
  }
}

function createInitialState(backend, seedBytes) {
  if (backend === "keccak") {
    const state = new Array(25).fill(0n);
    const seedLanes = bytesToState(seedBytes, 5);
    for (let i = 0; i < 5; i += 1) {
      state[i] = seedLanes[i];
    }
    return state;
  }
  return bytesToState(seedBytes, 5);
}

function permuteState(backend, state, rounds) {
  if (backend === "keccak") {
    if (state.length < 25) {
      while (state.length < 25) {
        state.push(0n);
      }
    }
    keccakF(state, rounds);
  } else {
    asconPermutation(state, rounds);
  }
}

function runAeadWithSnapshots(backend, key, nonce, ad, plaintext) {
  const a = 12;
  const b = 8;
  const rate = 16;
  const version = 1;
  const taglen = 128;
  const iv = concatBytes(
    new Uint8Array([version, 0, (b << 4) + a]),
    intToBytesLE(BigInt(taglen), 2),
    new Uint8Array([rate, 0, 0])
  );

  let S = createInitialState(backend, concatBytes(iv, key, nonce));
  const snapshots = [];
  const flow = {};

  function addSnapshot(name, desc, xorMasks, ctAppend) {
    snapshots.push({ name, state: [...S] });
    flow[name] = {
      desc,
      xorMasks: xorMasks || [0n, 0n, 0n, 0n, 0n],
      ctAppend: ctAppend || new Uint8Array(0),
    };
  }

  addSnapshot("initial", "Initial IV||Key||Nonce state", [0n, 0n, 0n, 0n, 0n], new Uint8Array(0));
  permuteState(backend, S, a);
  addSnapshot("after_init_permutation", `Permutation a=${a} rounds`, [0n, 0n, 0n, 0n, 0n], new Uint8Array(0));

  const zeroKey = bytesToState(concatBytes(zeroBytes(40 - key.length), key), 5);
  for (let i = 0; i < 5; i += 1) {
    S[i] ^= zeroKey[i];
  }
  addSnapshot("after_key_xor", "Absorb zero-padded key into all lanes", zeroKey, new Uint8Array(0));

  if (ad.length > 0) {
    const aPadding = concatBytes(new Uint8Array([0x01]), zeroBytes(rate - (ad.length % rate) - 1));
    const aPadded = concatBytes(ad, aPadding);
    let idx = 0;
    for (let block = 0; block < aPadded.length; block += rate) {
      const m0 = bytesToIntLE(aPadded.slice(block, block + 8));
      const m1 = bytesToIntLE(aPadded.slice(block + 8, block + 16));
      S[0] ^= m0;
      S[1] ^= m1;
      permuteState(backend, S, b);
      addSnapshot(
        `after_ad_block_${idx}`,
        `AD block ${idx}: XOR and permute b=${b}`,
        [m0, m1, 0n, 0n, 0n],
        new Uint8Array(0)
      );
      idx += 1;
    }
  }
  S[4] ^= 1n << 63n;
  addSnapshot("after_ad_flag", "Domain separation: S4 ^= 1<<63", [0n, 0n, 0n, 0n, 1n << 63n], new Uint8Array(0));

  const pLastLen = plaintext.length % rate;
  const pPadding = concatBytes(new Uint8Array([0x01]), zeroBytes(rate - pLastLen - 1));
  const pPadded = concatBytes(plaintext, pPadding);
  const ctChunks = [];
  let idx = 0;
  for (let block = 0; block < pPadded.length - rate; block += rate) {
    const m0 = bytesToIntLE(pPadded.slice(block, block + 8));
    const m1 = bytesToIntLE(pPadded.slice(block + 8, block + 16));
    S[0] ^= m0;
    S[1] ^= m1;
    const out = concatBytes(intToBytesLE(S[0], 8), intToBytesLE(S[1], 8));
    ctChunks.push(out);
    permuteState(backend, S, b);
    addSnapshot(
      `after_pt_block_${idx}`,
      `PT block ${idx}: XOR, emit 16B CT, permute b=${b}`,
      [m0, m1, 0n, 0n, 0n],
      out
    );
    idx += 1;
  }

  const lastBlock = pPadded.length - rate;
  const m0Last = bytesToIntLE(pPadded.slice(lastBlock, lastBlock + 8));
  const m1Last = bytesToIntLE(pPadded.slice(lastBlock + 8, lastBlock + 16));
  S[0] ^= m0Last;
  S[1] ^= m1Last;
  const outLast = concatBytes(intToBytesLE(S[0], 8), intToBytesLE(S[1], 8)).slice(0, pLastLen);
  if (outLast.length) {
    ctChunks.push(outLast);
  }
  addSnapshot(
    "after_pt_last",
    `PT last: XOR padded, emit ${outLast.length}B CT`,
    [m0Last, m1Last, 0n, 0n, 0n],
    outLast
  );

  S[rate / 8 + 0] ^= bytesToIntLE(key.slice(0, 8));
  S[rate / 8 + 1] ^= bytesToIntLE(key.slice(8, 16));
  permuteState(backend, S, a);
  addSnapshot("after_final_permutation", `Final permutation a=${a}`, [0n, 0n, 0n, 0n, 0n], new Uint8Array(0));

  S[3] ^= bytesToIntLE(key.slice(0, 8));
  S[4] ^= bytesToIntLE(key.slice(8, 16));
  const tag = concatBytes(intToBytesLE(S[3], 8), intToBytesLE(S[4], 8));
  addSnapshot(
    "final",
    "Finalize: inject key into S3,S4 and emit tag",
    [0n, 0n, 0n, bytesToIntLE(key.slice(0, 8)), bytesToIntLE(key.slice(8, 16))],
    tag
  );

  const ciphertext = concatBytes(...ctChunks, tag);
  return { ciphertext, snapshots, flow };
}

function aeadDecrypt(backend, key, nonce, ad, ciphertextTag) {
  const a = 12;
  const b = 8;
  const rate = 16;
  const version = 1;
  const taglen = 128;
  if (ciphertextTag.length < 16) {
    return null;
  }
  const ciphertext = ciphertextTag.slice(0, -16);
  const iv = concatBytes(
    new Uint8Array([version, 0, (b << 4) + a]),
    intToBytesLE(BigInt(taglen), 2),
    new Uint8Array([rate, 0, 0])
  );
  let S = createInitialState(backend, concatBytes(iv, key, nonce));

  permuteState(backend, S, a);
  const zeroKey = bytesToState(concatBytes(zeroBytes(40 - key.length), key), 5);
  for (let i = 0; i < 5; i += 1) {
    S[i] ^= zeroKey[i];
  }

  if (ad.length > 0) {
    const aPadding = concatBytes(new Uint8Array([0x01]), zeroBytes(rate - (ad.length % rate) - 1));
    const aPadded = concatBytes(ad, aPadding);
    for (let block = 0; block < aPadded.length; block += rate) {
      S[0] ^= bytesToIntLE(aPadded.slice(block, block + 8));
      S[1] ^= bytesToIntLE(aPadded.slice(block + 8, block + 16));
      permuteState(backend, S, b);
    }
  }
  S[4] ^= 1n << 63n;

  const cLastLen = ciphertext.length % rate;
  const cPadded = concatBytes(ciphertext, zeroBytes(rate - cLastLen));
  const ptChunks = [];
  for (let block = 0; block < cPadded.length - rate; block += rate) {
    const Ci0 = bytesToIntLE(cPadded.slice(block, block + 8));
    const Ci1 = bytesToIntLE(cPadded.slice(block + 8, block + 16));
    const out = concatBytes(
      intToBytesLE(S[0] ^ Ci0, 8),
      intToBytesLE(S[1] ^ Ci1, 8)
    );
    ptChunks.push(out);
    S[0] = Ci0;
    S[1] = Ci1;
    permuteState(backend, S, b);
  }

  const lastBlock = cPadded.length - rate;
  const Ci0 = bytesToIntLE(cPadded.slice(lastBlock, lastBlock + 8));
  const Ci1 = bytesToIntLE(cPadded.slice(lastBlock + 8, lastBlock + 16));
  const outLast = concatBytes(
    intToBytesLE(S[0] ^ Ci0, 8),
    intToBytesLE(S[1] ^ Ci1, 8)
  ).slice(0, cLastLen);
  if (outLast.length) {
    ptChunks.push(outLast);
  }

  const cPadx = concatBytes(
    zeroBytes(cLastLen),
    new Uint8Array([0x01]),
    zeroBytes(rate - cLastLen - 1)
  );
  const cMask = concatBytes(zeroBytes(cLastLen), ffBytes(rate - cLastLen));
  S[0] = (S[0] & bytesToIntLE(cMask.slice(0, 8))) ^ Ci0 ^ bytesToIntLE(cPadx.slice(0, 8));
  S[1] = (S[1] & bytesToIntLE(cMask.slice(8, 16))) ^ Ci1 ^ bytesToIntLE(cPadx.slice(8, 16));

  S[rate / 8 + 0] ^= bytesToIntLE(key.slice(0, 8));
  S[rate / 8 + 1] ^= bytesToIntLE(key.slice(8, 16));
  permuteState(backend, S, a);
  S[3] ^= bytesToIntLE(key.slice(0, 8));
  S[4] ^= bytesToIntLE(key.slice(8, 16));
  const tag = concatBytes(intToBytesLE(S[3], 8), intToBytesLE(S[4], 8));

  const expectedTag = ciphertextTag.slice(-16);
  if (toHex(tag) !== toHex(expectedTag)) {
    return null;
  }
  return concatBytes(...ptChunks);
}

function buildStateGrid(laneCount = currentLaneCount) {
  stateGrid.dataset.laneCount = String(laneCount);
  stateGrid.innerHTML = "";
  for (let i = 0; i < laneCount; i += 1) {
    const cell = document.createElement("div");
    cell.className = "state-cell";
    cell.dataset.state = Math.random() > 0.55 ? "active" : "stored";
    cell.addEventListener("mouseenter", (event) => showTooltip(event, cell.dataset.value || ""));
    cell.addEventListener("mouseleave", hideTooltip);
    stateGrid.appendChild(cell);
  }
}

function updateStateGridFromSnapshot(state) {
  const cells = stateGrid.querySelectorAll(".state-cell");
  for (let i = 0; i < cells.length; i += 1) {
    const cell = cells[i];
    if (i < currentLaneCount && state) {
      const hex = state[i].toString(16).padStart(16, "0");
      cell.dataset.value = `0x${hex}`;
      cell.dataset.state = (state[i] & 1n) === 1n ? "active" : "stored";
    } else {
      cell.dataset.value = "";
      cell.dataset.state = Math.random() > 0.55 ? "active" : "stored";
    }
  }
}

function showTooltip(event, value) {
  if (!value) {
    return;
  }
  hudTooltip.textContent = value;
  hudTooltip.style.left = `${event.offsetX + 18}px`;
  hudTooltip.style.top = `${event.offsetY + 12}px`;
  hudTooltip.style.display = "block";
}

function hideTooltip() {
  hudTooltip.style.display = "none";
}

function glitchState() {
  stateContainer.classList.add("glitch-out");
  setTimeout(() => stateContainer.classList.remove("glitch-out"), 420);
}

function setRunState(label, active) {
  runState.textContent = label;
  runState.classList.toggle("active", Boolean(active));
}

function pulseStateCells() {
  const cells = stateGrid.querySelectorAll(".state-cell");
  cells.forEach((cell, index) => {
    if (index < currentLaneCount) {
      cell.classList.add("pulse");
      setTimeout(() => cell.classList.remove("pulse"), 600);
    }
  });
}

function toggleAlgorithm() {
  currentAlgo = currentAlgo === "ASCON" ? "KECCAK" : "ASCON";
  algoLabel.textContent = currentAlgo;
  toggleAlgo.textContent = currentAlgo === "ASCON" ? "Switch to Keccak" : "Switch to Ascon";
  backendSelect.value = currentAlgo.toLowerCase();
  syncVisualizationLayout(backendSelect.value);
  if (snapshotList.length) {
    renderSnapshot(currentSnapshotIndex);
  }
  glitchState();
  appendLog(`PRIMITIVE SWAP: ${currentAlgo} [SYNC]`);
}

function seedBinViewer(laneCount = currentLaneCount) {
  binLanes.innerHTML = "";
  binBitCells.length = 0;
  binLanes.style.setProperty("--bin-columns", String(5));
  for (let lane = 0; lane < laneCount; lane += 1) {
    const laneEl = document.createElement("div");
    laneEl.className = "bin-lane";
    laneEl.dataset.lane = String(lane);
    binBitCells[lane] = [];
    for (let bit = 0; bit < 64; bit += 1) {
      const bitEl = document.createElement("div");
      bitEl.className = "bin-bit";
      laneEl.appendChild(bitEl);
      binBitCells[lane][bit] = bitEl;
    }
    binLanes.appendChild(laneEl);
  }
}

function updateBinViewerFromSnapshot(state, prevState) {
  if (!state) {
    return;
  }
  for (let lane = 0; lane < currentLaneCount; lane += 1) {
    const value = state[lane] ?? 0n;
    const prevValue = prevState ? (prevState[lane] ?? 0n) : null;
    for (let bit = 0; bit < 64; bit += 1) {
      const mask = 1n << BigInt(63 - bit);
      const bitOn = (value & mask) !== 0n;
      const prevOn = prevValue === null ? null : (prevValue & mask) !== 0n;
      const cell = binBitCells[lane][bit];
      cell.classList.remove("one", "delta", "pulse");
      if (bitOn) {
        cell.classList.add("one");
      }
      if (prevOn !== null && prevOn !== bitOn) {
        cell.classList.add("delta");
        cell.classList.add("pulse");
        setTimeout(() => cell.classList.remove("pulse"), 500);
      }
    }
  }
}

function appendLog(message) {
  const line = document.createElement("div");
  line.textContent = `[${new Date().toLocaleTimeString()}] ${message}`;
  logStream.prepend(line);
  const lines = logStream.querySelectorAll("div");
  if (lines.length > 12) {
    lines[lines.length - 1].remove();
  }
}

function cycleLog() {
  const message = logLines[Math.floor(Math.random() * logLines.length)];
  appendLog(message);
}

function buildLaneStrip(laneCount = currentLaneCount) {
  laneStrip.dataset.laneCount = String(laneCount);
  laneStrip.innerHTML = "";
  laneHexLabels.length = 0;
  for (let i = 0; i < laneCount; i += 1) {
    const card = document.createElement("div");
    card.className = "lane-card";
    card.textContent = `lane[${i}] 0x0000000000000000`;
    laneStrip.appendChild(card);
    laneHexLabels.push(card);
  }
}

function buildBitView(laneCount = currentLaneCount) {
  bitView.innerHTML = "";
  bitCells.length = 0;
  for (let lane = 0; lane < laneCount; lane += 1) {
    const row = document.createElement("div");
    row.className = "bit-row";
    const label = document.createElement("div");
    label.className = "bit-label";
    label.textContent = `lane[${lane}]`;
    row.appendChild(label);
    bitCells[lane] = [];
    for (let bit = 0; bit < 64; bit += 1) {
      const cell = document.createElement("div");
      cell.className = "bit-cell";
      row.appendChild(cell);
      bitCells[lane][bit] = cell;
    }
    const hex = document.createElement("div");
    hex.className = "bit-hex";
    hex.textContent = "0x0000000000000000";
    row.appendChild(hex);
    bitView.appendChild(row);
  }
}

function laneToBits(lane) {
  const bits = [];
  for (let i = 63; i >= 0; i -= 1) {
    bits.push(Number((lane >> BigInt(i)) & 1n));
  }
  return bits;
}

function updateBitView(state, prevState, masks) {
  for (let lane = 0; lane < currentLaneCount; lane += 1) {
    const bits = laneToBits(state[lane] ?? 0n);
    const prevBits = prevState ? laneToBits(prevState[lane] ?? 0n) : null;
    const maskBits = masks ? laneToBits(masks[lane] || 0n) : null;
    for (let bit = 0; bit < 64; bit += 1) {
      const cell = bitCells[lane][bit];
      cell.classList.toggle("on", bits[bit] === 1);
      cell.classList.toggle("mask", overlayToggle.checked && maskBits ? maskBits[bit] === 1 : false);
      cell.classList.remove("diff");
      if (prevBits && prevBits[bit] !== bits[bit]) {
        cell.classList.add("diff");
      }
    }
    const hex = (state[lane] ?? 0n).toString(16).padStart(16, "0");
    if (laneHexLabels[lane]) {
      laneHexLabels[lane].textContent = `lane[${lane}] 0x${hex}`;
    }
    const row = bitView.children[lane];
    if (row && row.lastChild) {
      row.lastChild.textContent = `0x${hex}`;
    }
  }
}

function renderState(state, mode, options = {}) {
  const normalized = normalizeMode(mode);
  const laneCount = getLaneCount(normalized);
  syncVisualizationLayout(normalized);
  const sourceLaneCount = Array.isArray(state) ? state.length : 0;
  const lanes = parseStateLanes(state, laneCount);
  const prevLanes = options.prevState ? parseStateLanes(options.prevState, laneCount) : null;
  const masks = options.masks ? parseStateLanes(options.masks, laneCount) : null;

  const isLegacyFiveLaneKeccak = isKeccakMode(normalized) && sourceLaneCount === 5;
  if (isKeccakMode(normalized) && sourceLaneCount > 0 && sourceLaneCount < 25 && !isLegacyFiveLaneKeccak) {
    setStateWarning(`Keccak mode expects 25 lanes (1600 bits), got ${sourceLaneCount}. Missing lanes are zero-filled.`);
  } else {
    clearStateWarning();
  }

  updateBitView(lanes, prevLanes, masks);
  updateStateGridFromSnapshot(lanes);
  updateBinViewerFromSnapshot(lanes, prevLanes);
}

function updateFlowPanel(name) {
  const info = flowInfo[name];
  if (!info) {
    flowDetails.textContent = "No snapshot loaded.";
    return;
  }
  const emitted = info.ctAppend && info.ctAppend.length ? `\n  emitted: ${toHex(info.ctAppend)}` : "";
  flowDetails.textContent = `${name}: ${info.desc}${emitted}`;
}

function updateTelemetry(backend, adLength, ptLength, ctLength, tagHex) {
  telemetrySnapshots.textContent = String(snapshotList.length);
  telemetryBackend.textContent = backend.toUpperCase();
  telemetryAd.textContent = String(adLength);
  telemetryPt.textContent = String(ptLength);
  telemetryCt.textContent = String(ctLength);
  telemetryTag.textContent = tagHex || "--";
  sessionBackend.textContent = `Backend: ${backend.toUpperCase()}`;
  sessionSnapshots.textContent = `Snapshots: ${snapshotList.length}`;
}

function updatePhaseList() {
  phaseList.innerHTML = "";
  snapshotList.forEach((snapshot, index) => {
    const item = document.createElement("div");
    item.className = "phase-item";
    item.textContent = snapshot.name.replace(/_/g, " ");
    item.dataset.index = String(index);
    item.addEventListener("click", () => {
      renderSnapshot(index);
    });
    phaseList.appendChild(item);
  });
  updatePhaseHighlight();
}

function updatePhaseHighlight() {
  phaseList.querySelectorAll(".phase-item").forEach((item) => {
    const index = Number(item.dataset.index || 0);
    item.classList.toggle("active", index === currentSnapshotIndex);
  });
}

function renderSnapshot(newIndex) {
  if (!snapshotList.length) {
    return;
  }
  const prevState = snapshotList[currentSnapshotIndex]?.state || null;
  if (typeof newIndex === "number") {
    currentSnapshotIndex = newIndex;
  }
  const snapshot = snapshotList[currentSnapshotIndex];
  const masks = flowInfo[snapshot.name]?.xorMasks || null;
  snapshotLabel.textContent = `Snapshot: ${snapshot.name}`;
  renderState(snapshot.state, backendSelect.value, { prevState, masks });
  updateFlowPanel(snapshot.name);
  updatePhaseHighlight();
  pulseStateCells();
  if (snapshotRange) {
    snapshotRange.value = String(currentSnapshotIndex);
  }
  if (progressFill) {
    const denom = Math.max(1, snapshotList.length - 1);
    const pct = (currentSnapshotIndex / denom) * 100;
    progressFill.style.width = `${pct}%`;
  }
}

function nextSnapshotStep() {
  if (!snapshotList.length) {
    return;
  }
  const nextIndex = (currentSnapshotIndex + 1) % snapshotList.length;
  renderSnapshot(nextIndex);
}

function prevSnapshotStep() {
  if (!snapshotList.length) {
    return;
  }
  const prevIndex = (currentSnapshotIndex - 1 + snapshotList.length) % snapshotList.length;
  renderSnapshot(prevIndex);
}

function toggleAutoplay() {
  if (autoplayId) {
    clearInterval(autoplayId);
    autoplayId = null;
    autoPlay.textContent = "Auto Play";
    setRunState("Idle", false);
    return;
  }
  const interval = Number(speedSelect.value || 1200);
  autoplayId = setInterval(nextSnapshotStep, interval);
  autoPlay.textContent = "Stop Auto";
  setRunState("Auto Play", true);
}

function parseInputs() {
  const keyBytes = hexToBytes(keyInput.value || "");
  const nonceBytes = hexToBytes(nonceInput.value || "");
  if (!keyBytes || keyBytes.length !== 16) {
    appendLog("KEY ERROR: must be 16 bytes hex");
    return null;
  }
  if (!nonceBytes || nonceBytes.length !== 16) {
    appendLog("NONCE ERROR: must be 16 bytes hex");
    return null;
  }
  const encoder = new TextEncoder();
  const ad = encoder.encode(adInput.value || "");
  const pt = encoder.encode(ptInput.value || "");
  return { keyBytes, nonceBytes, ad, pt };
}

function generateKeyNonce() {
  const key = new Uint8Array(16);
  const nonce = new Uint8Array(16);
  crypto.getRandomValues(key);
  crypto.getRandomValues(nonce);
  keyInput.value = toHex(key);
  nonceInput.value = toHex(nonce);
  appendLog("KEY/NONCE GENERATED");
}

function encrypt() {
  const parsed = parseInputs();
  if (!parsed) {
    return;
  }
  const backend = backendSelect.value;
  syncVisualizationLayout(backend);
  setRunState("Encrypt", true);
  const result = runAeadWithSnapshots(backend, parsed.keyBytes, parsed.nonceBytes, parsed.ad, parsed.pt);
  cipherOutput.value = toHex(result.ciphertext);
  decryptOutput.value = "";
  snapshotList = result.snapshots;
  flowInfo = result.flow;
  currentSnapshotIndex = 0;
  snapshotRange.max = String(Math.max(0, snapshotList.length - 1));
  snapshotRange.value = "0";
  updatePhaseList();
  updateTelemetry(
    backend,
    parsed.ad.length,
    parsed.pt.length,
    result.ciphertext.length,
    toHex(result.ciphertext.slice(-16))
  );
  renderSnapshot(0);
  glitchState();
  setRunState("Ready", true);
  appendLog(`ENCRYPT COMPLETE (${backend.toUpperCase()})`);
}

function decrypt() {
  const parsed = parseInputs();
  if (!parsed) {
    return;
  }
  const backend = backendSelect.value;
  syncVisualizationLayout(backend);
  setRunState("Decrypt", true);
  const cipherBytes = hexToBytes(cipherOutput.value || "");
  if (!cipherBytes || cipherBytes.length < 16) {
    appendLog("DECRYPT ERROR: ciphertext+tag required");
    setRunState("Ready", true);
    return;
  }
  const plaintext = aeadDecrypt(backend, parsed.keyBytes, parsed.nonceBytes, parsed.ad, cipherBytes);
  if (plaintext === null) {
    decryptOutput.value = "(verification failed)";
    appendLog("DECRYPT FAILED: tag mismatch");
    setRunState("Ready", true);
    return;
  }
  const decoder = new TextDecoder();
  decryptOutput.value = decoder.decode(plaintext);
  setRunState("Ready", true);
  appendLog(`DECRYPT COMPLETE (${backend.toUpperCase()})`);
}

function exportSnapshotPng() {
  if (!snapshotList.length) {
    appendLog("EXPORT ERROR: no snapshot loaded");
    return;
  }
  const snapshot = snapshotList[currentSnapshotIndex];
  const masks = flowInfo[snapshot.name]?.xorMasks || null;
  const canvas = document.createElement("canvas");
  const bitSize = 6;
  const padding = 16;
  const labelWidth = 90;
  const hexWidth = 140;
  const rowHeight = bitSize + 6;
  const width = labelWidth + 64 * bitSize + hexWidth + padding * 2;
  const laneCount = getLaneCount(backendSelect.value);
  const snapshotLanes = parseStateLanes(snapshot.state, laneCount);
  const maskLanes = masks ? parseStateLanes(masks, laneCount) : null;
  const height = padding * 2 + laneCount * rowHeight + 30;
  canvas.width = width;
  canvas.height = height;
  const ctx = canvas.getContext("2d");

  ctx.fillStyle = "#0b1012";
  ctx.fillRect(0, 0, width, height);
  ctx.fillStyle = "#d7e2e5";
  ctx.font = "12px JetBrains Mono";
  ctx.fillText(`Snapshot: ${snapshot.name}`, padding, 20);

  for (let lane = 0; lane < laneCount; lane += 1) {
    const bits = laneToBits(snapshotLanes[lane]);
    const maskBits = maskLanes ? laneToBits(maskLanes[lane] || 0n) : null;
    const y = padding + 30 + lane * rowHeight;
    ctx.fillStyle = "#7a8b90";
    ctx.fillText(`lane[${lane}]`, padding, y + bitSize);
    for (let bit = 0; bit < 64; bit += 1) {
      const x = padding + labelWidth + bit * bitSize;
      ctx.fillStyle = bits[bit] ? "#7dd6a7" : "#0f1a1d";
      ctx.fillRect(x, y, bitSize - 1, bitSize - 1);
      if (overlayToggle.checked && maskBits && maskBits[bit] === 1) {
        ctx.strokeStyle = "#d4767b";
        ctx.strokeRect(x, y, bitSize - 1, bitSize - 1);
      }
    }
    ctx.fillStyle = "#d7e2e5";
    const hex = snapshotLanes[lane].toString(16).padStart(16, "0");
    ctx.fillText(`0x${hex}`, padding + labelWidth + 64 * bitSize + 8, y + bitSize);
  }

  const link = document.createElement("a");
  link.download = `snapshot-${snapshot.name}.png`;
  link.href = canvas.toDataURL("image/png");
  link.click();
  appendLog("SNAPSHOT PNG EXPORTED");
}

function runLayoutSmokeTests() {
  const errors = [];
  const testAsconState = new Array(5).fill(0n);
  const testKeccakState = new Array(25).fill(0n).map((_, i) => BigInt(i));

  renderState(testAsconState, "ascon");
  if (stateGrid.querySelectorAll(".state-cell").length !== 5) {
    errors.push("ASCON should render 5 lanes.");
  }

  renderState(testKeccakState, "keccak");
  if (stateGrid.querySelectorAll(".state-cell").length !== 25) {
    errors.push("Keccak should render 25 lanes.");
  }

  renderState(testAsconState, "ascon");
  renderState(testKeccakState, "keccak");
  renderState(testAsconState, "ascon");
  if (stateGrid.querySelectorAll(".state-cell").length !== 5) {
    errors.push("Switching back to ASCON should restore 5-lane layout.");
  }

  if (errors.length) {
    errors.forEach((msg) => appendLog(`TEST FAIL: ${msg}`));
  } else {
    appendLog("TEST PASS: dynamic lane/grid mode switching");
  }
}

syncVisualizationLayout(backendSelect.value);
generateKeyNonce();
setRunState("Idle", false);
sessionBackend.textContent = `Backend: ${backendSelect.value.toUpperCase()}`;
runLayoutSmokeTests();

setInterval(cycleLog, 4000);

toggleAlgo.addEventListener("click", toggleAlgorithm);
backendSelect.addEventListener("change", () => {
  currentAlgo = backendSelect.value.toUpperCase();
  algoLabel.textContent = currentAlgo;
  toggleAlgo.textContent = currentAlgo === "ASCON" ? "Switch to Keccak" : "Switch to Ascon";
  sessionBackend.textContent = `Backend: ${currentAlgo}`;
  syncVisualizationLayout(backendSelect.value);
  if (snapshotList.length) {
    renderSnapshot(currentSnapshotIndex);
  }
  glitchState();
});

generateBtn.addEventListener("click", generateKeyNonce);
encryptBtn.addEventListener("click", encrypt);
decryptBtn.addEventListener("click", decrypt);
prevSnapshot.addEventListener("click", prevSnapshotStep);
nextSnapshot.addEventListener("click", nextSnapshotStep);
autoPlay.addEventListener("click", toggleAutoplay);
overlayToggle.addEventListener("change", () => renderSnapshot(currentSnapshotIndex));
exportBtn.addEventListener("click", exportSnapshotPng);
snapshotRange.addEventListener("input", (event) => {
  const index = Number(event.target.value);
  renderSnapshot(index);
});
speedSelect.addEventListener("change", () => {
  if (autoplayId) {
    toggleAutoplay();
    toggleAutoplay();
  }
});
advancedToggle.addEventListener("click", () => {
  const isCollapsed = advancedContent.classList.contains("collapsed");
  advancedContent.classList.toggle("collapsed", !isCollapsed);
  advancedContent.classList.toggle("expanded", isCollapsed);
  advancedToggle.textContent = isCollapsed ? "Hide" : "Show";
});
