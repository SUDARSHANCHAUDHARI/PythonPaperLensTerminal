#!/usr/bin/env node
// Twin check: runs the three.js page's own code (cut out of ThreeJSPaperLens/index.html by its section markers, the
// way that repo's checks/lens-check.mjs cuts it) and paperlens.py side by side, and compares them number by number.
//   1. The light set-up: envLookup, LAMP (lampInWorld), FOCUS (focusOffset), LENS_VIEW, ENV_FILL.
//   2. resize() and paintPaper() at five window sizes, each in its own page instance with a seeded Math.random:
//      view, lens radius, the render-target and drawing-buffer sizes, the camera's projection and view matrices,
//      and every call paintPaper makes on its canvas (speckles, fold, masthead, headline, halftone dots, columns,
//      In Brief) -- before and after the fonts are ready. The canvas measures text with paperlens.py's width table.
//   3. The animation loop: the page's own loop body, run for 900 frames with jittered frame times, 0.2 s stalls,
//      the HDR landing, pointer moves, zoom clicks and wheel turns, reduced motion and a resize. Every frame:
//      t, the HDR crossfade, target, pos, the glass and caustic positions, uLens, uBelow, uSpan, uRad, uZoom, the chip
//      and the projection the camera has while it draws the page under the lens.
// Usage: node checks/js-twin.mjs [--control]
// Exit 0 match, 1 differ, 2 setup error. --control makes the page's first frame 1e-6 s longer, so it must exit 1.
import { existsSync, readFileSync } from 'node:fs';
import { execFileSync } from 'node:child_process';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
process.on('uncaughtException', (e) => { console.error(e); process.exit(2); });   // a crash is 'cannot run' (2), not 'differs' (1)

const TOL = 1e-9;
const CONTROL = process.argv.includes('--control');
const repo = resolve(dirname(fileURLToPath(import.meta.url)), '..');
const pageDir = resolve(repo, '../../ThreeJS/ThreeJSPaperLens');
const page = join(pageDir, 'index.html');
const vendor = join(pageDir, 'checks/vendor/three.module.js');

const fail = (msg) => { console.error(msg); process.exit(2); };
if (!existsSync(page)) fail(`Twin page not found: ${page}\nCheck out ThreeJSPaperLens at ../../ThreeJS/ThreeJSPaperLens, relative to this repository.`);
if (!existsSync(vendor)) fail(`three.js r170 not found at ${vendor}\nThe page repo's checks keep it in checks/vendor/; fetch it there first.`);
const src = readFileSync(page, 'utf8');
const between = (a, b, what) => {
  const i = src.indexOf(a);
  const j = i < 0 ? -1 : src.indexOf(b, i + a.length);
  if (i < 0 || j < 0) fail(`${what} not found in ${page} (markers "${a}" .. "${b}")`);
  return src.slice(i, j);
};
const line = (re, what) => {
  const m = src.match(re);
  if (!m) fail(`${what} not found in ${page}`);
  return m[0];
};
let THREE;
try {
  THREE = await import(pathToFileURL(vendor).href);
} catch (err) {
  fail(`three.js did not load from ${vendor}: ${err.message}`);
}

// The page's own code, by section. Only the desk (TextureLoader), the caustic's canvas texture, the HDR fetch and
// the visit counter are left out: they load files and draw, and compute nothing the terminal uses.
const code = [
  line(/const DPR = [^\n]+\n/, 'DPR'),
  line(/renderer\.setPixelRatio\(DPR\);\n/, 'renderer.setPixelRatio'),
  between('/* ---------- light: a real photographed room', '/* ---------- the newspaper', 'the light section'),
  between('/* ---------- the newspaper, drawn into a canvas', '/* ---------- the desk', 'the newspaper section'),
  between('/* ---------- the magnifying glass', '\nfetch(', 'the glass section'),
  between('/* ---------- sizing ---------- */', '/* ---------- controls ---------- */', 'the sizing section'),
  between('/* ---------- controls ---------- */', '/* ---------- loop ---------- */', 'the controls section'),
  between('/* ---------- loop ---------- */', '// visit counter', 'the loop section'),
].join('\n');
const chipM = src.match(/<output id="zoom-v"[^>]*>([^<]*)<\/output>/);
if (!chipM) fail(`the zoom chip <output id="zoom-v"> not found in ${page}`);
const chipText = chipM[1];
const hdrM = src.match(/new RGBELoader\(\)\.load\(url, (\(hdr\) => \{[\s\S]*?\n {4}\}), undefined,/);
if (!hdrM) fail(`the RGBELoader callback not found in ${page}`);

// A CanvasRenderingContext2D that records every call and every state assignment, and measures text with the
// width table paperlens.py prints (Python has no web fonts; both sides lay out with the same widths).
function makeRecorder(ops, metric) {
  const g = {};
  const state = { font: '10px sans-serif' };
  for (const p of ['fillStyle', 'strokeStyle', 'textBaseline', 'font', 'textAlign', 'lineWidth']) {
    Object.defineProperty(g, p, {
      get: () => state[p],
      set: (v) => { ops.push(['set', p, v && v.isGradient ? 'gradient' : v]); state[p] = v; },
    });
  }
  for (const n of ['fillRect', 'fillText', 'beginPath', 'moveTo', 'lineTo', 'stroke', 'save', 'restore', 'rect', 'clip', 'arc', 'fill']) {
    g[n] = (...a) => { ops.push([n, ...a]); };
  }
  g.createLinearGradient = (...a) => {
    ops.push(['createLinearGradient', ...a]);
    return { isGradient: true, addColorStop: (o, c) => { ops.push(['addColorStop', o, c]); } };
  };
  g.measureText = (text) => {
    const size = parseFloat(state.font.match(/([0-9.eE+-]+)px/)[1]);
    const wt = state.font.split(' ').find((t) => /^\d+$/.test(t));
    const weight = wt ? Number(wt) : 400;
    let em = 0;
    for (const ch of text) em += ch in metric.charEm ? metric.charEm[ch] : metric.charEmDefault;
    return { width: em * size * (weight >= 600 ? metric.boldWidth : 1) };
  };
  return g;
}

// One page load: the cut sections run in order with the browser's objects replaced by small stand-ins.
function makePage({ w, h, dpr, seed, metric, deltas }) {
  const M = Object.create(Math);
  const lehmer = (s) => () => ((s = (s * 16807) % 2147483647) / 2147483647);
  M.random = lehmer(seed);
  const win = { innerWidth: w, innerHeight: h, devicePixelRatio: dpr, addEventListener() {} };
  const ops = { list: [] };
  const pageCanvas = { width: 300, height: 150, getContext: () => { ops.list = []; return makeRecorder(ops.list, metric); } };
  const handlers = {};
  const el = (id) => ({ id, textContent: '', addEventListener: (type, fn) => { handlers[`${id}:${type}`] = fn; } });
  const elements = { 'zoom-out': el('zoom-out'), 'zoom-in': el('zoom-in'), 'zoom-v': el('zoom-v') };
  elements['zoom-v'].textContent = chipText;   // the chip's text as the page's HTML has it
  const timers = [];
  const document = {
    createElement: () => pageCanvas,
    getElementById: (id) => elements[id],
    fonts: { load: () => new Promise(() => {}) },   // never: the FONT_WAIT timeout below is what makes the fonts ready
  };
  let loopFn = null, rw = 0, rh = 0, pr = 1, target = null, lensProj = null;
  const renderer = {
    setPixelRatio: (r) => { pr = r; },
    setSize: (a, b) => { rw = a; rh = b; },
    getDrawingBufferSize: (t) => t.set(rw * pr, rh * pr).floor(),   // three.js r170 WebGLRenderer
    capabilities: { getMaxAnisotropy: () => 16, maxTextureSize: metric.maxTexture },
    shadowMap: {},
    setRenderTarget: (t) => { target = t; },
    render: (scene, cam) => { if (target) lensProj = cam.projectionMatrix.toArray(); },   // the page alone, into rtPage
    setAnimationLoop: (fn) => { loopFn = fn; },
  };
  let di = 0;
  class Clock { getDelta() { return deltas[di++]; } }   // the frame times come from the scenario
  const T = { ...THREE, Clock };
  const perf = { nowMs: 0, now() { return this.nowMs; } };
  const reduceMotion = { matches: false };
  const env = {
    THREE: T, Math: M, window: win, document, renderer, performance: perf, reduceMotion,
    canvas: { addEventListener: (type, fn) => { handlers[`canvas:${type}`] = fn; } },
    setTimeout: (fn, ms) => { timers.push([fn, ms]); },
    scene: new THREE.Scene(), caustic: new THREE.Object3D(), url: 'blob:hdr', URL: { revokeObjectURL() {} },
  };
  const api = new Function(...Object.keys(env), `${code}
const hdrLanded = ${hdrM[1]};
return {
  hdr: () => hdrLanded({}),
  setup: () => ({ envLookup: envLookup.elements, LAMP: LAMP.toArray(), FOCUS: FOCUS.toArray(), LENS_VIEW, ENV_FILL }),
  geometry: () => ({ view: [view.w, view.h], lensR, rt: [rtPage.width, rtPage.height],
    uRes: lensUniforms.uRes.value.toArray(), pageScale: page.scale.toArray(), glassScale: glass.scale.x,
    causticScale: caustic.scale.x, canvas: [pageCanvas.width, pageCanvas.height], aspect: cam.aspect,
    proj: cam.projectionMatrix.elements, mwi: cam.matrixWorldInverse.elements }),
  state: () => ({ t, envFade, envFading, envIntensity: scene.environmentIntensity, fill: fill.intensity,
    uEnvOn: lensUniforms.uEnvOn.value, target: target.toArray(), pos: pos.toArray(), glass: glass.position.toArray(),
    caustic: caustic.position.toArray(), uLens: lensUniforms.uLens.value.toArray(),
    uBelow: lensUniforms.uBelow.value.toArray(), uSpan: lensUniforms.uSpan.value.toArray(), uRad: lensUniforms.uRad.value, uZoom: lensUniforms.uZoom.value,
    zoomText: zoomV.textContent }),
  resize: (a, b) => { window.innerWidth = a; window.innerHeight = b; resize(); },
};`)(...Object.values(env));
  // The FONT_WAIT timeout fires; Promise.race then resolves and its .then() sets fontsReady and calls resize().
  const fontsReady = async () => {
    const t = timers.find(([, ms]) => ms === 3000);
    if (!t) fail('the FONT_WAIT timeout was not found among the page\'s timers');
    t[0]();
    for (let k = 0; k < 5; k++) await new Promise((r) => setImmediate(r));
  };
  return { ...api, lensProj: () => lensProj, loop: () => loopFn, ops, handlers, perf, reduceMotion, fontsReady };
}

function python(args) {
  let text;
  try {
    text = execFileSync('python3', ['-B', join(repo, 'paperlens.py'), ...args], { encoding: 'utf8', maxBuffer: 1 << 30 });
  } catch (err) {
    fail(`paperlens.py ${args.join(' ')} failed: ${err.message}`);
  }
  return text.trim().split('\n').map((l) => JSON.parse(l));
}

const py = python(['--dump-twin']);
const setup = py[0];
if (!setup || setup.kind !== 'setup' || !Array.isArray(setup.frames)) fail('paperlens.py --dump-twin printed no setup line');
const metric = { charEm: setup.charEm, charEmDefault: setup.charEmDefault, boldWidth: setup.boldWidth, maxTexture: setup.maxTexture };

async function runPage() {
  const out = [];
  const first = makePage({ w: 1, h: 1, dpr: 1, seed: 1, metric, deltas: [] });
  out.push({ kind: 'setup', ...first.setup(), charEm: setup.charEm, charEmDefault: setup.charEmDefault,
    boldWidth: setup.boldWidth, seed: setup.seed, maxTexture: setup.maxTexture, sizes: setup.sizes, runSize: setup.runSize, frames: setup.frames });
  for (const [k, [w, h, dpr]] of setup.sizes.entries()) {
    const pg = makePage({ w, h, dpr, seed: setup.seed + k, metric, deltas: [] });
    const rec = { kind: 'resize', size: [w, h, dpr], fonts: false, ...pg.geometry() };
    if (k === 0) rec.ops = pg.ops.list;
    out.push(rec);
    await pg.fontsReady();
    out.push({ kind: 'resize', size: [w, h, dpr], fonts: true, ...pg.geometry(), ops: pg.ops.list });
  }
  const [w, h, dpr] = setup.runSize;
  const deltas = setup.frames.map((f) => f.delta);
  if (CONTROL) deltas[0] += 1e-6;
  const pg = makePage({ w, h, dpr, seed: setup.seed + 100, metric, deltas });
  await pg.fontsReady();
  const loop = pg.loop();
  if (typeof loop !== 'function') fail('the page did not call renderer.setAnimationLoop');
  setup.frames.forEach((f, i) => {
    pg.perf.nowMs = f.now;
    pg.reduceMotion.matches = f.still;
    let resized = false;
    for (const ev of f.events) {
      if (ev[0] === 'hdr') pg.hdr();
      else if (ev[0] === 'aim') pg.handlers['canvas:pointermove']({ clientX: ev[1], clientY: ev[2] });
      else if (ev[0] === 'zoomIn') pg.handlers['zoom-in:click']();
      else if (ev[0] === 'zoomOut') pg.handlers['zoom-out:click']();
      else if (ev[0] === 'wheel') pg.handlers['canvas:wheel']({ deltaY: ev[1], preventDefault() {} });
      else if (ev[0] === 'resize') { pg.resize(ev[1], ev[2]); resized = true; }
      else fail(`unknown scenario event ${JSON.stringify(ev)}`);
    }
    loop();
    const rec = { kind: 'frame', i, ...pg.state(), lensProj: pg.lensProj() };
    if (resized) Object.assign(rec, pg.geometry());
    out.push(rec);
  });
  return out;
}

function compare(name, js, pyRows) {
  const s = { values: 0, bad: 0, maxAbs: 0, maxRel: 0, worst: '', first: '' };
  const walk = (x, y, path) => {
    if (typeof x === 'number' && typeof y === 'number') {
      s.values++;
      const d = Math.abs(x - y);
      const rel = d === 0 ? 0 : d / Math.max(Math.abs(x), Math.abs(y));
      if (d > s.maxAbs) { s.maxAbs = d; s.worst = path; }
      if (rel > s.maxRel) s.maxRel = rel;
      // NaN on one side only must count: NaN > TOL is false, so test for 'not within' instead.
      const within = (Number.isNaN(x) && Number.isNaN(y)) || d <= TOL || rel <= TOL;
      if (!within && !s.bad++) s.first = `${path}: js ${x} python ${y}`;
    } else if (Array.isArray(x) && Array.isArray(y) && x.length === y.length) {
      x.forEach((v, i) => walk(v, y[i], `${path}[${i}]`));
    } else if (x && y && typeof x === 'object' && typeof y === 'object' && !Array.isArray(x) && !Array.isArray(y)) {
      const keys = new Set([...Object.keys(x), ...Object.keys(y)]);
      for (const k of keys) walk(x[k], y[k], `${path}.${k}`);
    } else {
      s.values++;
      const what = Array.isArray(x) && Array.isArray(y) ? `length js ${x.length} python ${y.length}` : `js ${JSON.stringify(x)} python ${JSON.stringify(y)}`;
      if (x !== y && !s.bad++) s.first = `${path}: ${what}`;
    }
  };
  if (js.length !== pyRows.length) {
    s.bad++;
    s.first = `line count: js ${js.length} python ${pyRows.length}`;
  } else {
    js.forEach((row, i) => walk(row, pyRows[i], `line ${i + 1}`));
  }
  console.log(`${s.bad ? 'FAIL' : 'PASS'}  ${name}: ${js.length} lines, ${s.values} values, ${s.bad} beyond ${TOL}, ` +
    `max abs diff ${s.maxAbs.toExponential(3)}${s.worst ? ` (${s.worst})` : ''}, max rel diff ${s.maxRel.toExponential(3)}`);
  if (s.bad) console.log(`      first difference: ${s.first}`);
  return s.bad === 0;
}

console.log(`page: ${page}`);
console.log(`three.js: ${THREE.REVISION === '170' ? 'r170' : `r${THREE.REVISION} (the page uses r170)`} from ${vendor}`);
if (CONTROL) console.log('control run: the page\'s first frame is 1e-6 s longer, the comparison must fail');
const js = await runPage();
const nOps = js.filter((r) => r.ops).reduce((a, r) => a + r.ops.length, 0);
const nFrames = js.filter((r) => r.kind === 'frame').length;
const ok1 = compare('setup (envLookup, LAMP, FOCUS)', js.slice(0, 1), py.slice(0, 1));
const nSize = 1 + setup.sizes.length * 2;
const ok2 = compare(`resize + paintPaper at ${setup.sizes.length} sizes (${nOps} canvas calls)`, js.slice(1, nSize), py.slice(1, nSize));
const ok3 = compare(`animation loop, ${nFrames} frames`, js.slice(nSize), py.slice(nSize));
process.exit(ok1 && ok2 && ok3 ? 0 : 1);
