// Second program, written separately from nonadjacent.py and check.py, without a search.
// A function F on the rows is the distance to the sorted row if F(sorted) = 0, no allowed swap lowers F by more than 1,
// and every other row has an allowed swap that lowers F by exactly 1. This is tested for the formula
//   F(p) = n - c(p) + 2 * ceil(b(p) / 2)
// at every row for n = 5 up to the first argument, and at random rows for larger n.
//
// usage: node local_check.js [n, default 9] [random rows per n, default 20000] [seed, default 1]
'use strict';
const NMAX = +(process.argv[2] || 9), SAMPLES = +(process.argv[3] || 20000);
let seed = +(process.argv[4] || 1) >>> 0;
function rnd(k) { // mulberry32, integer in [0, k)
  seed = (seed + 0x6D2B79F5) >>> 0; let t = seed;
  t = Math.imul(t ^ (t >>> 15), t | 1); t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
  return Math.floor(((t ^ (t >>> 14)) >>> 0) / 4294967296 * k);
}
function die(msg) { console.log('FAILURE ' + msg); process.exit(1); }

// One walk along each cycle, positions 0..n-1. A cycle of length L >= 2 is bad if it has L-1 steps +1 or L-1 steps -1.
const seen = new Uint32Array(256); let stamp = 0;
function F(p, n) {
  stamp++; let cost = 0, bad = 0;
  for (let i = 0; i < n; i++) {
    if (seen[i] === stamp) continue;
    let L = 0, up = 0, dn = 0, j = i;
    do { seen[j] = stamp; const k = p[j]; if (k === j + 1) up++; else if (k === j - 1) dn++; L++; j = k; } while (j !== i);
    cost += L - 1;
    if (L > 1 && (up === L - 1 || dn === L - 1)) bad++;
  }
  return cost + bad + (bad & 1);
}
function test(p, n) {
  const f = F(p, n); let down = f === 0;
  for (let i = 0; i < n; i++) for (let j = i + 2; j < n; j++) {
    let t = p[i]; p[i] = p[j]; p[j] = t;
    const g = F(p, n);
    t = p[i]; p[i] = p[j]; p[j] = t;
    if (g < f - 1) die('a swap lowers F by more than 1: ' + p.join(' '));
    if (g === f - 1) down = true;
  }
  if (!down) die('no swap lowers F: ' + p.join(' '));
  return f;
}

for (let n = 5; n <= NMAX; n++) { // all rows, Heap's algorithm
  const p = Array.from({ length: n }, (_, i) => i), c = new Array(n).fill(0);
  let count = 0, zero = 0, max = 0, atMax = 0;
  const visit = () => {
    count++; const f = test(p, n); if (f === 0) zero++;
    if (f > max) { max = f; atMax = 0; } if (f === max) atMax++;
  };
  visit();
  for (let i = 1; i < n;) {
    if (c[i] < i) { const k = i & 1 ? c[i] : 0, t = p[k]; p[k] = p[i]; p[i] = t; visit(); c[i]++; i = 1; } else { c[i] = 0; i++; }
  }
  if (zero !== 1 || max !== n + 1) die('n=' + n);
  console.log(`n=${n} all ${count} rows pass, largest value ${max} at ${atMax} rows`);
}

function shuffle(a) { for (let i = a.length - 1; i > 0; i--) { const j = rnd(i + 1), t = a[i]; a[i] = a[j]; a[j] = t; } return a; }
function randomRow(n, kind) {
  const p = Array.from({ length: n }, (_, i) => i);
  if (kind === 0) return shuffle(p);
  const pool = []; // blocks become a shift by one, stay fixed or go to a pool that is shuffled
  for (let s = 0; s < n;) {
    const L = Math.min(n - s, 1 + rnd(kind === 1 ? 4 : 9)), r = rnd(8);
    if (r < 5) { const up = rnd(2); for (let i = 0; i < L; i++) p[s + i] = s + (i + (up ? 1 : L - 1)) % L; }
    else if (r < 7) for (let i = 0; i < L; i++) pool.push(s + i);
    s += L;
  }
  const q = shuffle(pool.slice()); pool.forEach((x, i) => { p[x] = q[i]; });
  return p;
}
for (const n of [11, 12, 15, 20, 30, 50]) {
  for (let s = 0; s < SAMPLES; s++) test(randomRow(n, s % 3), n);
  console.log(`n=${n} ${SAMPLES} random rows pass`);
}
