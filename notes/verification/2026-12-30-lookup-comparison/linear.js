function value(n) {
  let a = 0, b = 1;
  for (let i = 0; i < n; ++i) {
    const c = a + b;
    a = b;
    b = c;
  }
  return a;
}
const xs = Array.from({length: 4111}, (_, i) => 3 + (i*i*313 + 17*i) % 53);
for (let p = 0; p < 15; p++) {
  const a = process.hrtime.bigint();
  let total = 0;
  const keys = new Int32Array(64);
  const results = new Float64Array(64);
  for (let k = p; k < p+4096; k++) {
    const x = xs[k];
    const i = x & 63;
    if (keys[i] !== x) {
      keys[i] = x;
      results[i] = value(x);
    }
    total += results[i];
  }
  const b = process.hrtime.bigint();
  console.log(total, String(b-a));
}
