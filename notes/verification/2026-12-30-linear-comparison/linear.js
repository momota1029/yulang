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
  for (let k = p; k < p+4096; k++) total += value(xs[k]);
  const b = process.hrtime.bigint();
  console.log(total, String(b-a));
}
