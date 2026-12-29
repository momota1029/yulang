function fib(n) {
  let x = 0n, y = 1n, sign = 1n;
  for (let bit = 31 - Math.clz32(n); bit >= 0; --bit) {
    const a = x*x, b = y*y;
    const even = 2n*(b-a-sign) - a;
    const odd = a + b;
    if ((n >> bit) & 1) {
      x = odd;
      y = even + odd;
      sign = -1n;
    } else {
      x = even;
      y = odd;
      sign = 1n;
    }
  }
  return x;
}

const n = Number(process.argv[2]);
for (let i = 0; i < 15; ++i) {
  const start = process.hrtime.bigint();
  const x = fib(n + i);
  const ns = process.hrtime.bigint() - start;
  console.log(String(x), String(ns));
}
