function pair(n) {
  if (n === 0) return [0n, 1n];
  const [a, b] = pair(n >> 1);
  const c = a * (2n*b - a);
  const d = a*a + b*b;
  return n & 1 ? [d, c+d] : [c, d];
}

const n = Number(process.argv[2]);
for (let i = 0; i < 15; ++i) {
  const start = process.hrtime.bigint();
  const [a] = pair(n + i);
  const ns = process.hrtime.bigint() - start;
  console.log(String(a), String(ns));
}
