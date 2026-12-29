const n = Number(process.argv[2]);
for (let i = 0; i < 15; ++i) {
  const start = process.hrtime.bigint();
  let a = 0n, b = 1n;
  for (let k = 0; k < n+i; ++k) {
    const c = a + b;
    a = b;
    b = c;
  }
  const ns = process.hrtime.bigint() - start;
  console.log(String(a), String(ns));
}
