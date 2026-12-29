const readline = require("node:readline");

function dot() {
  const v = new Float64Array(200000);
  for (let i = 0; i < v.length; ++i) v[i] = (i - 100000) * 0.25;
  let sum = 0;
  for (let i = 0; i < v.length; ++i) sum += v[i] * v[i];
  return sum;
}

function rows(n) {
  const a = new Float64Array(n * n);
  for (let i = 0; i < n; ++i)
    for (let j = 0; j < n; ++j)
      a[i*n+j] = i === j ? 4 : (i-j)/256;
  return a;
}

function product() {
  const n = 256, a = rows(n), b = new Float64Array(n*n);
  for (let i = 0; i < n; ++i)
    for (let j = 0; j < n; ++j)
      b[i*n+j] = (i+j < n ? i+2*j-n : i-j)/128;
  const u = new Float64Array(n).fill(1);
  const c = new Float64Array(n*n);
  for (let i = 0; i < n; ++i)
    for (let k = 0; k < n; ++k) {
      const x = a[i*n+k];
      for (let j = 0; j < n; ++j) c[i*n+j] += x*b[k*n+j];
    }
  let total = 0;
  for (let i = 0; i < n; ++i) {
    let s = 0;
    for (let j = 0; j < n; ++j) s += c[i*n+j]*u[j];
    total += s*u[i];
  }
  return total;
}

function gram() {
  const n = 96, a = rows(n), g = new Float64Array(n*n);
  for (let i = 0; i < n; ++i)
    for (let j = 0; j < n; ++j) {
      let s = 0;
      for (let k = 0; k < n; ++k) s += a[i*n+k]*a[j*n+k];
      g[i*n+j] = s;
    }
  return g[0]+g[7*n+24]+g[n*n-1];
}

function fib(n) {
  return n < 2 ? n : fib(n-1)+fib(n-2);
}

function division() {
  let acc = 0;
  for (let n = 60000; n > 0; --n) acc += Math.trunc(n / -7) + (-n) % 13;
  return acc;
}

const cases = [dot, product, gram, () => fib(24), division];
console.log("ready");
readline.createInterface({input: process.stdin}).on("line", line => {
  const [idx, count] = line.split(" ").map(Number);
  let sum = 0;
  for (let i = 0; i < count; ++i) sum += cases[idx]();
  console.log(sum);
});
