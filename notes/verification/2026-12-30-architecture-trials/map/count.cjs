const text = require("node:fs").readFileSync(process.argv[2], "utf8")
function solve(text) {
  const words = text.split(" ")
  const counts = new Map()
  for (const k of words) counts.set(k, (counts.get(k) || 0) + 1)
  let result = 0
  for (const [k, n] of counts) result += k.length * n * n
  return result
}
for (let i = 0; i < 6; i++) {
  const a = process.hrtime.bigint()
  const v = solve(text)
  const b = process.hrtime.bigint()
  console.log(v, String(b - a))
}
