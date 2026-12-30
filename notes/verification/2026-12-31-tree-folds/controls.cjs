// Run node controls.cjs CASES, where CASES contains the .out files from trees.py.
"use strict"

const { readFileSync } = require("node:fs")
const { join } = require("node:path")
const { hrtime } = require("node:process")

function build(lo, hi) {
  if (hi <= lo) return null
  const mid = Math.floor((lo + hi) / 2)
  return { left: build(lo, mid), v: mid, right: build(mid + 1, hi) }
}

function walk(tree, z, visit) {
  if (tree === null) return z
  const a = walk(tree.left, z, visit)
  const b = visit(a, tree.v)
  return walk(tree.right, b, visit)
}

function mix(z, v) {
  return (z * 31 + v) % 1_000_003
}

function inorder() {
  const tree = build(1, 2048)
  return [0, 1, 2, 3, 4, 5].reduce((s, seed) => s + walk(tree, seed, mix), 0)
}

function above(tree, k) {
  function visit(z, v) {
    return v > k ? z + v : z
  }
  return walk(tree, 0, visit)
}

function captured() {
  const tree = build(1, 2048)
  return [0, 1, 2, 3, 4, 5].reduce((s, i) => s + above(tree, 350 * i), 0)
}

function grow(i, n) {
  if (n === 1) return i % 11 === 0 ? { tag: "input" } : { tag: "lit", v: i }
  const half = Math.floor(n / 2)
  const a = grow(i, half)
  const b = grow(i + half, half)
  return { tag: i % 3 === 0 ? "sub" : "add", a, b }
}

function evaluate(x, tree) {
  switch (tree.tag) {
    case "lit": return tree.v
    case "input": return x
    case "add": return evaluate(x, tree.a) + evaluate(x, tree.b)
    case "sub": return evaluate(x, tree.a) - evaluate(x, tree.b)
  }
}

function expr() {
  const tree = grow(1, 1024)
  return [1, 2, 3, 4, 5, 6, 7, 8].reduce((s, x) => s + evaluate(x, tree), 0)
}

function main(cases) {
  const rows = []
  for (const runCase of [inorder, captured, expr]) {
    const name = runCase.name
    const expected = Number(readFileSync(join(cases, name + ".out"), "utf8").trim())
    // Group -1 is the warmup. Keep checks and output outside the interval.
    for (let group = -1; group < 6; group++) {
      for (let run = 0; run < 16; run++) {
        const start = hrtime.bigint()
        const answer = runCase()
        const elapsed = hrtime.bigint() - start
        if (answer !== expected) {
          throw new Error(`${name} group ${group} run ${run} got ${answer}, expected ${expected}`)
        }
        if (group >= 0) rows.push(`${name}\t${group}\t${run}\t${elapsed}`)
      }
    }
  }
  console.log(rows.join("\n"))
}

main(process.argv[2])
