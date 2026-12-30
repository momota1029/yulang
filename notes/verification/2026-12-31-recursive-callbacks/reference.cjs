// Run node reference.cjs CASES, where CASES contains the .out files from cases.py.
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

function weighted(tree, i) {
  function add(z, v) {
    return z + i*v
  }
  return walk(tree, i, add)
}

function capture() {
  const tree = build(1, 8)
  let sum = 0
  for (let i = 0; i < 512; i++) sum += weighted(tree, i)
  return sum
}

class Stop {
  constructor(value) {
    this.value = value
  }
}

function handled(tree, i, early) {
  let state = i
  function step(z, v) {
    const reply = v + state
    if (early && state > 20) throw new Stop(reply)
    state += 1
    return z + reply
  }
  try {
    const answer = walk(tree, i, step)
    return answer + state
  } catch (stop) {
    if (stop instanceof Stop) return stop.value
    throw stop
  }
}

function resume() {
  const tree = build(1, 32)
  let sum = 0
  for (let i = 0; i < 32; i++) sum += handled(tree, i, false)
  return sum
}

function cut() {
  const tree = build(1, 32)
  let sum = 0
  for (let i = 0; i < 32; i++) sum += handled(tree, i, true)
  return sum
}

function main(cases) {
  const rows = []
  for (const runCase of [capture, resume, cut]) {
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
