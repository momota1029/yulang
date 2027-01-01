"""Reuse a single Prelude across changed consumers, errors and independent methods."""
from pathlib import Path
import sys

out = Path(sys.argv[1])
out.mkdir(exist_ok=True)
clients = [
    "use std::stats::*\nmy old x = mean [x,2]\nsay: old 4",
    "use std::stats::mean\nmy g (x:float) = mean [x,6.0]\nmy h x = g x\nsay: h 8",
    "use std::stats::*\nmy fresh x = old x\nsay: fresh 1",
    'use std::stats::mean\nmy next x = mean [x,2]\nsay: next "oops"',
    "use std::stats::*\nmy changed x = mean [x,4]\nsay: changed 6",
    "use std::stats::*\nstruct A {v:int}\nsay: mean [2,4]",
    "use std::stats::series::*\nsay: rolling_mean 2 [1.0,3.0]",
    "use std::stats::mean\nsay: mean [8,6]",
]
defs = """our choose b x y = if b: x else: y
pub role Test 's:
    pub s.pick x b = choose b s x
    pub s.same = s
impl Test 's
"""
for expr in [
    'say: (2).pick 3 true\nsay: "abc".pick "def" false',
    "say: (2).pick 3 4",
    "say: (2).pick 3.5 true",
    "say: (2.5).pick 3 false",
    "my a = (2).pick 3\nsay: a false",
    'say: (2).same\nsay: "abc".same',
    "say: (2).pick (1 2) true",
]:
    clients.append(defs + expr)
for i, text in enumerate(clients):
    (out / f"client{i:02}.yu").write_text(text + "\n")
