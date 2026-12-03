# C615 design: share authored declaration entries and S2 ranks

I-116 and the C614 physical/legacy gates remain unchanged references. Do not adopt hidden positions, reinterpret arithmetic rank as an owner, change original byte coordinates, or move the where reservation behind the impl reservation. No parser/Rust, K2, independent source reference or frozen goals change.

1. S2: for every original file/span marker, rank stored at the source owner, clamped at end, gives the exact existing reservation; all statements and all call indices, including invalid input, retain the entire Option Prefix.
2. Combine the C614 authored-entry scan and the prefix rank table into one tail-recursive walk through the original located rows. Prove both exact projections, preserving ordinals even for unrelated declarations. The resulting entries/ranks stay attached to the original lexical receipt, not external input.
3. Feed that same table to S2, keep the original correlated S4 scheme and solver result, and then keep C614's dispatch and physical/legacy gates. Prove exact equality of complete reports and wires on every byte input (not just boolean agreement). Check the positive owner 7 has reservation 63 before 62, plus malformed/ambiguous/late output/K2/destination and original input readback.

Quantifiers: every row list and starting counters/accumulators for the fusion; every file and position for table; every byte input and original call index for S2/S4/preparation/evaluations; every claimed report/wire for gates. No selected judgment or successful input assumed in the outer equality. Focused Lean strict replay only; no runtime speedup asserted without evidence.
