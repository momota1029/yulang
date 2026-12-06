# Exact C651 replay: full archived Lean route, not a Rust observation

Fixed archive: `e6bdab26ea1c7767eaadc4b89bbf67018ae19705`;
Git tree `8b1ddfc35817b417fb17fca7fd18abc8cc2835e5`.
Root: `Yulang.GeneralDeclarativeI65I74SurfaceA2I136Goal651`.
The scripts read a supplied checkout and never update its Git refs or
write any object into its old build directory. A partial clone may supply
missing UTF-8 source blobs separately as supplements, verified against
the exact tree. The capture refuses an absent or mismatched input.

1. Capture the ordered source closure with `capture-c651-archive.py`.
   Expected ordered manifest SHA-256:
   `fb0d00758acbb0257bf0a098de5be6602a97587ff09a51460c3a9472e0ea2b59`.
   Check the header graph independently with `check-archive-import-graph.py`
   using Lean's `--deps`.
2. Reuse prior objects only from a supplied strict Lean 4.35.0 cache rooted
   in its original checkout. `plan-legacy-cache.py` selects byte-identical
   source and matching Lake traces; use `NativeLeanCacheHash.lean` with
   that result's `cache.tsv` to independently hash each input and output.
   Write its stdout as `hash-result.tsv` in the plan directory. The
   builder takes only verified cache objects with recursively available
   cache imports; anything else is built locally.
3. `build-original-closure.py SOURCE PLAN EMPTY_OUTPUT LEAN WORKERS`
   directly issues `lean -j 1 --trust=0 -DwarningAsError=true` on each
   missing module, with read-only links to cached objects. Build logs,
   the per-module source and object ledger, and the exact closure stay
   separate. For no cache, use a plan with `{}` in `cache.json` and
   an empty `hash-result.tsv`. Do not conflate the archived import graph
   with building every target in the current Yulang checkout.
4. `replay-joined-archive.sh WORK_REPO LEAN FULL_BUILD C671_PACKET_BUILD
   EMPTY_OUTPUT C650_FIXTURES` rebuilds the unchanged C670 bridge against
   the real archive instead of its static-only projection. Only the new
   bridge import shim changes. The normal resolver, wire, and source
   traces are from exact C651/C648; test-supplied products are controlled
   values, not Rust-owned syntax trees.

No step installs or runs Rust, checks the actual native parse/recovery
equivalence, freezes I-137, or changes archived production files.
