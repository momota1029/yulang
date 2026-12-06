# I-137 C665: coalescing RawError token ranges

Source pin: `5000431825d0f1bb0aac32d4f765054f8a57eaa2`.
The read-only review uses [structural_diagnostic.rs](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/structural_diagnostic.rs#L352-L411), blob `a125d90461f9b9e2f5b8227787bc75d234fc7649`.
Inside one already selected unsuppressed frame, consecutive Error tokens
with nonempty byte ranges and exact touching endpoints extend the open
run. A gap, non-Error child (including the separate Missing branch), or
end flushes it. The run retains its first raw child index, and flushing
uses the same frame's direct-root ordinal. This is a source-read result,
not a fresh execution.

For any `Run start end parts` and **positive-width** target interval,
the encloser interferes exactly when a fragment interferes if all parts
have the same known or unknown owner. It also preserves the actual C662
`recoverySafe` boolean when replacing one consecutive run by its
fragments amid arbitrary unchanged earlier/later recovery lists.
The proof compiles the existing C662 observer body unchanged; only the
import is replaced by Std in the extracted replay.

Two exceptions are exact, not fuzzy approximations: an empty caller
window at the internal splice has no positive fragment overlap, while
the encloser overlaps under the raw positive-range predicate; merging
across a real gap invents overlap. Zero-width Missing is a different
record and is never coalesced as a positive Error fragment. Its endpoint
incidence is preserved by keeping it as a record. This does not claim
record counts, first occurrence address, checked `u32` limits, or full
Rust CST are invariant. Exact verification of the existing same-parser
observation is still pending, and I-137 remains unfrozen.

Run `bash notes/design/i137-c665/replay.sh CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT`.
