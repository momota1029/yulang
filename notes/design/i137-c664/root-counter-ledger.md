# Keep four counters apart

The pinned [structural walk](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/structural_diagnostic.rs#L240-L352)
increments its raw child index for both nodes and tokens. At a Root it
assigns the next direct-root ordinal only in the node arm. The global
emitted-record ordinal is incremented at structural emission. A kind
path and internal ordinal path are separate; the public Rust recovery
projection keeps the former and the direct-root and emitted ordinal,
not the internal raw indices. These are not the lexical written-block
ordinal, nor a green allocation identity.

The local theorem computes counts and byte sums for any already selected
prefix, with record counts supplied per completed element. A clean token
increases the raw index and byte start, not either ordinal. A clean node
also increases the direct-root ordinal. Changing an earlier node's
record count alone can change the global record ordinal at fixed raw
index, node ordinal and bytes. The word 'clean' here means zero emitted
records for that element and does not assert that a source edit is
clean. Token error runs can batch actual emissions; the model uses the
final count of each completed element and does not reconstruct those runs
or the checked-u32 limit.

For ordinary direct Missing, Invalid, Error and token-run push, Rust
passes the parent frame's direct-root owner; the depth-limited node
branch instead passes the child owner. Immediately under the Root those
differ (none versus some), even though prefix counters are known. Below
an ordinary direct-root node they agree if no new Root is entered. An
unknown owner is not evidence the recovery is irrelevant; test byte
incidence independently.

Check the exact [full parse projection](https://github.com/momota1029/yulang/blob/5000431825d0f1bb0aac32d4f765054f8a57eaa2/crates/yu-syntax/src/full_parse.rs#L254-L285)
and structural-walk hashes with `bash replay-counters.sh CHECKOUT PINNED_YU_SYNTAX_SRC LEAN_BINARY EMPTY_OUTPUT`. No Rust binary was run.
