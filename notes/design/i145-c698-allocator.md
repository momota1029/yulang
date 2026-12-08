# C698, first obligation: allocate before quantifying

The one C697 structural traversal maintains a numeric cutoff. A Step's
result, all internal Need entries, and the retained Frame must mention
only names below that cutoff. Family centres and rigid effect IDs do
not consume it. At pure let use, the saved local interval starts at
the counter on RHS entry and ends at its own returned counter.
A fresh use relabels just that interval, leaving all captured names
untouched and moving its checking ledger too. Prove this on the actual
visit output for any compatible initial environment. Relate this to
the finite intermediate ledger: an out-of-cut meta must never be
turned into a fixed capture. This proof is independent of solvability.

Use the C696/C697 algorithms unmodified, including their actual failure
paths. Then connect exact model proofs via the constructors and the
existing actual family/ground initial deferrals. Do not freeze the
entry or three statements if the universal readback still fails.
