# C651 reading correction (companion to the frozen README)

The top-level inputs of C651 are the original file bundle and the original
occurrence, but this does not mean every clause of its displayed proposition
has only those two binders. The first conjunct of
[ScopedDiagnosticOccurrenceI136651](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Goal651.lean#L35-L43)
quantifies locally over a packed entry and a loaded method roster under
`StaticWritten files q p s`. The second conjunct is the reverse judgment for
every submitted output. The input-only form is `input_only_iff651` in the
[pinned proof](https://github.com/momota1029/yulang/blob/e6bdab26ea1c7767eaadc4b89bbf67018ae19705/lean/Yulang/GeneralDeclarativeI65I74SurfaceA2I136Proof651.lean).
It expresses the internal static witness existentially and does not demand
a roster, fault list, candidate, or chosen witness from the caller.

C651's `OccurrenceWritten` is the old lexical condition, not native
`yu-syntax` conformance. Reproducing the old comment and invalid-argument
acceptances refutes the stronger native-reading interpretation, not the
quantified C651 theorem. The original declaration and README remain intact.

The two stable links for the original README's deferred scope are
[spec §6.2, lines 73–75](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/spec/06-roles.md#L73-L75)
and [C650 independent audit §7](https://github.com/momota1029/yulang/blob/1258475ea30ce155b49846f96b4a588a854902c7/notes/design/supervisor-audit-2026-12-05-c650/README.md#L91-L97).
Role declarations or bare child impls outside the old packer retain the
documented scope limitation.
