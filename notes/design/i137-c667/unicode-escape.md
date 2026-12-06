# Local Unicode escape body, including malformed-run recovery

After taking the maximal ASCII hex prefix, the scanner separates malformed content from the first caller sentinel: brace, percent, exact delimiter, or EOF. A brace is consumed only by the escape. Percent and caller quote are left untouched. An empty escape before a brace requires a hex Missing; an immediate close/percent/EOF with no hex requires two local Missing slots. A nonempty malformed payload is not also counted as absent hex. This partitions the original source without dropping characters.

A first draft that stepped one scalar at a time into a wrong-width quote run failed a distinguishing control. The pinned literal text scanner explicitly consumes the entire maximal quote run after rejecting it as a delimiter. We corrected the scanner model to do this and checked that the same case now neither fabricates a closing subrun nor absorbs a later actual delimiter. This models the local no-fence scanner before a continuation, not full syntax, Unicode scalar validation, or a Rust execution.

Eleven strict declaration checks and fourteen comparisons, including twelve exact literals extracted from the pinned Rust tests. We compare the local escape-owned pieces only, not the whole-file recovery assertions in those Rust tests.
