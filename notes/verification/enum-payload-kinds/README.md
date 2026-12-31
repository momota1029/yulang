# Direct enum payloads in written signatures

An enum declaration such as `enum token 'a = item 'a | none` commits its
parameter to kind Type: the payload of `item` is a value. A declaration
using both `token 'e` and `()->['e] int` for the same variable must
therefore fail before it is called (§4.2). This applies also to direct
structure fields, with their existing binder scopes. The diagnostic points to
both occurrences in source order. Arguments of a phantom parameter are not
evidence. A type merely appearing *inside* an enum's compound payload does
not acquire a new kind witness from this rule.

From the repository root, run
`python3 notes/verification/enum-payload-kinds/check.py /absolute/path/to/yulang`.
Add `--before /absolute/path/to/old-yulang --json report.json` to record the
paired observations. This checks both CLI entry points, known owners and
shadowing, module-local byte offsets, and lack of output before rejection.
After building the Playground, run
`node notes/verification/enum-payload-kinds/check-playground.mjs "$PWD"`
for single-source checks and edit/restore comparisons. The native regression
is `enum_payloads_witness_value_kinds_before_specialization`.
