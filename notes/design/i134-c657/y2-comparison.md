# Scope of the Yulang2 comparison

Archived audit branch: 55574b6052ef1534fd0fc36d6d3617ebede59a0e.

- [ROLE-MORE-001/002](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/y2-claims-role-boundaries-cycle-2.md#L5-L6):
  known ordinary nominal receivers had missing, sole, and ambiguous
  outcomes; the duplicate test was also reversed. This backs up the
  distinction but does not cover C657's child visibility or row binder.
- [ROLE-MORE-008](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/y2-claims-role-boundaries-cycle-2.md#L12):
  a known record with the requested field kept field precedence.
  An absent field in the new literal receiver with an applicable role is
  different and is not certified by that archived run.
- [X7 and X11](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/x-oracle.md#L17-L21):
  the old runtime did not express these precise record heads. Syntax or
  unsupported type errors cannot stand in as successful K2 or visibility
  probes for the new examples.
- [C3-ROLE-01](https://github.com/momota1029/yulang/blob/55574b6052ef1534fd0fc36d6d3617ebede59a0e/notes/audit/y2-claims-record-role-cycle-3.md#L11):
  an archived producer with two children ran in both where-clause orders;
  it is not evidence for general nested alias scheduling or this exact
  authored earlier release.

C657 does not run Yulang2 or report an old/new byte-for-byte match.
The governing policy is the current spec §6.4, not the archived behavior.
