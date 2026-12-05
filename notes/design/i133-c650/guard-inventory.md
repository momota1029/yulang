# C650 I-133 / I-135: original loaded method declarations

Authoritative spec: integration `3eafe19bbbd50fc612215c9a15df8be02a679d47`,
§2.3 and §6.2. Only work/dots-main is a publication target. C648's goal
`2cf4216d67ec1390cdc06cd261fb48d4b47bfdd3` and C649's proof and controls
are preserved. I-134 is not effective before I-133's independent audit.

## Input, outputs, and guards

Input is a bundle of named original byte arrays and one written entry
occurrence (entry path plus canonical ordinal). Projection, declarations,
faults, answer and wire are quantified evidence; no computed candidate,
diagnostic, elected impl, K2 answer or equality is an input.

| Execution field or guard | Original-side judgment or conclusion |
|---|---|
| Unique entry path; ASCII path stem; UTF-8 round-trip; final LF; ordered nonempty blocks and actual block windows | C648 `EntryReadWritten` and `BlocksWritten`; original blocks must have exactly the same serialized spelling and byte extraction. |
| Direct `mod name;`/limited exact `use child::name` prefix; known `name.yu`; no duplicate/self/nested mod, no alternative layout | C648 `ChildWritten`, `ModWritten`, `UseWritten`, `Corresponds`, `ScopeConditions`. Unloaded file payloads are not consulted; an alternative *path* for a named load is a loader guard. |
| Child enum, collision, imported names and terminal ordinal guards; prefix bytes of top-level `my/our/pub` | C648 `ScopeRowsWritten`, `PackedWritten`, `IntroWritten`, `ScopedCall`. The all-loaded static blocks include private rows; the distinct visible blocks still exclude private child rows. |
| Role block framing, one signature, exact respelling, optional default with the signature's name | `LoadedMethodsWritten` / `roleMethods`; retain role name and signature name windows and arity. Unrelated defaults are not treated as implementations. |
| Impl header with actual role name and one/two heads, exact respelling, arity 1 or 2; ordered `where` then `type` prefix | `LoadedMethodsWritten` / `implMethods`. Lexical head/prefix parsing only. The role header is a token from the original block after accounting for a visibility prefix. |
| Scan all `our x.name u/y = body` lines before the legacy one-body decoder; narrowly spelled `my name = body` is helper only | `LoadedMethodsWritten` / `ownWindows`. Exact ordered membership; the literal or constructor body is lexically read but never used to choose a candidate. Full helper syntax or using a helper in the old accepted body is not modeled. |
| Every recorded name window has path uniqueness, nonempty bounds, and exact original byte extraction | `LoadedTokenWindowsWritten`. This is a lexical condition on all recorded role/impl/method tokens, whether they are diagnostic-free or not. `FaultWindowsWritten` is then derived for each diagnostic. |
| Role name matches exactly one loaded role; arity agrees | `DeclaredRole`, `RolesBound`; unknown/duplicate role and wrong arity outside this method-name slice, not silently diagnosed as missing methods. No check of head applicability or materializing any dictionary. |
| Absence of declared method and no default; any extra written `our` name | `MethodFaultWritten` has independent introduction conditions (positive extra/missing witness), `ImplSatisfies` is the clean criterion. The error contract covers every fault, even if that impl is never requested or visible. |
| Nonempty error packet before election; compare full packet using exact ordering, path, ordinal, and bytes of all names | `ResultWritten650.staticRejected` (memberwise complete, original windows), `checkPilot650` pins canonical order and multiplicity. Missing is anchored at impl-role use + expected signature; unexpected also identifies the offending name. No role or upper method output accompanies a diagnostic packet. |
| No fault: old static binary arity/name/head/where/output/body checks and original interpretation | `StaticScopeWritten`, `SourceWritten645`, `AnswerWritten646`, and `TracedAnswerWritten` from unchanged C649; the exact C649 answer and wire are returned with a new result tag. Old field/with precedence, K2, no-match/ambiguity, dictionary, original release/leaf, and retargeted real spans are unchanged. |

## Actual envelope

* Faults can now be reported on two correctly framed member lines in an
  otherwise read impl, even when the old one-body decoder cannot represent
  the row. This is a static diagnostic, not an increase in accepted
  resolver inputs. A bodyless unary impl with a correctly declared default
  is not missing; a same-spelling helper does not implement the method.
* The inherited clean path still requires exact unaliased `use child::name`
  for every recognized child `pub enum`, excludes `our enum` binding,
  and its child token scan can mistake a similarly spelled type variable
  for the imported nominal. The old `validMultiArities` requirement
  includes every loaded binary impl, including private or unrelated rows
  and upper dispatch; a well-formed unrelated binary method may still be
  outside. These are not new static missing/extra diagnostics.
* The original layout remains direct same-band, unique `name.yu`, canonical
  blocks with final LF, no loaded empty file, no extra leading/trailing LF
  or noncanonical repeated-LF layouts, initial directives, nonempty entry
  core. No general import, alias, re-export, inline/nested module loading,
  `name/mod.yu`, band boundary, or full helper/role grammar.
* The clean source proof still quantifies over the authored known receiver,
  two ordinary positions, one producer release and one projection, plus
  I-128's written head uniqueness for producer/leaf and nominal-name
  agreement. Missing required leaf and extended upper receiver without the
  requested member that would need role fallback are outside. No unknown
  receiver, general nested resolver, effect-row search, native/signed
  positions, multiple releases, preservation of all type diagnostics,
  saturation, whole-language or Rust claim.
* The old frozen proposition was about the old checker and its conditional
  authored relation. A loaded private legacy unary declaration with the
  wrong method did not violate the old `WrittenDecls635`; its semantic
  mismatch does not refute that precise proposition. It does refute the
  unqualified claim that accepted C649 bundles satisfy spec §6.2's static
  method completeness.
