# Supervisor audit of the surface NoFalseRejection A (2026-12-03)

Independent read-only audit of `SurfaceNoFalseRejectionA570` and its proof `unchanged_surface_no_false_rejection_A_holds` (cycle 588), at `work/dots-main` 4a688c404. Probe files in this directory are scratch Lean checked against that revision with Lean 4.35.0 `--trust=0`; they are references, not part of the build.

**Verdict: SUBSTANTIVE for the frozen C570 fragment.** `#print axioms` of the final theorem: `[propext, Classical.choice, Quot.sound]`; no `sorryAx`, project axiom, or `native_decide`.

- Independence: `SelectsDictionary` / `Selects` / `Ids` compute from the authored file's statements and do not reach the lowerer, makers, routers, or checkers; the makers do not reach `Selects`, `rootOffers`, or `sourceOffer`. Agreement is proved, not definitional.
- Nonvacuity: `[seed::one].show_pack ()` and `[loop 0].keep ()` satisfy `SyntaxScope`, `CallAt`, `SelectsDictionary` together; the final theorem applied directly and the file gate returns `true` (FinalApplications). K2 (`[loop 0].show_pack ()`) and a duplicate `ShowAtom seed` ambiguity reject every positive report/wire (ControlsAndPrincipal).
- Field coverage: 22 one-field report/wire mutations all return `false` (FieldMutations).
- I-114: slots (36,37,43), edges [(37,36),(36,43),(43,36)]; least solution mutually subtype-equivalent to `T = {next: T}`; adding the reverse edge 36→37 changes the model set (ControlsAndPrincipal).

## Issues
1. **Source rule stricter than spec §6.4 (`Spare`).** If a second role declares the same method name but has no impl, method-role lookup requires a singleton and the call is not selected, although §6.4 resolves `x.method` only among methods the receiver's type actually has. Decision (owner, I-116): the option-2 final theorem uses the §6.4 rule.
2. The bare source checker ignores `Packet.problem` (changing the physical root occurrence `[10]`→`[]` still returns `true`); provenance comes from the file gate (`checkOriginalFile588`), which re-lowers. Use the file gate as the API.
3. Shared enumerators (`methodRoles`, `registryOrigins`, `sourceItems`, the raw equation generator length in C589) are used on both sides; a defect there could escape the comparison.
4. Exact wire validation (full ordered raw addresses, empty steps) is stated by the C589 iff `original_file_gate_iff_written_file_reference`, not by C570's `ReadsProblem`/`ReadsMarks`.
