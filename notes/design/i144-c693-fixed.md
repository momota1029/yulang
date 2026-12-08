# I-144 C693: fixed structural entry with heterogeneous saved closures

Keep F, independent Typing, all old entries and counterexamples unchanged.
A named C693 entry resumes only an actual residual from the prior C692
SavedPreview pipeline. Each closure descriptor retains its captured environment
and elaborated lexical slot, and the types chosen for uses remain local.
Composition admits open variant, ordinary branch, and computed let as structural
constructors over arbitrary input packets. The body of a computed let sees
a pure binding; its evaluation row remains joined to the whole result.
No public type or scheme syntax changes. A failed compiler guard leaves
the same actual prior residual, rather than replacing it with rejection.

Freeze (a) `FixedExact`, (b) `FixedPrincipal` and (c) `FixedRejection`
under their own names. (a) quantifies every scope s, count n, admissible
i in unchanged F and every valuation v/out. Its result is a biconditional
between independent Typing and some actually returned answer instantiated at v
and widened by signed-computation subsumption. (b) uses the same s/n/i
premises, and inhabitation at some v/out, but asks for one actual answer
covering all v/out. (c) quantifies s/n/i and admissibility with no F premise:
if the actual output rejects, no valuation/out is typable.

Controls: the open variant from the previous residual is the positive witness;
an open record/field from the same kind of generalized body is a candidate gap.
Use an AST mutation at an application to a non-function literal for a negative
old rejected control where available. Show an actual independently typable
out-of-F residual using semantic/AST facts rather than a generated answer.
A followup (not the frozen entry) may cover further open constructors via
their independent introduction/elimination rules. Keep default fields and
concrete syntax as-is. No per-example inference rule.
