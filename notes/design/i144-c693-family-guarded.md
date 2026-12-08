# C693 followup: guarded symbolic plans on the existing family carrier

Separate direct dispatch after the C693 freeze. Neither F nor the older
record-gap refutation changes. The name-resolved family AST is Resolved 1,
with unit operation inputs and one named semantic centre per result.
The execution model uses the same generic kernel as ground syntax.
A lexical slot may save any value, not just a lambda. A use gets a fresh
local witness with a proof obligation for a pure typing; the captured
environment is not copied or freshened. Value let handles both source
derivations; in a computed let the bound value is pure and the RHS effects
stay outside that value. Constructor packets also cover records, field and
pair projections, variants, requests, and handlers with zero private locals.

C693 GenericFamily.covers only needs the structural Fragment.expr Boolean,
the equal symbolic and lexical context lengths, and the syntax-driven
zero-handler condition. In a family table that condition holds for every AST.
The real front produces one guarded plan for every family input in unchanged F;
its valid instances and signed-computation weakening are exactly independent
Typing at every semantic valuation and result. The guarded plan is not an
already checked concrete alternative, nor a decision procedure for arbitrary
Common subtyping.

The ground adapter preserves any number of scopes, authored argument/result
type syntax, key, effect heads, and monomorphic external context. It allows
private operation locals in requests with a fresh valuation per use
(the Int/Bool echo request control). Its complete/principal result is for F
ground inputs satisfying the additional syntax guard: no handler in the AST
targets a signature with private type locals. On a genuine polymorphic handler
it preserves the actual previous result, whatever that prior result is.
A zero-local ground table satisfies the guard automatically. Certified
previous rejections remain rejections. The independent logic of F, output
syntax, fixed C693 predicates and ground/Rust paths are untouched.
