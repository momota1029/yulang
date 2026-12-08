# C702: next seams, not final F′

Source of instruction: pinned I-146. Keep the annotated callback
inside the target. No exterior or (a)–(c) has been fixed yet.

## What is now reusable

- A generated value at an owned call-result slot can be restricted to
  Bool without changing its row. A generated union contributes both
  operands' obligations, and the simultaneous substitution eliminates
  precisely the Boolean model restriction for any printable code.
  Atomic and compound policies share the joint traverser's transition
  interface; their real scope/ownership contracts are checked.
- A record spine's width goals can be eliminated before feeding the
  actual lexical closer. This neither changes models nor changes any
  existing successful closure's code or frame. It commutes with
  freshening old saved steps. Keep the former failing two-field test.
- The old symbolic visitor is a specialization of a single selectable
  close policy. An arbitrary finite pair tree of calls at literal
  arguments and escapes of a single let-bound record-producing lambda
  now has one actual checked readback. The arbitrary closed symbolic
  field keeps its original center/operation identities; the other
  field is the lambda's formal. Arbitrarily many escapes retain their
  independent actual allocated formals. The proof does not cover
  arbitrary nested saved lexical bodies or multiple mutually capturing
  record lambdas.

## Next

1. Extend the independent lexical context relation (`EnvExact` /
   `FrameAt`) to stored lambdas whose body calls a previously saved
   polymorphic identity. Establish the source equivalence for the
   aliased formal and verify actual code semantics, not only
   readback existence. This should connect the I-145 C693 captured
   record program to the same hook without selecting a named test.
2. Close the real deferred outcomes in the same passage as the common
   public checker, including the existing `both`, `echo`, `strip` /
   `strip2`, and the annotated callback. Preserve the declared key and
   whole-zero-weight mask. The old same-mask proof is not a proof for
   differently captured operations.
3. Do not freeze the single outer entry until the source-only
   membership rules, available returned schemes, and untouched
   genuinely unsupported cases can be compared. Keep new obligations
   explicit under the existing language. No new design decision was
   made by this cycle.

Use the latest verified report and do not duplicate published stages.
The whole project build still belongs to the supervisor.
