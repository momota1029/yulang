# I-144 C693: checked shortcut, with the old view preserved

The full View-length interpreter check of the width-relay control hit deep recursion in the **prior** preparation path (`CommonEffectClauseSplit.prepare`). In contrast, the direct generating path passes four small guards. This is a runtime cost problem, not a counterexample to the checked type or to the mathematical View equality.

The experimental wrapper below tries a checked **positive** witness only on the newly supported branch. For arbitrary scope, input and witness producer, `preserve` equates the resulting **entire** View to the existing Plus entry: a returned witness makes prior rejection impossible by the prior rejection theorem; otherwise the original entry runs unchanged. The wrapper is not installed. There is no executable general witness producer here and no guarantee on its cost. A future bounded producer must be internal; neither a solver answer nor a witness may become part of the source input. Its failure must not classify a program as ill typed.

`generation_does_not_certify_inhabitation` shows why returning a syntactically generated packet alone is not sufficient as a general shortcut: the existing AST mutation applying an Int literal generates a packet but the current front rejects and the packet has no valid witness. This particular mutation has no private handler; it does not by itself prove what happens throughout the newly supported private branch.

Focused reproduction, outside the aggregate: extract the following source as `LazyC693Probe.lean` (git blob `a4141c7fcc874c2714358f1e5a890b76697a0c74`) and run Lean 4.35.0 with `-j 1 --trust=0 -DwarningAsError=true` against the C693 dependencies at `8df63ed03210dbe4c430a0946445bab9c02f5e2c`. Exit 0 in both the working and published replay trees; both axiom queries list only `propext`, `Classical.choice`, `Quot.sound`. This is a design probe, not a change to an entry or the three aggregates.

```lean
import Yulang.I144GroundHandlerDiagnosticsC693

namespace Yulang.I144.C693.GroundSchema.Plus.LazyProbe
open C690.Fragment (Program F test)
open C690.Interface (Typed Valuation)
open Yulang.I142.C677 (Input)
open Yulang.I143.C679.LetEta (comp_refl)

/-- A positive certificate is only a fast route: declining to supply it
does not change how the previous entry handles an input. -/
def Witness (i : Input s) (p : Root i) :=
  {w : p.Param // p.check Fin.elim0 () w}

def runAt (i : Input s)
    (probe : (p : Root i) → Option (Witness i p)) : View (Program.ground (n := n) i) :=
  if !safeHandlers i && test (Program.ground (n := n) i) && supported i then
    match generate i with
    | some p => if (probe p).isSome then .guarded i p else Plus.run (.ground i)
    | none => Plus.run (.ground i)
  else Plus.run (.ground i)

/-- A successful certified shortcut and each fallback preserve the entire old
view, not just its denotation. No certificate may be supplied as AST input:
a future finite search may produce it internally. -/
theorem preserve (i : Input s) (probe : (p : Root i) → Option (Witness i p)) :
    runAt (n := n) i probe = Plus.run (.ground i) := by
  unfold runAt
  split
  · next h =>
    have no : safeHandlers i = false := by simpa using (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
    have inside : F (Program.ground (n := n) i) := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
    have support : supported i = true := (Bool.and_eq_true_iff.mp h).2
    split
    · next p hp =>
      split
      · next found =>
        cases hw : probe p with
        | none => simp [hw] at found
        | some w =>
          have typed : Typed (Program.ground (n := n) i) () (p.read Fin.elim0 () w.val) :=
            (semantic_projection i p _).mpr ⟨w.val,w.property,comp_refl _⟩
          have good : (GroundSchema.run (Program.ground (n := n) i)).rejects = false := by
            apply Bool.eq_false_iff.mpr
            intro bad
            exact GroundSchema.rejects_safe _ _ bad () _ typed
          change test (Program.ground (n := n) i) = true at inside
          simp [Plus.run,atGround,no,good,inside,support,hp]
      · rfl
    · rfl
  · rfl

#print axioms preserve
end Yulang.I144.C693.GroundSchema.Plus.LazyProbe

namespace Yulang.I144.C693.GroundSchema.Plus.LazyProbe
open C690.Fragment (Program F)
open Yulang.I142.C677 (Input)

def bad : Input 1 := ⟨[],[],.app (.lit .int) (.lit .unit)⟩

theorem generation_does_not_certify_inhabitation :
    ∃ p : Root bad, Plus.generate bad = some p ∧
      (Plus.run (Program.ground (n := 1) bad)).rejects = true ∧
      (Witness bad p → False) := by
  have built : (Plus.generate bad).isSome := by decide
  cases h : Plus.generate bad with
  | none => simp [h] at built
  | some p =>
    have rejected : (Plus.run (Program.ground (n := 1) bad)).rejects = true := rfl
    refine ⟨p,rfl,rejected,?_⟩
    intro w
    have typed : C690.Interface.Typed (Program.ground (n := 1) bad) () (p.read Fin.elim0 () w.val) :=
      (semantic_projection bad p _).mpr
        ⟨w.val,w.property,Yulang.I143.C679.LetEta.comp_refl _⟩
    exact Structural.Controls.bad_never_typed () _ typed

#print axioms generation_does_not_certify_inhabitation
end Yulang.I144.C693.GroundSchema.Plus.LazyProbe
```
