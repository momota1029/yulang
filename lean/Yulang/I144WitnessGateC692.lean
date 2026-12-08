import Yulang.I144FamilyReplayC692

/-! An explicit witness can confirm an instance of a first-class plan.
Failure of that witness says nothing about a different local parameter
choice. An arbitrary arrow comparison remains pending here. -/
namespace Yulang.I144.C692.Finite.WitnessGate
open C691
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open BaseUnionCode (Mask)
open Yulang.I143.C679.LetEta (pure)

abbrev Hint (c : Computation) := Option (Decision (Pure c.2))

def Clue : (z : PolyWitness.Code n k) → z.Params → Type
  | .minimum _, _ => Unit
  | .generalizedValue _, arg => Hint arg
  | .generalizedCall _ arg, localArg => Clue arg localArg
  | .app fn arg, w => Clue fn w.function × Clue arg w.argument ×
      Option (Decision (Pure w.immediate)) × Hint w.result
  | .lam a, w => Hint w.1 × Clue a w.2
  | .computedLet a b, w | .pair a b, w | .record _ a b, w => Clue a w.1 × Clue b w.2
  | .variant _ a, w | .field _ a, w => Clue a w
  | .branch g a b, w => Clue g w.1 × Clue a w.2.1 × Clue b w.2.2

def observe (v : Fin n → Mask) (rhs : OpenBody.Code n (m+1))
    (captured : Fin m → Computation) (capFlag : Purity captured) :
    (z : PolyWitness.Code n k) → (env : Fin k → Computation) → Purity env → (w : z.Params) → Clue z w →
      Check (z.Holds rhs (valuation v) captured env w) (z.read rhs (valuation v) captured env w)
  | .minimum z, env, flags, _, _ => polyCode v rhs captured capFlag z env flags
  | .generalizedValue _, _, _, arg, clue =>
    let body := openCode v rhs (argumentEnv arg captured) (pushPurity arg captured clue capFlag)
    ⟨body.holds,some pureEmpty⟩
  | .generalizedCall _ a, env, flags, w, clue =>
    let arg := observe v rhs captured capFlag a env flags w clue
    let chosen := a.read rhs (valuation v) captured env w
    let body := openCode v rhs (argumentEnv chosen captured) (pushPurity chosen captured arg.immediate capFlag)
    ⟨both? arg.holds body.holds,body.immediate⟩
  | .app _ _, _, _, w, clue =>
    ⟨none,pureTestJoin w.immediate w.result.2 clue.2.2.1 clue.2.2.2⟩
  | .lam a, env, flags, w, clue =>
    let body := observe v rhs captured capFlag a (argumentEnv w.1 env) (pushPurity w.1 env clue.1 flags) w.2 clue.2
    ⟨body.holds,some pureEmpty⟩
  | .computedLet a b, env, flags, w, clue =>
    let x := observe v rhs captured capFlag a env flags w.1 clue.1
    let bound := pure (a.read rhs (valuation v) captured env w.1).1
    let y := observe v rhs captured capFlag b (argumentEnv bound env) (pushPurity bound env (some pureEmpty) flags) w.2 clue.2
    ⟨both? x.holds y.holds,pureTestJoin _ _ x.immediate y.immediate⟩
  | .pair a b, env, flags, w, clue =>
    let l := observe v rhs captured capFlag a env flags w.1 clue.1
    let r := observe v rhs captured capFlag b env flags w.2 clue.2
    ⟨both? l.holds r.holds,pureTestJoin _ _ l.immediate r.immediate⟩
  | .variant _ a, env, flags, w, clue =>
    let p := observe v rhs captured capFlag a env flags w clue
    ⟨p.holds,p.immediate⟩
  | .branch g a b, env, flags, w, clue =>
    let probe := observe v rhs captured capFlag g env flags w.1 clue.1
    let l := observe v rhs captured capFlag a env flags w.2.1 clue.2.1
    let r := observe v rhs captured capFlag b env flags w.2.2 clue.2.2
    let isBool := checkType (g.read rhs (valuation v) captured env w.1).1 (.base .bool)
    ⟨both? (both? probe.holds isBool) (both? l.holds r.holds),
      pureTestJoin _ _ probe.immediate (pureTestJoin _ _ l.immediate r.immediate)⟩
  | .record _ a b, env, flags, w, clue =>
    let l := observe v rhs captured capFlag a env flags w.1 clue.1
    let r := observe v rhs captured capFlag b env flags w.2 clue.2
    ⟨both? l.holds (both? r.holds (some (width (b.read rhs (valuation v) captured env w.2).1))),
      pureTestJoin _ _ l.immediate r.immediate⟩
  | .field tag a, env, flags, w, clue =>
    let p := observe v rhs captured capFlag a env flags w clue
    ⟨both? p.holds (some (available tag (a.read rhs (valuation v) captured env w).1)),p.immediate⟩

def LetClue : (z : PolyReturn.Code n k) → z.Params → Type
  | .minimum _, _ => Unit
  | .generalized _ body, w => Clue body w

def observeLet (v : Fin n → Mask) (env : Fin k → Computation) (flags : Purity env) :
    (z : PolyReturn.Code n k) → (w : z.Params) → LetClue z w →
      Check (z.Holds (valuation v) env w) (z.read (valuation v) env w)
  | .minimum _, _, _ => ⟨none,none⟩
  | .generalized rhs body, w, clue =>
    let formation := openCode v rhs (argumentEnv leastComputation env)
      (pushPurity leastComputation env (some pureEmpty) flags)
    let evaluated := observe v rhs env flags body (PolyLet.useEnvironment env)
      (pushPurity _ env (some pureEmpty) flags) w clue
    ⟨both? formation.holds evaluated.holds,evaluated.immediate⟩

inductive Selection (P : Prop) where
  | pending
  | unsuitable (no : ¬ P)
  | checked (ready : P)

def Selection.label : Selection P → String
  | .pending => "model pending"
  | .unsuitable _ => "witness unsuitable"
  | .checked _ => "witness checked"

def select (p : Option (Decision P)) : Selection P :=
  match p with
  | none => .pending
  | some tested =>
    if pass : tested.answer = true then .checked (tested.exact.mp pass)
    else .unsuitable (fun h => pass (tested.exact.mpr h))

end Yulang.I144.C692.Finite.WitnessGate
