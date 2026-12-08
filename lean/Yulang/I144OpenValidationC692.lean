import Yulang.I144FiniteDecisionsC692

/-! Proof-carrying finite checks for a chosen semantic valuation and
lexical environment. An unknown subtype comes back pending, not false. -/
namespace Yulang.I144.C692.Finite
open C691
open Yulang.I143.C689
open BaseUnionCode (Mask)
open C690.FiniteApplication (valuation)
open Common (rowLe rowEmpty rowJoin Ty Row)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C679.LetEta (pure)
open Core.PresenceGeneration (Comp)

def both? (p : Option (Decision P)) (q : Option (Decision Q)) : Option (Decision (P ∧ Q)) := do
  return (← p).both (← q)

def move? (p : Option (Decision P)) (transport : P ↔ Q) : Option (Decision Q) :=
  p.map (fun decision => decision.move transport)

structure Check (h : Prop) (c : Computation) where
  holds : Option (Decision h)
  immediate : Option (Decision (Pure c.2))

abbrev Purity (environment : Fin k → Computation) :=
  (j : Fin k) → Option (Decision (Pure (environment j).2))

def pushPurity (a : Computation) (environment : Fin k → Computation)
    (d : Option (Decision (Pure a.2))) (parent : Purity environment) :
    Purity (argumentEnv a environment) :=
  fun j => Fin.cases (motive := fun i => Option (Decision (Pure ((argumentEnv a environment) i).2)))
    d parent j

def pureArgument (c : Computation) (d : Option (Decision (Pure c.2))) (target : Ty) :
    Option (Decision (Comp.le Common.model c (pure target))) :=
  both? (checkType c.1 target) d

def composedPurity (v : Fin n → Mask) : (z : Composed.Code n) →
    Option (Decision (Pure (z.read (valuation v)).2))
  | .existing z => some ⟨C690.ResidualGate.immediatePure z,(C690.ResidualGate.immediate_exact (valuation v) z).symm⟩
  | .pair a b | .record _ a b =>
    pureTestJoin _ _ (composedPurity v a) (composedPurity v b)
  | .branch g a b =>
    pureTestJoin _ _ (composedPurity v g) (pureTestJoin _ _ (composedPurity v a) (composedPurity v b))
  | .variant _ a | .field _ a => composedPurity v a

def composed (v : Fin n → Mask) (z : Composed.Code n) :
    Check (z.Holds (valuation v)) (z.read (valuation v)) :=
  ⟨(ComposedGate.test v z).map (fun p => ⟨p.answer,p.exact⟩),composedPurity v z⟩

def importedPurity (root : OuterSymbolic.Signature n) (v : Fin n → Common.Ty) :
    Decision (Pure (C690.ApplicationComposition.result (OpenBody.ret root v) rowEmpty).2) :=
  pureJoin rowEmpty _ pureEmpty (pureHead (root.interpret v).effect.declaration)

def openCode (v : Fin n → Mask) : (z : OpenBody.Code n k) → (e : Fin k → Computation) → Purity e →
    Check (z.Holds (valuation v) e) (z.read (valuation v) e)
  | .closed z, _, _ => composed v z
  | .variable j, _, flags => ⟨some (truth _ trivial),flags j⟩
  | .pair a b, env, flags =>
    let l := openCode v a env flags
    let r := openCode v b env flags
    ⟨both? l.holds r.holds,pureTestJoin _ _ l.immediate r.immediate⟩
  | .call callee arg, env, flags =>
    let a := openCode v arg env flags
    let check := pureArgument (arg.read (valuation v) env) a.immediate (callee.interpret (valuation v)).accepts
    ⟨both? a.holds check,some (importedPurity callee (valuation v))⟩
  | .letMinimum a b, env, flags =>
    let x := openCode v a env flags
    let bound := pure (a.read (valuation v) env).1
    let y := openCode v b (argumentEnv bound env) (pushPurity bound env (some pureEmpty) flags)
    ⟨both? x.holds y.holds,pureTestJoin _ _ x.immediate y.immediate⟩
  | .variant _ a, env, flags =>
    let p := openCode v a env flags
    ⟨p.holds,p.immediate⟩
  | .branch g a b, env, flags =>
    let probe := openCode v g env flags
    let l := openCode v a env flags
    let r := openCode v b env flags
    let isBool := checkType (g.read (valuation v) env).1 (.base .bool)
    ⟨both? (both? probe.holds isBool) (both? l.holds r.holds),
      pureTestJoin _ _ probe.immediate (pureTestJoin _ _ l.immediate r.immediate)⟩
  | .record _ a b, env, flags =>
    let l := openCode v a env flags
    let r := openCode v b env flags
    ⟨both? l.holds (both? r.holds (some (width (b.read (valuation v) env).1))),
      pureTestJoin _ _ l.immediate r.immediate⟩
  | .field tag a, env, flags =>
    let p := openCode v a env flags
    ⟨both? p.holds (some (available tag (a.read (valuation v) env).1)),p.immediate⟩

end Yulang.I144.C692.Finite
