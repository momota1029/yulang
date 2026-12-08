import Yulang.I144WitnessGateC692

namespace Yulang.I144.C692.Finite.WitnessGate
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open BaseUnionCode (Mask)
open Yulang.I143.C688
open Yulang.I141.C675 (Resolved)

def Choice : Escape.Plan table t → Type
  | .root _ body => Σ w : body.code.Params, LetClue body.code w
  | .lambda _ body => Sample × (Σ w : body.code.Params, LetClue body.code w)

inductive Actual {s : Nat} (i : SymbolicEntry.Input n) (mask : Fin n → Mask) where
  | inherited (out : Outer.Outcome (Program.family (s := s) i))
  | pending (plan : Escape.Plan i.table i.ast)
  | unsuitable (plan : Escape.Plan i.table i.ast) (attempt : Choice plan)
  | checked (plan : Escape.Plan i.table i.ast) (instanceWitness : (plan.scheme (s := s) i).Params (valuation mask))

def Actual.label : Actual (s := s) i mask → String
  | .inherited _ => "inherited"
  | .pending _ => "model pending"
  | .unsuitable _ _ => "witness unsuitable"
  | .checked _ _ => "witness checked"

def Actual.value : Actual (s := s) i mask → Option Computation
  | .checked p w => some ((p.scheme (s := s) i).instantiate (valuation mask) w)
  | _ => none

def chosen (mask : Fin n → Mask) :
    (i : SymbolicEntry.Input n) → (p : Escape.Plan i.table i.ast) → Choice p → Actual (s := s) i mask
  | ⟨_table,e⟩,.root _ body,(⟨w,clue⟩ : Choice (.root e body)) =>
    let plan := Escape.Plan.root e body
    let obs := observeLet mask BoundLambda.emptyEnv (fun j => j.elim0) body.code w clue
    match select obs.holds with
    | .pending => .pending plan
    | .unsuitable _ => .unsuitable plan ⟨w,clue⟩
    | .checked valid => .checked plan ⟨w,valid⟩
  | ⟨_table,.lam e⟩,.lambda _ body, (sample,⟨w,clue⟩) =>
    let plan := Escape.Plan.lambda e body
    let obs := observeLet mask (BoundLambda.env sample.computation) (samplePurity sample) body.code w clue
    match select obs.holds with
    | .pending => .pending plan
    | .unsuitable _ => .unsuitable plan (sample,⟨w,clue⟩)
    | .checked valid => .checked plan ⟨(sample.computation,w),valid⟩

theorem checked_source (i : SymbolicEntry.Input n) (mask : Fin n → Mask)
    (checked : Actual (s := s) i mask) (out : Computation) (available : checked.value = some out) :
    Typed (Program.family (s := s) i) (valuation mask) out := by
  cases checked <;> try contradiction
  case checked plan w =>
    have same := Option.some.inj available
    subst out
    exact (plan.scheme (s := s) i).sound _ w

def evaluate (i : SymbolicEntry.Input n) (mask : Fin n → Mask)
    (choose : (p : Escape.Plan i.table i.ast) → Option (Choice p)) :
    Escape.Outcome (Program.family (s := s) i) → Actual (s := s) i mask
  | .inherited pres => .inherited pres
  | .symbolic _ plan =>
    match choose plan with
    | some w => chosen mask i plan w
    | none => .pending plan

theorem actual_selection (i : SymbolicEntry.Input n) (mask : Fin n → Mask)
    (p : Escape.Plan i.table i.ast) (w : Choice p)
    (actual : Escape.candidate (Program.family (s := s) i) = .symbolic i p)
    (policy : (p : Escape.Plan i.table i.ast) → Option (Choice p))
    (supplied : policy p = some w) :
    evaluate i mask policy (Escape.candidate (Program.family (s := s) i)) = chosen mask i p w := by
  rw [actual]
  simp only [evaluate,supplied]

end Yulang.I144.C692.Finite.WitnessGate
