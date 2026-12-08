import Yulang.I144PolyValidationC692

/-! Three different cases remain distinct: empty at this valuation,
failed explicit argument, and unsupported check. The validator consumes
the exact plan it was given; it does not rerun a compiler or a solver. -/
namespace Yulang.I144.C692.Finite
open C691
open C690.Fragment (Program)
open C690.Interface (Typed)
open C690.FiniteApplication (valuation)
open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C689
open BaseUnionCode (Mask)
open Yulang.I143.C679.LetEta (pure)

structure Sample where
  computation : Computation
  immediate : Option (Decision (Pure computation.2))

def pureSample (m : Mask) : Sample :=
  ⟨pure (BaseUnionOrder.ty m.items),some pureEmpty⟩

def effectSample (m : Mask) (key : Nat) : Sample :=
  ⟨(BaseUnionOrder.ty m.items,Yulang.I143.C680.FreeAxisFamily.row key),some (pureHead key)⟩

def samplePurity (sample : Sample) : Purity (BoundLambda.env sample.computation) :=
  fun _ => sample.immediate

def lambdaHolds {table : List (Yulang.I143.C688.SymbolicCenter.Ref n)} {t : Yulang.I141.C675.Resolved 1}
    (p : Outer.Plan table t) (v : Fin n → Common.Ty) (arg : Computation) : Prop :=
  match p with
  | .root _ _ => False
  | .lambda _ code => code.code.Holds v (BoundLambda.env arg)

inductive Readback {s : Nat} (i : SymbolicEntry.Input n) (v : Fin n → Mask) where
  | inherited (old : BoundLambda.Stage (Program.family (s := s) i))
  | modelPending (plan : Outer.Plan i.table i.ast)
  | needsArgument (plan : Outer.Plan i.table i.ast)
  | confirmed (plan : Outer.Plan i.table i.ast) (ready : (plan.scheme (s := s) i).Params (valuation v))
  | emptyHere (proof : ∀ out, ¬ Typed (Program.family (s := s) i) (valuation v) out)
  | unsuitable (plan : Outer.Plan i.table i.ast) (arg : Computation)
      (no : ¬ lambdaHolds plan (valuation v) arg)

def Readback.label : Readback (s := s) i v → String
  | .inherited _ => "inherited"
  | .modelPending _ => "model pending"
  | .needsArgument _ => "argument needed"
  | .confirmed _ _ => "checked"
  | .emptyHere _ => "empty here"
  | .unsuitable _ _ _ => "argument unsuitable"

def Readback.value : Readback (s := s) i v → Option Computation
  | .confirmed p ready => some ((p.scheme (s := s) i).instantiate (valuation v) ready)
  | _ => none

def choosePlan (v : Fin n → Mask) (supplied : Option Sample) :
    (i : SymbolicEntry.Input n) → Outer.Plan i.table i.ast → Readback (s := s) i v
  | ⟨_table,t⟩,.root _ p =>
    let plan := Outer.Plan.root t p
    let observed := letCode v BoundLambda.emptyEnv (fun j => j.elim0) p.code p.formation
    match observed.holds with
    | none => .modelPending plan
    | some c =>
      if proven : c.answer = true then .confirmed plan ⟨(),c.exact.mp proven⟩
      else .emptyHere (fun out typed => proven (c.exact.mpr ((p.exact (valuation v) BoundLambda.emptyEnv out).mp typed).1))
  | ⟨_table,.lam e⟩,.lambda _ p =>
    let plan := Outer.Plan.lambda e p
    match supplied with
    | none => .needsArgument plan
    | some sample =>
      let observed := letCode v (BoundLambda.env sample.computation) (samplePurity sample) p.code p.formation
      match observed.holds with
      | none => .modelPending plan
      | some c =>
        if proven : c.answer = true then .confirmed plan ⟨sample.computation,c.exact.mp proven⟩
        else .unsuitable plan sample.computation (fun h => proven (c.exact.mpr h))

def validate (i : SymbolicEntry.Input n) (v : Fin n → Mask) (sample : Option Sample) :
    Outer.Outcome (Program.family (s := s) i) → Readback (s := s) i v
  | .inherited old => .inherited old
  | .symbolic _ plan => choosePlan v sample i plan

theorem confirmed_source (i : SymbolicEntry.Input n) (v : Fin n → Mask)
    (r : Readback (s := s) i v) (out : Computation) (present : r.value = some out) :
    Typed (Program.family (s := s) i) (valuation v) out := by
  cases r <;> try contradiction
  case confirmed plan arg =>
    have equal := Option.some.inj present
    subst out
    exact (plan.scheme (s := s) i).sound _ arg

end Yulang.I144.C692.Finite
