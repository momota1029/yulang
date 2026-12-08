import Yulang.I145BatchSitesC697

/-! A scheme with one capture row and the conjunction of that same
capture's value requirements at all uses. No parametric instantiation of
one lexical site becomes a dependency at a different lexical site. -/
namespace Yulang.I145.C697.Batch

open Yulang.I144.C690
open Yulang.I143.C689.CapturedBatch (author input)
open Yulang.I142.C677 (Declarative)
open CommonEffectRecursiveSource (Typing Binding Expr)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I145.C696.Readback.RecordGap (lambda_pure)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)
open Common (Row rowEmpty rowEmpty_le)
open Yulang.I143.C687.CapturedBoth (signatures)

def requiresType : {uses : List Bool} → Sites uses → Common.Ty
  | _,.nil => .top
  | _,.cons _ r tail => .inter (Comp.arrow Common.model unit r) (requiresType tail)

theorem ready_iff (f : Computation) (d : Sites uses) :
    Ready f d ↔ Common.Subtype f.1 (requiresType d) := by
  induction d with
  | nil => exact ⟨fun _ => subtype_top _,fun _ => trivial⟩
  | cons a r tail ih =>
    exact (and_congr Iff.rfl ih).trans (inter_upper_iff _ _ _).symm

theorem result_only_capture_row (f g : Computation) (rows : f.2 = g.2) (d : Sites uses) :
    result f d = result g d := by
  have constrain : resultTy f d = resultTy g d := by
    induction d with
    | nil => rfl
    | cons av rv t ih =>
      change Common.pair (closure f rv av _).1 (resultTy f t) =
        Common.pair (closure g rv av _).1 (resultTy g t)
      rw [ih]
      congr 1
      unfold closure useRow call
      change (fnValue av (Common.pair rv.1 (.base .unit),
        Common.rowJoin (Common.rowJoin f.2 rv.2) _) rowEmpty).1 =
        (fnValue av (Common.pair rv.1 (.base .unit),
        Common.rowJoin (Common.rowJoin g.2 rv.2) _) rowEmpty).1
      rw [rows]
  exact congrArg pure constrain

def envCapt (f : Computation) := [Binding.mono (scopes := 1) f]

theorem body_lower (f : Computation) (uses : List Bool) (out : Computation)
    (body : TS signatures (envCapt f) (.letE saved (Yulang.I143.C689.CapturedBatch.tuple uses).embed) out) :
    ∃ d : Sites uses, Ready f d ∧ Comp.le Common.model (result f d) out := by
  cases body with
  | letValue _ _ typed => exact tuple_typed_lower f _ (saved_poly f) uses out typed
  | letComputed before turn wider =>
    rename_i computed late
    have pur := lambda_pure before
    obtain ⟨d,ready,below⟩ := tuple_typed_lower f _ (saved_mono f computed pur) uses late turn
    exact ⟨d,ready,⟨Common.subtype_trans below.1 wider.1,rowEmpty_le _⟩⟩

def closureResult (r : Row) (d : Sites uses) : Computation :=
  let f : Computation := (requiresType d,r)
  fnValue f (result f d) rowEmpty

theorem model_closed (b : Bool) (bs : List Bool) (r : Row) (d : Sites (b :: bs)) :
    Declarative (input (b :: bs)) (closureResult r d) := by
  let f : Computation := (requiresType d,r)
  have okay : Ready f d := (ready_iff f d).mpr (Common.subtype_refl _)
  cases d with
  | cons domain x tail =>
    let g := thunkVal b
    have rhs := can_run_at f g x (requestVal b) okay.1 (Common.subtype_refl _)
    have inner := tuple_can_type f (.cons domain x tail) okay
    change TS signatures [] (.lam (.letE saved (Yulang.I143.C689.CapturedBatch.tuple (b::bs)).embed)) _
    exact .lam (.letValue rfl rhs inner) (comp_refl _)

theorem batch_models (b : Bool) (bs : List Bool) (out : Computation) :
    Declarative (input (b :: bs)) out ↔
      ∃ r : Row, ∃ d : Sites (b::bs), Comp.le Common.model (closureResult r d) out := by
  constructor
  · intro h
    change TS signatures []
      (.lam (.letE saved (Yulang.I143.C689.CapturedBatch.tuple (b :: bs)).embed)) out at h
    obtain ⟨f,v,body,top⟩ := (Typing.lam_iff _ _ _ _).mp h
    obtain ⟨d,ready,below⟩ := body_lower f (b::bs) v body
    let smallerBody : Computation := result ((requiresType d,f.2) : Computation) d
    have eq : smallerBody = result f d := result_only_capture_row (requiresType d,f.2) f rfl d
    have endProof : Comp.le Common.model smallerBody v := eq.symm ▸ below
    have arg : Comp.le Common.model f (requiresType d,f.2) :=
      ⟨(ready_iff f d).mp ready,Common.rowLe_refl _⟩
    exact ⟨f.2,d,FamilySemantics.le_trans _ _ _ ((arrow_le _ _ _ _ _ _).mpr
      ⟨arg,endProof,Common.rowLe_refl _⟩) top⟩
  · rintro ⟨r,d,h⟩
    exact Yulang.I143.C687.Subsumption.declarative _ _ _ (model_closed b bs r d) h

end Yulang.I145.C697.Batch
