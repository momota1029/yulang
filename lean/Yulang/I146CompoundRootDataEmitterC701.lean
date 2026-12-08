import Yulang.I146CompoundRootDataModelsC701

namespace Yulang.I146.C701.Covariant.Data

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Declarations Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Build Draft Call base)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize)
open Yulang.I146.C699.Local (localArrow)
open Yulang.I146.C699.Local.Higher (State Val ClosePolicy allocate)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.Walk (scan materialize walk)
open Yulang.I146.C701.Covariant
open Yulang.I146.C701.TreeModel (site callCode)
open Yulang.I144.C690.FamilySemantics (productComp)

def Shape.code : Shape → Code n
  | .root => .var binder
  | .literal b => .pure (.base b)
  | .pair l r => data .pair l.code r.code
  | .variant k a => ⟨.variant k a.code.ty,a.code.row⟩

def Shape.depth : Shape → Nat
  | .root | .literal _ => 1
  | .pair l r => 1+max l.depth r.depth
  | .variant _ a => 1+a.depth

theorem positive_argument_code (p : Shape) : covariantType (p.code (n := n)).ty = true := by
  induction p with
  | root | literal _ => rfl
  | pair l r il ir => exact Bool.and_eq_true_iff.mpr ⟨il,ir⟩
  | variant k a ih => exact ih

theorem model_matches_argument_code (p : Shape) (s : Nat) (ρ : Port n → Computation) (x : Computation) :
    valCode s (root ρ x) p.code = (model p).eval x := by
  induction p with
  | root | literal _ => rfl
  | pair l r il ir =>
    have product (a b : Code n) : valCode s (root ρ x) (data .pair a b) =
        productComp (valCode s (root ρ x) a) (valCode s (root ρ x) b) :=
      Prod.ext rfl (ground_row_join _ _ _ _)
    rw [Shape.code,product,il,ir]
    rfl
  | variant tag c ih =>
    exact congrArg (fun q : Computation => (Common.variant tag q.1,q.2)) ih

theorem argument_depth_positive (p : Shape) : 0 < p.depth := by
  cases p <;> simp [Shape.depth] <;> omega

theorem argument_depth_fits_term (p : Shape) :
    p.depth ≤ termSize (p.ast (s := s)) := by
  induction p <;> simp_all only [Shape.ast,Shape.depth,termSize] <;> omega

theorem reify_code_at_successor (ds : Declarations Empty) (p : ClosePolicy n) (k : Nat)
    (st : State n) (c : Code n) :
    materialize ds p (s := s) positiveCall (k+1) (.code c) st = some (c,st) := rfl

theorem recursive_argument_uses_no_new_site (ds : Declarations Empty) (p : ClosePolicy n)
    (a : Shape) (env : List (Val n s)) (st : State n) (budget : Nat) (room : a.depth ≤ budget) :
    scan ds p positiveCall budget (.code (.var binder)::env) a.ast st = some (.code a.code,st) := by
  induction a generalizing budget with
  | root =>
    cases budget with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ _ => rfl
  | literal b =>
    cases budget with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ _ => rfl
  | pair l r il ir =>
    cases budget with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ k =>
      have maxBound : max l.depth r.depth ≤ k := by simp only [Shape.depth] at room; omega
      have left := Nat.le_trans (Nat.le_max_left l.depth r.depth) maxBound
      have right := Nat.le_trans (Nat.le_max_right l.depth r.depth) maxBound
      have positive := argument_depth_positive l
      obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by omega⟩
      rw [Shape.ast,scan]
      simp only [bind,il _ left,ir _ right,Option.bind_some,
        reify_code_at_successor,Option.pure_def,Shape.code]
  | variant k a ih =>
    cases budget with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ j =>
      have child : a.depth ≤ j := by simp only [Shape.depth] at room; omega
      have positive := argument_depth_positive a
      obtain ⟨m,rfl⟩ : ∃ m, j = m+1 := ⟨j-1,by omega⟩
      rw [Shape.ast,scan]
      simp only [bind,ih _ child,Option.bind_some,reify_code_at_successor,Option.pure_def,Shape.code]

def pairResult (a : Shape) : Draft n :=
  ⟨[],sealedRoot [⟨a.code,0⟩] (callCode 0)⟩

theorem run_single_positive_application (ds : Declarations Empty) (p : ClosePolicy n)
    (a : Shape) (env : List (Val n s)) (st : State n) (fuel : Nat)
    (good : a.depth ≤ fuel) :
    scan ds p positiveCall (fuel+1) (.code (.var binder)::env) (.app (.var 0) a.ast) st =
      some (.code (callCode st.internal.next),{st with internal :=
        ⟨st.internal.next+1,st.internal.calls ++ [⟨a.code,st.internal.next⟩],st.internal.permits⟩}) := by
  have H := argument_depth_positive a
  obtain ⟨k,rfl⟩ : ∃ k, fuel = k+1 := ⟨fuel-1,by omega⟩
  rw [scan]
  rw [show scan ds p positiveCall (k+1) (.code (.var binder)::env) (.var 0) st =
    some (.code (.var binder),st) from rfl]
  simp only [bind,Option.bind_some,recursive_argument_uses_no_new_site _ _ _ _ _ _ good,
    reify_code_at_successor,Option.pure_def]
  change ((if covariantType (a.code (n := n)).ty then
    some (callCode st.internal.next,_) else none).bind _) = _
  rw [positive_argument_code]
  rfl

theorem actual_compound_call_draft (a : Shape) :
    positiveTrial (a.input (s := s)) = some (pairResult (n := n) a) := by
  let body : Resolved s := .app (.var 0) a.ast
  let fuel := termSize body * 4 + 3
  have depth : a.depth ≤ termSize (a.ast (s := s)) := argument_depth_fits_term a
  have fit : a.depth ≤ fuel := by unfold fuel body; simp only [termSize]; omega
  have step := run_single_positive_application (s := s) (n := n) [] localArrow a []
    (⟨base,0,[],[],[]⟩ : State n) fuel fit
  unfold positiveTrial walk
  change (do
    let (o,st) ← (do
      let (v,st) ← scan (s := s) (n := n) [] localArrow positiveCall (fuel+1) [.code (.var binder)] body ⟨base,0,[],[],[]⟩
      let (c,next) ← materialize [] localArrow positiveCall (fuel+1) v st
      if next.pending.isEmpty && next.localDemands.isEmpty && next.active.isEmpty then
        some (c,next.internal) else none)
    if !st.calls.isEmpty && st.calls.all (fun c => covariantType c.input.ty) then
      return (⟨[],sealedRoot st.calls o⟩ : Draft n)
    else none) = _
  rw [step]
  simp only [bind,Option.bind_some,reify_code_at_successor]
  change (if !([⟨a.code,0⟩] : List (Call n)).isEmpty &&
    ([⟨a.code,0⟩] : List (Call n)).all (fun c => covariantType c.input.ty) then
      some (pairResult a) else none) = _
  simp only [List.isEmpty_cons,List.all_cons,positive_argument_code,List.all_nil, Bool.not_false, Bool.and_self, ite_true]

end Yulang.I146.C701.Covariant.Data
