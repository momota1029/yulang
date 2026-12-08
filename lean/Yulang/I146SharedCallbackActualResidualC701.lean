import Yulang.I146CertifiedFamilyAdapterC701

/-! Feed the original resumed packet, not a re-created model witness,
into the uniform callback comparison. Different mask identities remain
outside this source certificate even when their ground centres match. -/
namespace Yulang.I146.C701.Callback

open CommonEffectRequestGeneration (Computation)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I144
open C690.Fragment (Program F expr variables)
open C690.Interface (Scheme Typed Outcome)
open C695 (Receipt)
open C695.FamilyHandoff (run start authentic_models fixed_family)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Centers)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.Profile (dataFirst)
open Yulang.I146.C701.FamilyData (acceptsInput expandedSlices callbackCertificate toLayer)

variable {n key : Nat} {table : List (SymbolicCenter.Ref n)}

theorem trace_binders_all_in_scope (p : Trace table key) :
    expr table.length [.ordinary] false p.ast = true := by
  induction p with
  | leaf op ref hit id perm allowed b =>
    obtain ⟨atOp,_⟩ := List.getElem?_eq_some_iff.mp hit
    simp [Trace.ast,expr,variables,atOp]
  | pair l r il ir => simp [Trace.ast,expr,il,ir]

theorem old_guard_accepts_trace (p : Trace table key)
    (consistent : table.all (fun d => table.all (fun e =>
      decide (d.declaration = e.declaration → d.center = e.center))) = true) :
    F (Program.family (s := 1) p.input) := by
  change (expr table.length [.ordinary] false p.ast && _) = true
  exact Bool.and_eq_true_iff.mpr ⟨trace_binders_all_in_scope p,consistent⟩

theorem original_resume_matches_same_mask_readback (p : Trace table key)
    (consistent : F (Program.family (s := 1) p.input)) :
    let i : Program 1 n := .family p.input
    ∃ (receipt : Receipt i) (r : Readback (Port n)),
      run p.input = .resumed receipt ∧ start p.input = .deferred receipt.before ∧ dataFirst i = some r ∧
      ∀ v out,
        (receipt.before.Holds v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) ∧
        (receipt.plan.Up v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) := by
  obtain ⟨receipt,ran,actual,recorded⟩ := fixed_family p.input consistent
  obtain ⟨shown,good,matched⟩ := any_callback_trace_is_an_actual_checked_scheme p
  refine ⟨receipt,shown,ran,actual,good,fun v out => ?_⟩
  have sem := (C690.Rejection.deferred_models receipt.before v out).trans (matched v out)
  refine ⟨sem,?_⟩
  exact ((authentic_models p.input receipt ran).2 v out).symm.trans sem

theorem actual_composed_residual_returns_a_trace_scheme (p : Trace table key) :
    let i : Program 1 n := .family p.input
    ∃ a : Scheme i, advance expandedSlices i (prepare i) = .returned [a] ∧
      ∀ v out, (C690.EntryPoint.original i).Holds v out ↔ a.Up v out := by
  let i : Program 1 n := .family p.input
  have inside : expandedSlices.test i = true := by
    change (Yulang.I146.C701.FamilyData.certifiedSlices.test i || acceptsInput callbackCertificate i) = true
    have okay : acceptsInput callbackCertificate i = true := complete_membership p
    simp only [okay,Bool.or_true]
  have got := task_support_makes_single_checked_result expandedSlices i (prepare i)
    (C690.EntryPoint.original i) rfl inside
  exact ⟨expandedSlices.scheme i inside,got.1,got.2⟩

def tableOne : List (SymbolicCenter.Ref 1) := [⟨71,0⟩]

def leaf (b : Inference.Base) : Trace tableOne 71 := .leaf 0 ⟨71,0⟩ rfl rfl .all rfl b

def mixedReturns : Trace tableOne 71 := .pair (leaf .bool) (.pair (leaf .int) (leaf .unit))

theorem original_callback_has_source_membership :
    membership Yulang.I145.C697.Tail.Actual.input = true :=
  complete_membership (leaf .unit)

theorem actual_callbacks_produce_three_call_sites :
    (mixedReturns.draft (n := 1)).allowed = [71,71,71] ∧
      (mixedReturns.onBuild (Yulang.I146.C698.Shared.Assembly.base (n := 1))).calls.map (·.site) = [0,1,2] :=
  ⟨rfl,rfl⟩

theorem three_leaf_actual_replay :
    ∃ (receipt : Receipt (Program.family (s := 1) mixedReturns.input)) (r : Readback (Port 1)),
      run mixedReturns.input = .resumed receipt ∧ start mixedReturns.input = .deferred receipt.before ∧
      dataFirst (Program.family (s := 1) mixedReturns.input) = some r ∧
      ∀ v out,
        (receipt.before.Holds v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) ∧
        (receipt.plan.Up v out ↔ ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out) :=
  original_resume_matches_same_mask_readback mixedReturns (old_guard_accepts_trace mixedReturns rfl)

def twoIds : SymbolicEntry.Input 1 :=
  ⟨[⟨71,0⟩,⟨72,0⟩],.lam (.pair
    (.handler .all 0 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .bool))
    (.handler .all 1 (.app (.var 0) (.lit .unit)) (.var 0) (.lit .int)))⟩

theorem differs_in_identity_even_at_the_same_center :
    membership twoIds = false ∧
      dataFirst (Program.family (s := 1) twoIds) = none := ⟨rfl,rfl⟩

end Yulang.I146.C701.Callback
