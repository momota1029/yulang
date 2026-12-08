import Yulang.I146ScalarProfileCoverageC700

/-! A first source-only piece with proved total, exact checked
readback. Nothing about its membership is stated in terms of
compiler success, a solver valuation, or an expected result type. -/
namespace Yulang.I146.C700.Profile

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C699.Local.GroundScope (valCode)
open Yulang.I146.C699.Local.ScalarLambda (formal)
open Yulang.I146.C700.BoolLedger (abstractPlan)
open Yulang.I146.C700.Wide (scalarDraft structuralGate structural_gate_sound scalar_draft_exact)
open Yulang.I146.C700.ReadbackTotal
open Yulang.I145.C697.Surface (Existing check_exact)

def sourceProfile (i : Input s) : Bool :=
  if i.context.isEmpty then
    match i.body with
    | .lam b => (layout [.root] b).isSome
    | t => (layout [] t).any (!·.requiresBool)
  else false

def DataSlice (i : Input s) : Prop := sourceProfile i = true

instance (i : Input s) : Decidable (DataSlice i) := inferInstanceAs (Decidable (sourceProfile i = true))

theorem source_profile_compiles (i : Input s) (belongs : DataSlice i) :
    ∃ d : Draft n, scalarDraft structuralGate i = some d ∧
      d.allowed = [] ∧ Existing d.code.ty ∧ CodeClear d.code := by
  have env : i.context = [] := by
    unfold DataSlice sourceProfile at belongs
    split at belongs
    · rename_i hit
      exact List.isEmpty_iff.mp hit
    · cases belongs
  unfold DataSlice sourceProfile at belongs
  simp only [env,List.isEmpty_nil,ite_true] at belongs
  split at belongs
  · rename_i t original
    obtain ⟨profile,lay⟩ := Option.isSome_iff_exists.mp belongs
    have initial : Environments n [.root] [formal] :=
      .cons ⟨.root,clear_code_variable (fun _ h => by cases h)⟩ .nil
    obtain ⟨p,walked,shaped,_⟩ := layout_gives_walk (structuralGate (n := n)) i.declarations t [.root] [formal] 0 profile initial lay
    have qual := (check_exact _).mpr (matches_existing shaped.1)
    exact ⟨⟨[],abstractPlan p⟩,by simp [scalarDraft,original,env,walked,qual],rfl,
      abstract_plan_existing p (matches_existing shaped.1),abstract_plan_clear p shaped.2⟩
  · rename_i t noLam
    cases h : layout [] i.body with
    | none => simp [h] at belongs
    | some profile =>
      have noBool : profile.requiresBool = false := by simpa [h] using belongs
      obtain ⟨p,walked,shaped,same⟩ :=
        layout_gives_walk (structuralGate (n := n)) i.declarations i.body [] [] 0 profile .nil h
      have clearBool : p.bool = false := same.trans noBool
      refine ⟨⟨[],p.code⟩,?_,rfl,matches_existing shaped.1,shaped.2⟩
      unfold scalarDraft
      split
      · rename_i x impossible
        exact False.elim (noLam x impossible)
      · simp [env,walked,clearBool]

def dataReadback (i : Input s) : Option (Readback (Port n)) := do
  if sourceProfile i then
    let d ← scalarDraft structuralGate i
    checked d.allowed d.code
  else none

theorem data_slice_total_exact (i : Input s) (belongs : DataSlice i) :
    ∃ r : Readback (Port n), dataReadback i = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨d,ran,empty,valid,hidden⟩ := source_profile_compiles (n := n) i belongs
  obtain ⟨r,published⟩ := checked_total_given_surface d.allowed d.code valid
    (fun k seen => False.elim (clear_code_names _ hidden k seen))
  refine ⟨r,by simp [dataReadback,show sourceProfile i = true from belongs,ran,published],fun out => ?_⟩
  refine (scalar_draft_exact _ structural_gate_sound _ _ ran out).trans ?_
  have lens := (checked_contract _ _ _ published).2.2
  exact ⟨fun ⟨ρ,h⟩ => ⟨ρ,(lens _ _ _).mpr h⟩,fun ⟨ρ,h⟩ => ⟨ρ,(lens _ _ _).mp h⟩⟩

def dataFirst (i : Program s n) : Option (Readback (Port n)) :=
  match i with
  | .ground x => (dataReadback x).orElse (fun _ => Wide.display (.ground x))
  | .family x => Wide.display (.family (s := s) x)

theorem actual_data_first_total_exact (i : Input s) (belongs : DataSlice i) :
    ∃ r : Readback (Port n), dataFirst (.ground i) = some r ∧
      ∀ out, Declarative i out ↔ ∃ ρ, r.Up s ρ out := by
  obtain ⟨r,got,proof⟩ := data_slice_total_exact (n := n) i belongs
  exact ⟨r,by simp [dataFirst,got],proof⟩

theorem original_scalar_positive_controls_have_source_membership :
    DataSlice Yulang.I144.C690.Controls.one ∧ DataSlice Yulang.I144.C690.Controls.field ∧
      DataSlice Yulang.I144.C690.Controls.branchPair ∧ DataSlice Yulang.I145.C696.Controls.recordChoice :=
  ⟨rfl,rfl,rfl,rfl⟩

def computedRootViaProjection : Input 2 :=
  ⟨[],[],.lam (.letE (.fst (.pair (.var 0) (.lit .unit)))
    (.branch (.var 0) (.var 1) (.lit .bool)))⟩

theorem computed_let_shape_has_source_membership : DataSlice computedRootViaProjection := rfl

theorem wider_success_is_not_used_as_membership : ¬ DataSlice BoolLedger.computedAlias := by
  intro h
  cases h

theorem source_profile_does_not_guess_integer_is_boolean : ¬ DataSlice BoolLedger.wrongGuard := by
  intro h
  cases h

end Yulang.I146.C700.Profile
