import Yulang.I145FreshLedgerC697
import Yulang.I144PositiveProjectionC694

/-! Local readback bridges for the structural data constructors. The field
rule is uniform in field ID, row, value parameters and record spine,
not a recognizer for the required field example. -/
namespace Yulang.I145.C697.Emitter.Data

open Yulang.I144.C690
open LetComposition (Minimum)
open FamilySemantics (le_trans)
open CommonEffectRecursiveSource (Expr Typing)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration
open Yulang.I143.C679.LetEta (comp_refl)
open CommonFiniteOptionalInspection
open Common (rowJoin rowLe_refl subtype_refl)

theorem fieldRead_exact (tag : Nat) (ty payload : Ty n)
    (found : recordField tag ty = some payload) (ρ : Name n → Computation) (q : Common.Ty) :
    Common.Subtype (ty.eval Common.model ρ) (Common.required tag q) ↔
      Common.Subtype (payload.eval Common.model ρ) q := by
  induction ty generalizing payload with
  | record current x tail hX hR =>
    by_cases same : current = tag
    · subst current
      have hit : some x = some payload := by simpa [recordField] using found
      obtain rfl := Option.some.inj hit.symm
      exact Common.common_singleton_requirement_iff _ _ _ _
    · have diff : tag ≠ current := Ne.symm same
      have next : recordField tag tail = some payload := by simpa [recordField,same] using found
      refine (Iff.trans ?_ (hR payload next))
      exact forall_congr' (fun depth =>
        record_other_required_at_iff depth current tag
          (x.eval Common.model ρ) (tail.eval Common.model ρ) q diff)
  | _ => cases found

theorem field_at_code (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (tag : Nat) (e : Expr s)
    (x : Code n) (payload : Ty n) (found : recordField tag x.ty = some payload)
    (ρ : Name n → Computation) (one : Minimum S Γ e (x.eval Common.model ρ)) :
    Minimum S Γ (.field tag e) ((⟨payload,x.row⟩ : Code n).eval Common.model ρ) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | field inside bound =>
      rename_i value eff
      have v := (one _).mp inside
      exact le_trans _ (value,eff) _ ⟨(fieldRead_exact tag _ _ found ρ value).mp v.1,v.2⟩ bound
  · intro allowed
    exact .field ((one _).mpr
      ⟨(fieldRead_exact tag _ _ found ρ _).mpr (subtype_refl _),rowLe_refl _⟩) allowed

theorem project_first (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (e : Expr s)
    (a b : Common.Ty) (r : Common.Row) (h : Minimum S Γ e (Common.pair a b,r)) :
    Minimum S Γ (.fst e) (a,r) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | fst found below =>
      rename_i value₁ value₂ eff
      have minimum := (h _).mp found
      exact le_trans _ (value₁,eff) _ ⟨((Common.common_pair_iff _ _ _ _).mp minimum.1).1,minimum.2⟩ below
  · intro ok
    exact .fst ((h _).mpr (comp_refl _)) ok

theorem project_second (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (e : Expr s)
    (a b : Common.Ty) (r : Common.Row) (h : Minimum S Γ e (Common.pair a b,r)) :
    Minimum S Γ (.snd e) (b,r) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | snd found below =>
      rename_i value₁ value₂ eff
      have minimum := (h _).mp found
      exact le_trans _ (value₂,eff) _ ⟨((Common.common_pair_iff _ _ _ _).mp minimum.1).2,minimum.2⟩ below
  · intro ok
    exact .snd ((h _).mpr (comp_refl _)) ok

theorem pair_minimum (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (x y : Expr s) (a b : Computation)
    (left : Minimum S Γ x a) (right : Minimum S Γ y b) :
    Minimum S Γ (.pair x y) (Common.pair a.1 b.1, rowJoin a.2 b.2) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | pair l r upto =>
      rename_i c d
      have lh := (left _).mp l
      have rh := (right _).mp r
      exact le_trans _ (Common.pair c.1 d.1,rowJoin c.2 d.2) _ ⟨(Common.common_pair_iff _ _ _ _).mpr ⟨lh.1,rh.1⟩,
        ActionScope.join_down lh.2 rh.2⟩ upto
  · intro up
    exact .pair ((left _).mpr (comp_refl _)) ((right _).mpr (comp_refl _)) up

theorem branch_minimum (S : List CommonEffectRecursiveSource.SemanticSignature)
    (Γ : List (CommonEffectRecursiveSource.Binding s)) (g x y : Expr s) (a b c : Computation)
    (guard : Minimum S Γ g a) (yes : Common.Subtype a.1 (.base .bool))
    (left : Minimum S Γ x b) (right : Minimum S Γ y c) :
    Minimum S Γ (.branch g x y) (.union b.1 c.1, rowJoin a.2 (rowJoin b.2 c.2)) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | branch g x y bound =>
      rename_i r b₁ c₁
      have hg := (guard _).mp g
      have hx := (left _).mp x
      have hy := (right _).mp y
      exact le_trans _ (.union b₁.1 c₁.1,rowJoin r (rowJoin b₁.2 c₁.2)) _ ⟨Common.common_union_mono hx.1 hy.1,
        ActionScope.join_down hg.2 (ActionScope.join_down hx.2 hy.2)⟩ bound
  · intro bound
    exact .branch ((guard _).mpr ⟨yes,rowLe_refl _⟩) ((left _).mpr (comp_refl _))
      ((right _).mpr (comp_refl _)) bound

def knownWidth : Ty n → Bool
  | .record _ _ _ | .exactEmpty | .emptyRecord => true
  | _ => false

theorem known_record_width (a : Ty n) (ρ : Name n → Computation) (h : knownWidth a = true) :
    Common.Subtype (a.eval Common.model ρ) Common.emptyRecord := by
  cases a
  case record tag v t =>
    exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl
  case exactEmpty => exact Common.exactEmpty_below_width
  case emptyRecord => exact Common.subtype_refl _
  all_goals cases h

def discharges (n : Nat) (g : Need n) : Bool :=
  g.trivial ||
    match g with
    | .val a .emptyRecord => knownWidth a
    | _ => false

theorem discharge_sound (ρ : Name n → Computation) (g : Need n) (h : discharges n g = true) :
    g.Holds ρ := by
  rcases Bool.or_eq_true_iff.mp h with first | extra
  · exact cheap_guard_sound ρ g first
  · cases g with
    | eff _ _ => cases extra
    | val a b => cases b <;> first | exact known_record_width a ρ extra | cases extra

def dischargeWidths (found : Step n) : Option (Code n) :=
  if found.needs.all (discharges n) then some (Yulang.I145.C696.Readback.cleanCode found.code) else none

theorem discharge_valid (found : Step n) (c : Code n)
    (ran : dischargeWidths found = some c) (ρ : Name n → Computation) :
    AllNeeds ρ found.needs ∧ c.eval Common.model ρ = found.code.eval Common.model ρ := by
  unfold dischargeWidths at ran
  split at ran
  · rename_i all
    obtain rfl := Option.some.inj ran.symm
    exact ⟨fun g mem => discharge_sound ρ g (List.all_eq_true.mp all g mem),
      Yulang.I145.C696.Readback.cleanCode_eval _ _⟩
  · cases ran

end Yulang.I145.C697.Emitter.Data
