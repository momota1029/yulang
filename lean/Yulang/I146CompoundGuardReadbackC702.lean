import Yulang.I146CompoundGuardModelsC702
import Yulang.I146CompoundGuardScopeC702
import Yulang.I146GuardChainReadbackC702

/-! The actual compound conditional emits three Boolean obligations,
one at each runtime-derived name. The returned scheme has the exact
ordinary model for all three independent literal arguments, without
specifying their result types or effect rows on input. -/
namespace Yulang.I146.C702.Guard.Compound

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Declarative)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C699.Local.GroundScope (valCode ground_row_join)
open Yulang.I146.C700.BoolLedger (root)
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.TreeModel (site callCode site_surface arg_surface seal_surface_of)
open Yulang.I146.C701.Covariant (clipped)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C701.Signed.Higher (signedCall capturedCalls signed_seal_exactly_matches_clamp)
open Yulang.I146.C702.Guard.Chain (emitted_arguments_match_literal_demands)
open Yulang.I145.C697.Arrow (fnValue)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.ReadbackTotal
open Common (rowEmpty rowJoin)

def resultCode : Code n :=
  ⟨.var binder,joined (joined (callCode (n := n) 0).row
    (joined (callCode (n := n) 1).row (callCode (n := n) 2).row)) (.var binder)⟩

def resultCalls (b c d : Base) : List (Call n) :=
  [⟨.pure (.base b),0⟩,⟨.pure (.base c),1⟩,⟨.pure (.base d),2⟩]

def sealedCompound (b c d : Base) : Code n :=
  (sealedRoot (resultCalls b c d) resultCode).subst (substitution [0,1,2])

theorem real_compound_conditions_own_exactly_the_three_calls (s : Nat) (b c d : Base) :
    ∃ st, traverseWith (n := n) closingTrial signedCall appendAll (compoundInput s b c d) =
      some (resultCode,st) ∧ st.core.internal.calls = resultCalls b c d ∧
      st.booleanSites = [0,1,2] ∧ st.core.internal.next = 3 :=
  ⟨_,rfl,rfl,rfl,rfl⟩

theorem actual_compound_draft (s : Nat) (b c d : Base) :
    compoundDraft (n := n) (compoundInput s b c d) = some ⟨[],sealedCompound b c d⟩ := rfl

theorem raw_body_is_the_compound_row (s : Nat) (ρ : Port n → Computation) (x : Computation) :
    valCode s (root ρ x) resultCode = returned x (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) := by
  have rowAt (i : Nat) :
      (callCode (n := n) i).row.eval Common.model (decode s (root ρ x)) =
        rowJoin x.2 (ρ (.site i)).2 := by
    change (joined (.var binder) (site (n := n) i).row).eval Common.model (decode s (root ρ x)) = _
    rw [ground_row_join]
    rfl
  change (x.1,(joined (joined (callCode (n := n) 0).row
    (joined (callCode (n := n) 1).row (callCode (n := n) 2).row)) (.var binder)).eval Common.model
      (decode s (root ρ x))) = _
  rw [ground_row_join,ground_row_join,ground_row_join,rowAt,rowAt,rowAt]
  rfl

theorem checked_code_has_the_compound_model (s : Nat) (ρ : Port n → Computation) (b c d : Base) :
    valCode s ρ (sealedCompound b c d) =
      let close := clipped (checksAsDemands b c d (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) (ρ .argument)
      fnValue close (returned close (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) rowEmpty := by
  have permits : ∀ q ∈ (resultCalls b c d : List (Call n)), permittedValue true q.input.ty = true := by
    intro q hit
    rcases List.mem_cons.mp hit with rfl|h
    · rfl
    rcases List.mem_cons.mp h with rfl|remaining
    · rfl
    obtain rfl := List.mem_singleton.mp remaining
    rfl
  unfold sealedCompound valCode
  rw [simultaneous_narrowing_interprets_any_code]
  let ν := narrow [0,1,2] ρ
  change valCode s ν (sealedRoot (resultCalls b c d) resultCode) = _
  rw [signed_seal_exactly_matches_clamp _ _ _ _ permits]
  have calls : capturedCalls s ν (resultCalls b c d) =
      checksAsDemands b c d (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2)) :=
    emitted_arguments_match_literal_demands s ρ [0,1,2] 0 [b,c,d] (fun _ h => h)
  rw [calls]
  let seed := clipped (checksAsDemands b c d (ρ (.site 0)) (ρ (.site 1)) (ρ (.site 2))) (ρ .argument)
  change fnValue seed (valCode s (root ν seed) resultCode) rowEmpty = _
  rw [raw_body_is_the_compound_row]
  apply congrArg (fun w => fnValue seed w rowEmpty)
  unfold returned evaluationRow
  rw [narrow_preserves_the_row [0,1,2] ρ (.site 0),
    narrow_preserves_the_row [0,1,2] ρ (.site 1),
    narrow_preserves_the_row [0,1,2] ρ (.site 2)]

theorem substitution_keeps_printable_and_visible_syntax (ss : List Nat) (code : Code n)
    (surface : Existing code.ty) (visible : CodeClear code) :
    Existing (code.subst (substitution ss)).ty ∧ CodeClear (code.subst (substitution ss)) := by
  have nv (x : Name (Port n)) : Existing (substitution ss x).ty := by
    cases x with
    | operation _ | visible _ => exact .var _
    | param p =>
      cases p with
      | argument | center _ | tail => exact .var _
      | site i =>
        simp only [substitution]
        split
        · exact .inter (.var _) (.base _)
        · exact .var _
  have cl (x : Name (Port n)) (notVisible : ∀ k, .visible k ≠ x) : CodeClear (substitution ss x) := by
    cases x with
    | operation _ | visible _ => exact clear_code_variable notVisible
    | param p =>
      cases p with
      | argument | center _ | tail => exact clear_code_variable notVisible
      | site i =>
        simp only [substitution]
        split
        · exact ⟨clear_append (clear_code_variable notVisible).1 clear_nil,(clear_code_variable notVisible).2⟩
        · exact clear_code_variable notVisible
  exact ⟨existing_subst surface _ nv,code_clear_subst code _ visible cl⟩

theorem compound_public_syntax_is_checked (b c d : Base) :
    ∃ r : Readback (Port n), checked [] (sealedCompound b c d) = some r := by
  have f := arg_surface (n := n) .root
  have R (i : Nat) : NamesClear (Yulang.I145.C696.Readback.rowSlots (callCode (n := n) i).row) :=
    clear_joined f.2.2 ((site_surface (n := n) i).2.2)
  have C : Existing (resultCode (n := n)).ty ∧ CodeClear resultCode :=
    ⟨f.1,⟨f.2.1,clear_joined (clear_joined (R 0) (clear_joined (R 1) (R 2))) f.2.2⟩⟩
  have A (q : Call n) (mem : q ∈ resultCalls b c d) : Existing q.input.ty ∧ CodeClear q.input := by
    rcases List.mem_cons.mp mem with rfl|rest
    · exact arg_surface (.lit b)
    rcases List.mem_cons.mp rest with rfl|tail
    · exact arg_surface (.lit c)
    obtain rfl := List.mem_singleton.mp tail
    exact arg_surface (.lit d)
  have h := seal_surface_of (resultCalls b c d) resultCode C A
  have printed := substitution_keeps_printable_and_visible_syntax [0,1,2] _ h.1 h.2
  exact checked_total_given_surface [] (sealedCompound b c d) printed.1
    (fun k m => False.elim (clear_code_names _ printed.2 k m))

private def allSiteValues (seed a l r : Computation) : Port n → Computation
  | .argument => seed
  | .site 0 => a
  | .site 1 => l
  | .site 2 => r
  | _ => (.bottom,rowEmpty)

theorem one_compound_checked_scheme_covers_all_ordinary_results (s : Nat) (b c d : Base) :
    ∃ q : Readback (Port n), compoundDisplay (compoundInput s b c d) = some q ∧
      ∀ out, Declarative (compoundInput s b c d) out ↔ ∃ ρ, q.Up s ρ out := by
  obtain ⟨q,got⟩ := compound_public_syntax_is_checked (n := n) b c d
  have sound := (checked_contract _ _ _ got).2.2
  refine ⟨q,by simpa only [compoundDisplay,actual_compound_draft,bind,Option.bind_some] using got,?_⟩
  intro out
  rw [compound_lambda_models]
  constructor
  · rintro ⟨a,l,r,seed,h⟩
    let ρ : Port n → Computation := allSiteValues seed a l r
    refine ⟨ρ,(sound s ρ out).mpr ?_⟩
    change Comp.le Common.model (valCode s ρ (sealedCompound b c d)) out
    rw [checked_code_has_the_compound_model]
    exact h
  · rintro ⟨ρ,w⟩
    have h : Comp.le Common.model (valCode s ρ (sealedCompound b c d)) out := (sound s ρ out).mp w
    rw [checked_code_has_the_compound_model] at h
    exact ⟨ρ (.site 0),ρ (.site 1),ρ (.site 2),ρ .argument,h⟩

end Yulang.I146.C702.Guard.Compound
