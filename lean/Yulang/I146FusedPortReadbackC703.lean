import Yulang.I146FixedMaskSpecializationC703

/-! Replace the three structural-port attempts by one fixed/formal
close over a normally compiled ledger. Ground draft construction
is unchanged. Compare public results, not the private unclean code
retained alongside a public printout. -/
namespace Yulang.I146.C703.FusedReader

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (cleanCode)
open Yulang.I145.C697.Surface (Checked)
open Yulang.I145.C697.Emitter (Table)
open Yulang.I146.C698.Shared (Name Readback checked)
open Yulang.I146.C698.Shared.Assembly
open Yulang.I146.C698.Shared.IR (group)
open Yulang.I146.C703.ProgramReader (readDraft checkedCandidates Published)
open Yulang.I146.C703.Masks (publishing_same_normal_form_has_the_same_display_and_port_order)

abbrev View (n : Nat) := Checked × List (Name (Port n))
def view (r : Readback (Port n)) : View n := (r.display,r.order)

def views (x : Option (Readback (Port n))) : Option (View n) := x.map view

theorem view_of_first_checked_candidate (a b : Option (Readback (Port n))) :
    views (a.orElse (fun _ => b)) = (views a).orElse (fun _ => views b) := by
  cases a <;> rfl

def via (finish : Node n → Build n → Option (CompTerm (Name (Port n)))) (table : Table n) :
    Resolved s → Option (Draft n)
  | .lam body => do
    let (node,build) ← compile table [some rootInput] body base
    let code ← finish node build
    return ⟨build.permits,code⟩
  | _ => none

theorem a_later_structural_candidate_has_the_same_public_view_if_the_old_built_one
    (f g : Node n → Build n → Option (CompTerm (Name (Port n))))
    (preserves : ∀ q st old, f q st = some old →
      ∃ updated, g q st = some updated ∧ cleanCode updated = cleanCode old)
    (table : Table n) (src : Resolved s) (d : Draft n) (fitted : via f table src = some d) :
    views (readDraft (via g table src)) = views (readDraft (some d)) := by
  cases src with
  | lam body =>
    simp only [via,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq] at fitted
    obtain ⟨q,st,compiled,shown,raw,rfl⟩ := fitted
    obtain ⟨now,closed,model⟩ := preserves q st shown raw
    simp only [via,compiled,bind,Option.bind_some,closed,Option.pure_def,readDraft,views]
    exact publishing_same_normal_form_has_the_same_display_and_port_order _ _ _ model
  | _ => cases fitted

theorem any_old_port_draft_has_the_same_checked_view_as_the_fused_draft
    (table : Table n) (ast : Resolved s) (d : Draft n) (ready : portDraft table ast = some d) :
    views (readDraft (Masks.Fixed.draft table ast)) = views (readDraft (some d)) := by
  apply a_later_structural_candidate_has_the_same_public_view_if_the_old_built_one
    Yulang.I146.C698.Shared.Assembly.close Masks.Fixed.close ?_ table ast d ready
  intro q st code old
  cases h : group q.effects with
  | none => simp [Yulang.I146.C698.Shared.Assembly.close,h] at old
  | some g =>
    exact Masks.the_fixed_closer_preserves_normalized_ordinary_mask_code q st code
      ((Masks.the_new_closer_returns_the_identical_code_on_all_old_grouped_ledgers q st g h).trans old)

theorem any_formal_mask_draft_has_the_same_checked_view_as_the_fused_draft
    (table : Table n) (ast : Resolved s) (d : Draft n) (ready : Masks.draft table ast = some d) :
    views (readDraft (Masks.Fixed.draft table ast)) = views (readDraft (some d)) :=
  a_later_structural_candidate_has_the_same_public_view_if_the_old_built_one Masks.close Masks.Fixed.close
    Masks.the_fixed_closer_preserves_normalized_ordinary_mask_code _ _ _ ready

def plain (table : Table n) (ast : Resolved s) : Option (Draft n) :=
  (FamilyReader.widthDraft table ast).orElse (fun _ => ordinaryDraft table ast)

def candidates : Program s n → List (Unit → Option (Draft n))
  | .ground i => ProgramReader.candidates (.ground i)
  | .family i => [fun _ => plain i.table i.ast,fun _ => Masks.Fixed.draft i.table i.ast]

def read (p : Program s n) : Option (Readback (Port n)) :=
  checkedCandidates (candidates p)

theorem adding_an_equivalent_earlier_view_changes_nothing
    (a b : Option (Readback (Port n))) (same : views a = views b) :
    views (a.orElse (fun _ => b)) = views b := by
  rw [view_of_first_checked_candidate,same]
  cases views b <;> rfl

theorem three_structural_port_attempts_can_be_fused_without_changing_public_output
    (table : Table n) (ast : Resolved s) :
    views ((readDraft (plain table ast)).orElse (fun _ => readDraft (Masks.Fixed.draft table ast))) =
      views ((readDraft (FamilyReader.draft table ast)).orElse
        (fun _ => (readDraft (Masks.draft table ast)).orElse (fun _ => readDraft (Masks.Fixed.draft table ast)))) := by
  let fixed := readDraft (Masks.Fixed.draft table ast)
  let mask := readDraft (Masks.draft table ast)
  have removeMask : views (mask.orElse (fun _ => fixed)) = views fixed := by
    cases h : Masks.draft table ast with
    | none =>
      change views ((readDraft (Masks.draft table ast)).orElse (fun _ => fixed)) = views fixed
      rw [h]
      rfl
    | some d =>
      apply adding_an_equivalent_earlier_view_changes_nothing
      change views (readDraft (Masks.draft table ast)) = _
      rw [h]
      exact (any_formal_mask_draft_has_the_same_checked_view_as_the_fused_draft _ _ _ h).symm
  have assoc : FamilyReader.draft table ast = (plain table ast).orElse (fun _ => portDraft table ast) := by
    unfold FamilyReader.draft plain selectedDraft
    cases FamilyReader.widthDraft table ast <;> rfl
  rw [assoc,view_of_first_checked_candidate,view_of_first_checked_candidate,removeMask]
  cases earlier : plain table ast with
  | some _ => rfl
  | none =>
    cases h : portDraft table ast with
    | none => rfl
    | some d =>
      simp only [Option.orElse]
      rw [← any_old_port_draft_has_the_same_checked_view_as_the_fused_draft table ast d h]
      cases views fixed <;> rfl

end Yulang.I146.C703.FusedReader
