import Yulang.GeneralDeclarativeI65I74OriginalMaskTriplet495

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation byMode)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeWitnessOrigins350 (Table)
open RetainedFull445 (FullProblem)
open Checker408 (Problem)

def originalAliasReadRows495 (start : Nat) : List OriginalAliasHop495 → List Equation
  | [] => []
  | hop::rest => originalAliasHopRow495 start hop :: originalAliasReadRows495 hop.next rest

def maskAliasLinkedRows495 (start : Nat) (w : AliasLinkedWidthReceipt495) : List Equation :=
  linkedWidthEquation495 w :: originalAliasReadRows495 start w.edges

def originalMaskTripletRows495 (a : RawWhereSpan494) (w : OriginalMaskTripletWire495) : List Equation :=
  ([.lower,.actual,.upper] : List Mode).flatMap fun mode =>
    maskAliasLinkedRows495 (byMode a.tail mode) (w.forMode mode)

def KeepsVisibleOn495 (t u : Table) (rows : List Equation) : Prop :=
  ∀ e ∈ rows,
    e ∈ GeneralDeclarativeWitnessOrigins350.visible t →
    e ∈ GeneralDeclarativeWitnessOrigins350.visible u

theorem backed_alias_path_keeps_exact_indices_on_its_visibility_footprint495
    {s : GeneralDeclarativeHead320.State} {t u : Table} {start finish : Nat}
    {wire : List OriginalAliasHop495}
    (pass : OriginalBackedAliasPath495 s t start wire finish)
    (visible : KeepsVisibleOn495 t u (originalAliasReadRows495 start wire)) :
    OriginalBackedAliasPath495 s u start wire finish := by
  induction wire generalizing start with
  | nil => exact pass
  | cons hop rest ih =>
    obtain ⟨atIndex,live,steps⟩ := pass
    exact ⟨atIndex,visible _ List.mem_cons_self live,
      ih steps (fun e used => visible e (List.mem_cons_of_mem _ used))⟩

theorem linked_width_read_keeps_its_original_value_rows495
    {p : Problem} {a : RawWhereSpan494} {mode : Mode} {t u : Table} {w : AliasLinkedWidthReceipt495}
    (actual : OriginalAliasLinkedWidth495 p a mode t w)
    (keep : KeepsVisibleOn495 t u (maskAliasLinkedRows495 (byMode a.tail mode) w)) :
    OriginalAliasLinkedWidth495 p a mode u w := by
  obtain ⟨same,path,index,backed⟩ := actual
  exact ⟨same,
    backed_alias_path_keeps_exact_indices_on_its_visibility_footprint495 path
      (fun row present => keep row (List.mem_cons_of_mem _ present)),
    index,keep _ List.mem_cons_self backed⟩

theorem original_triplet_acceptance_is_monotone_on_its_own_rows495
    (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493)
    (t u : Table) (w : OriginalMaskTripletWire495)
    (kept : KeepsVisibleOn495 t u (originalMaskTripletRows495 a w))
    (passed : checkOriginalMaskTriplet495 p a c t w = true) :
    checkOriginalMaskTriplet495 p a c u w = true := by
  obtain ⟨raw,candidate,escape,all⟩ := (check_original_mask_triplet_exact495 p a c t w).mp passed
  apply (check_original_mask_triplet_exact495 p a c u w).mpr
  refine ⟨raw,candidate,escape,fun mode => ?_⟩
  obtain ⟨route,clean⟩ := all mode
  refine ⟨linked_width_read_keeps_its_original_value_rows495 route ?_,clean⟩
  intro e here backed
  exact kept e (List.mem_flatMap.mpr ⟨mode,by cases mode <;> simp,here⟩) backed

/-- Off-footprint release-table changes cannot affect this finite receipt.
This is not an invariance claim for the language or a global checker. -/
theorem the_original_mask_triplet_ignores_all_off_footprint_changes495
    (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493)
    (t u : Table) (w : OriginalMaskTripletWire495)
    (same : ∀ e ∈ originalMaskTripletRows495 a w,
      e ∈ GeneralDeclarativeWitnessOrigins350.visible t ↔ e ∈ GeneralDeclarativeWitnessOrigins350.visible u) :
    checkOriginalMaskTriplet495 p a c t w = checkOriginalMaskTriplet495 p a c u w := by
  cases x : checkOriginalMaskTriplet495 p a c t w <;>
    cases y : checkOriginalMaskTriplet495 p a c u w
  · rfl
  · have contra := original_triplet_acceptance_is_monotone_on_its_own_rows495 p a c u t w
      (fun e h => (same e h).mpr) y
    rw [x] at contra
    cases contra
  · have contra := original_triplet_acceptance_is_monotone_on_its_own_rows495 p a c t u w
      (fun e h => (same e h).mp) x
    rw [y] at contra
    cases contra
  · rfl

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
