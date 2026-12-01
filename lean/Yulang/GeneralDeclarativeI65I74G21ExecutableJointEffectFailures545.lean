import Yulang.GeneralDeclarativeI65I74G21JointFixedEffectFailures545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence)

def batchNames (c qs : Constraints) : List Nat :=
  ((c ++ qs).flatMap (fun e => e.1.names ++ e.2.names)).eraseDups

theorem agreement_on_batch_names_preserves_every_claim
    {c qs : Constraints} {x z y : Bits} (agree : ∀ n ∈ batchNames c qs, x n = z n)
    (e : Term × Term) (he : e ∈ c ++ qs) : claim x y e = claim z y e := by
  unfold claim
  rw [same_on_names_same_bits _ (fun n hn => agree n (List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨e,he,List.mem_append_left _ hn⟩))),
    same_on_names_same_bits _ (fun n hn => agree n (List.mem_eraseDups.mpr (List.mem_flatMap.mpr
      ⟨e,he,List.mem_append_right _ hn⟩)))]

theorem agreement_on_batch_names_preserves_local_feasibility
    {c qs : Constraints} {x z y : Bits} (agree : ∀ n ∈ batchNames c qs, x n = z n) :
    passes c x y = passes c z y := by
  apply Bool.eq_iff_iff.mpr
  simp only [passes,List.all_eq_true]
  constructor <;> intro h e he
  · rw [← agreement_on_batch_names_preserves_every_claim agree e (List.mem_append_left _ he)]
    exact h e he
  · rw [agreement_on_batch_names_preserves_every_claim agree e (List.mem_append_left _ he)]
    exact h e he

def oneSampleChoices (table : List (List Occurrence)) (c qs : Constraints) (o : Occurrence) : List Bits :=
  (enumerateUnionFlags541 (batchNames c qs)).filter (fun x => passes c x (supportBits table o))

def setSite (f : Occurrence → Bits) (o : Occurrence) (x : Bits) : Occurrence → Bits :=
  fun w => if w = o then x else f w

def siteAssignments (table : List (List Occurrence)) (c qs : Constraints) :
    List Occurrence → List (Occurrence → Bits)
  | [] => [fun _ _ => false]
  | o::os => (siteAssignments table c qs os).flatMap fun prev =>
      (oneSampleChoices table c qs o).map (setSite prev o)

theorem finite_site_choices_enumerate_every_compatible_pattern_on_the_taken_sites
    (table : List (List Occurrence)) (c qs : Constraints) (points : List Occurrence)
    (w : Occurrence → Bits)
    (ok : ∀ o ∈ points, passes c (w o) (supportBits table o) = true) :
    ∃ x ∈ siteAssignments table c qs points,
      ∀ o ∈ points, ∀ n ∈ batchNames c qs, x o n = w o n := by
  induction points with
  | nil => exact ⟨fun _ _ => false,List.Mem.head _,fun o h => False.elim (List.not_mem_nil h)⟩
  | cons o os ih =>
    obtain ⟨prev,atPrev,agree⟩ := ih (fun p hp => ok p (List.Mem.tail _ hp))
    obtain ⟨next,atNext,matchNext⟩ := every_flag_assignment_has_an_enumerated_copy_on_the_given_roster541
      (batchNames c qs) (w o)
    have nextOk := (agreement_on_batch_names_preserves_local_feasibility (y := supportBits table o) matchNext).trans
      (ok o (List.Mem.head _))
    have chosen : next ∈ oneSampleChoices table c qs o := List.mem_filter.mpr ⟨atNext,nextOk⟩
    refine ⟨setSite prev o next,List.mem_flatMap.mpr ⟨prev,atPrev,List.mem_map_of_mem chosen⟩,?_⟩
    intro p hp n hn
    by_cases eq : p = o
    · subst p
      simpa only [setSite,↓reduceIte] using matchNext n hn
    · simpa only [setSite,ite_eq_right eq] using agree p ((List.mem_cons.mp hp).resolve_left eq) n hn

def checkSiteBooleans (table : List (List Occurrence)) (c qs : Constraints) (x : Occurrence → Bits) : Bool :=
  let points := finiteWitnessPool table qs.length
  points.all (fun o => passes c (x o) (supportBits table o)) &&
    qs.all (fun q => points.any (fun o => !claim (x o) (supportBits table o) q))

theorem finite_site_boolean_test_matches_its_declared_success_condition
    (table : List (List Occurrence)) (c qs : Constraints) (x : Occurrence → Bits) :
    checkSiteBooleans table c qs x = true ↔ FitsPoints table c qs x := by
  simp [checkSiteBooleans,FitsPoints,List.all_eq_true,List.any_eq_true]

def findJointFlags (table : List (List Occurrence)) (c qs : Constraints) : Option (Occurrence → Bits) :=
  (siteAssignments table c qs (finiteWitnessPool table qs.length)).find? (checkSiteBooleans table c qs)

theorem jointly_admissible_finite_witness_data_is_found_by_the_executable_enumeration
    {table : List (List Occurrence)} {c qs : Constraints} (w : Occurrence → Bits)
    (fitsP : FitsPoints table c qs w) : ∃ x, findJointFlags table c qs = some x := by
  obtain ⟨x,mem,agree⟩ := finite_site_choices_enumerate_every_compatible_pattern_on_the_taken_sites
    table c qs (finiteWitnessPool table qs.length) w fitsP.1
  have ok : FitsPoints table c qs x := by
    constructor
    · intro p hp
      rw [agreement_on_batch_names_preserves_local_feasibility (agree p hp)]
      exact fitsP.1 p hp
    · intro q hq
      obtain ⟨p,hp,bad⟩ := fitsP.2 q hq
      refine ⟨p,hp,?_⟩
      rw [agreement_on_batch_names_preserves_every_claim (agree p hp) q (List.mem_append_right _ hq)]
      exact bad
  have y := (finite_site_boolean_test_matches_its_declared_success_condition table c qs x).mpr ok
  unfold findJointFlags
  cases h : (siteAssignments table c qs (finiteWitnessPool table qs.length)).find? (checkSiteBooleans table c qs) with
  | none => exact False.elim (List.find?_eq_none.mp h x mem y)
  | some bits => exact ⟨bits,rfl⟩

def recognizeJointFailures (table : List (List Occurrence)) (c qs : Constraints) : Bool :=
  feasible (supportedProfiles table) c anchorTaut && (findJointFlags table c qs).isSome

theorem executable_joint_refutation_is_exact_for_a_single_original_row_assignment
    (table : List (List Occurrence)) (c qs : Constraints) :
    recognizeJointFailures table c qs = true ↔ JointFailures table c qs := by
  rw [joint_failures_are_exactly_one_global_row_fit_and_compatible_bounded_witnesses,
    recognizeJointFailures,Bool.and_eq_true]
  constructor
  · rintro ⟨whole,found⟩
    obtain ⟨x,got⟩ := Option.isSome_iff_exists.mp found
    have yes : checkSiteBooleans table c qs x = true :=
      List.find?_some (p := checkSiteBooleans table c qs) got
    exact ⟨whole,x,(finite_site_boolean_test_matches_its_declared_success_condition table c qs x).mp yes⟩
  · rintro ⟨whole,w,fit⟩
    exact ⟨whole,Option.isSome_iff_exists.mpr
      (jointly_admissible_finite_witness_data_is_found_by_the_executable_enumeration w fit)⟩

def materializeJointFailures (table : List (List Occurrence)) (c qs : Constraints) : Option Rows :=
  if feasible (supportedProfiles table) c anchorTaut then
    (findJointFlags table c qs).map (fun x n o =>
      (if o ∈ finiteWitnessPool table qs.length then x o else baselineBits table c anchorTaut o) n = true)
  else none

theorem executable_joint_witness_materializes_exactly_when_joint_refutation_is_true
    (table : List (List Occurrence)) (c qs : Constraints) :
    (∃ r, materializeJointFailures table c qs = some r) ↔ recognizeJointFailures table c qs = true := by
  by_cases good : feasible (supportedProfiles table) c anchorTaut = true
  · cases h : findJointFlags table c qs <;> simp [materializeJointFailures,recognizeJointFailures,good,h]
  · simp [materializeJointFailures,recognizeJointFailures,good]

theorem a_materialized_joint_refutation_replays_every_failure_in_the_same_real_assignment
    {table : List (List Occurrence)} {c qs : Constraints} {r : Rows}
    (got : materializeJointFailures table c qs = some r) :
    fits c r (supportRows table) ∧ ∀ q ∈ qs,
      ¬ Common.rowLe (q.1.rows r (supportRows table)) (q.2.rows r (supportRows table)) := by
  unfold materializeJointFailures at got
  split at got
  · rename_i okay
    obtain ⟨x,found,rfl⟩ := Option.map_eq_some_iff.mp got
    have yes : checkSiteBooleans table c qs x = true := List.find?_some (p := checkSiteBooleans table c qs) found
    obtain ⟨valid,failures⟩ := (finite_site_boolean_test_matches_its_declared_success_condition table c qs x).mp yes
    let b (o : Occurrence) : Bits :=
      if o ∈ finiteWitnessPool table qs.length then x o else baselineBits table c anchorTaut o
    let r : Rows := fun n o => b o n = true
    have matchB (o : Occurrence) : Matches r o (b o) := fun _ => Iff.rfl
    refine ⟨?_,?_⟩
    · intro e he o
      have p : passes c (b o) (supportBits table o) = true := by
        by_cases h : o ∈ finiteWitnessPool table qs.length
        · simpa [b,h] using valid o h
        · simpa [b,h] using baseline_fits_at_every_actual_occurrence okay o
      exact (local_passes_iff (matchB o) (support_bits_match table o)).mp p e he
    · intro q h all
      obtain ⟨o,ho,fail⟩ := failures q h
      have atPoint : claim (b o) (supportBits table o) q = false := by simpa [b,ho] using fail
      obtain ⟨yes,no⟩ := (claim_false_exactly_means_actual_membership_on_the_source_but_not_the_target
        (matchB o) (support_bits_match table o) q).mp atPoint
      exact no (all o yes)
  · cases got

end Yulang.G21OriginalKind535.FixedEffect545
