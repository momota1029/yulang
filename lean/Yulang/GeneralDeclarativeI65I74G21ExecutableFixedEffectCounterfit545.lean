import Yulang.GeneralDeclarativeI65I74G21FiniteSupportEffectProfiles545

namespace Yulang.G21OriginalKind535.FixedEffect545
open Common (Occurrence rowLe)

def freeChoices (c : Constraints) (q : Term × Term) := enumerateUnionFlags541 (roster c q)

def baselineBits (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) (o : Occurrence) : Bits :=
  ((freeChoices c q).find? (fun x => passes c x (supportBits table o))).getD (fun _ => false)

theorem baseline_fits_at_every_actual_occurrence {table : List (List Occurrence)}
    {c : Constraints} {q : Term × Term} (ok : feasible (supportedProfiles table) c q = true) (o : Occurrence) :
    passes c (baselineBits table c q o) (supportBits table o) = true := by
  obtain ⟨w,hw,eq⟩ := every_actual_occurrence_has_a_concrete_pattern_representative table o
  have hp : supportBits table w ∈ supportedProfiles table := List.mem_map_of_mem hw
  have found := List.any_eq_true.mp (List.all_eq_true.mp ok _ hp)
  rw [eq] at found
  unfold baselineBits
  cases d : (freeChoices c q).find? (fun x => passes c x (supportBits table o)) with
  | none =>
    obtain ⟨x,hx,yes⟩ := found
    exact False.elim (List.find?_eq_none.mp d x hx yes)
  | some x => exact List.find?_some (p := fun x => passes c x (supportBits table o)) d

abbrev Probe := Occurrence × Bits

def probePool (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) : List Probe :=
  (representatives table).flatMap (fun o => (freeChoices c q).map (fun x => (o,x)))

def probeFails (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) (p : Probe) : Bool :=
  passes c p.2 (supportBits table p.1) && !claim p.2 (supportBits table p.1) q

def badProbe (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) : Option Probe :=
  (probePool table c q).find? (probeFails table c q)

theorem each_false_uniform_finite_support_answer_has_an_executable_failing_probe
    {table : List (List Occurrence)} {c : Constraints} {q : Term × Term}
    (bad : uniform (supportedProfiles table) c q = false) :
    ∃ p, badProbe table c q = some p := by
  obtain ⟨y,hy,hyBad⟩ := List.all_eq_false.mp bad
  obtain ⟨o,ho,rfl⟩ := List.mem_map.mp hy
  have badLocal : (freeChoices c q).all (fun x => !passes c x (supportBits table o) ||
      claim x (supportBits table o) q) = false := Bool.eq_false_iff.mpr hyBad
  obtain ⟨x,hx,h⟩ := List.all_eq_false.mp badLocal
  have hp : (o,x) ∈ probePool table c q := List.mem_flatMap.mpr ⟨o,ho,List.mem_map_of_mem hx⟩
  have fail : probeFails table c q (o,x) = true := by
    unfold probeFails
    cases b : passes c x (supportBits table o) <;> cases v : claim x (supportBits table o) q <;> simp_all
  unfold badProbe
  cases t : (probePool table c q).find? (probeFails table c q) with
  | none => exact False.elim (List.find?_eq_none.mp t _ hp fail)
  | some p => exact ⟨p,rfl⟩

def patchedBits (table : List (List Occurrence)) (c : Constraints) (q : Term × Term)
    (p : Probe) (o : Occurrence) : Bits :=
  if o = p.1 then p.2 else baselineBits table c q o

def rowOfPatchedBits (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) (p : Probe) : Rows :=
  fun n o => patchedBits table c q p o n = true

def executeCounterfit (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) : Option Rows :=
  if feasible (supportedProfiles table) c q then
    (badProbe table c q).map (rowOfPatchedBits table c q)
  else none

theorem executable_fixed_effect_counterfit_returns_exactly_in_the_refuted_case
    (table : List (List Occurrence)) (c : Constraints) (q : Term × Term) :
    (∃ r, executeCounterfit table c q = some r) ↔ decideRows (supportedProfiles table) c q = .refuted := by
  by_cases f : feasible (supportedProfiles table) c q = true
  · by_cases yes : uniform (supportedProfiles table) c q = true
    · have none : badProbe table c q = none := by
        apply List.find?_eq_none.mpr
        intro p hp fail
        obtain ⟨o,ho,hm⟩ := List.mem_flatMap.mp hp
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hm
        have hy := List.mem_map_of_mem (f := supportBits table) ho
        have good := List.all_eq_true.mp (List.all_eq_true.mp yes _ hy) x hx
        unfold probeFails at fail
        cases p : passes c x (supportBits table o) <;> cases q : claim x (supportBits table o) q <;> simp_all
      simp [executeCounterfit,decideRows,f,yes,none]
    · obtain ⟨p,found⟩ := each_false_uniform_finite_support_answer_has_an_executable_failing_probe
        (table := table) (c := c) (q := q) (Bool.eq_false_iff.mpr yes)
      simp [executeCounterfit,decideRows,f,yes,found]
  · simp [executeCounterfit,decideRows,f]

theorem executable_fixed_effect_counterfit_builds_a_real_fit_with_a_real_failing_occurrence
    {table : List (List Occurrence)} {c : Constraints} {q : Term × Term} {r : Rows}
    (got : executeCounterfit table c q = some r) :
    fits c r (supportRows table) ∧
      ∃ o ∈ representatives table, q.1.rows r (supportRows table) o ∧ ¬ q.2.rows r (supportRows table) o := by
  unfold executeCounterfit at got
  split at got
  · rename_i ok
    obtain ⟨p,h,rfl⟩ := Option.map_eq_some_iff.mp got
    have tested := List.mem_of_find?_eq_some h
    have failed : probeFails table c q p = true := List.find?_some (p := probeFails table c q) h
    have ⟨prem,neg⟩ := Bool.and_eq_true_iff.mp failed
    have pp : p.1 ∈ representatives table := by
      obtain ⟨o,ho,h⟩ := List.mem_flatMap.mp tested
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp h
      exact ho
    let r := rowOfPatchedBits table c q p
    have atBits (o : Occurrence) : Matches r o (patchedBits table c q p o) := fun _ => Iff.rfl
    refine ⟨?_,p.1,pp,?_⟩
    · intro e he o
      have admissible : passes c (patchedBits table c q p o) (supportBits table o) = true := by
        by_cases eq : o = p.1
        · subst o
          simpa [patchedBits] using prem
        · simpa [patchedBits,eq] using baseline_fits_at_every_actual_occurrence ok o
      exact (local_passes_iff (atBits o) (support_bits_match table o)).mp admissible e he
    · have here : Matches r p.1 p.2 := by simpa [patchedBits] using atBits p.1
      have nq : ¬ (q.1.bits p.2 (supportBits table p.1) = true → q.2.bits p.2 (supportBits table p.1) = true) := by
        intro yes
        have v := (claim_iff _ _ _).mpr yes
        rw [v] at neg
        cases neg
      refine ⟨(term_point_semantics here (support_bits_match table p.1) _).mp ?_,?_⟩
      · cases h : q.1.bits p.2 (supportBits table p.1)
        · exact False.elim (nq (by simp [h]))
        · rfl
      · intro v
        exact nq (fun _ => (term_point_semantics here (support_bits_match table p.1) _).mpr v)
  · cases got

end Yulang.G21OriginalKind535.FixedEffect545
