import Yulang.DemandComponents
import Yulang.DemandBatchCost

/-!
# Independent three-way choices with a final contradiction

Every slot uses three distinct labels. Each branch requires a variant
containing an integer and permits the same label with any payload.
Only in the last slot are the upper labels cyclically shifted. Every
lower bound there still has a compatible upper bound in another branch.

A pair of blocks occupies one batch, so a three-way choice has two
batch paths. The formulas below count batch tests, not execution time.
-/
namespace Yulang.Demand.ComponentScale

open SignedStructural
open Inference (Comp)
open Components

abbrev C := Comp (model 0 Nat)
abbrev B (k : Nat) := Bound (Fin (k+1)) C

variable {k : Nat}

def band (i : Fin (k+1)) (j : Nat) : Circuit (B k) :=
  let target := if i = Fin.last k then (j + 1) % 3 else j
  .both (.atom (.lo i (.variant (3 * i.val + j) (.base .int), [])))
    (.atom (.hi i (.variant (3 * i.val + target) .top, [])))

def factor (i : Fin (k+1)) : Circuit (B k) :=
  .either (band i 0) (.either (band i 1) (band i 2))

def problem (k : Nat) : Circuit (B k) :=
  (List.finRange k).foldr (fun i p => .both (factor i.castSucc) p) (factor (Fin.last k))

private theorem mismatch (j : Nat) {v : Fin (k+1) → C}
    (h : (band (Fin.last k) j).Holds (Bound.Holds v)) : False := by
  simp only [band, ↓reduceIte, Circuit.Holds, Bound.Holds] at h
  have sub : Subtype (.variant (3*k+j) (.base .int) : Ty 0 Nat)
      (.variant (3*k+(j+1)%3) .top) := .trans h.1.1 h.2.1
  generalize he : 3*k+j = a at sub
  generalize hf : 3*k+(j+1)%3 = b at sub
  cases StructuralDecisions.Comparison.complete (leRow := @RowLe 0 Nat)
      (fun xy yz o mem => yz o (xy o mem)) sub with
  | variant => omega
  | record shape => cases shape

/-- Exactly the last factor fails. -/
theorem factor_solve (i : Fin (k+1)) :
    (factor i).solve (.isolated _) = true ↔ i ≠ Fin.last k := by
  rw [Circuit.solve_iff]
  constructor
  · rintro ⟨v, _, sat⟩ rfl
    change (band _ 0).Holds _ ∨ (band _ 1).Holds _ ∨ (band _ 2).Holds _ at sat
    rcases sat with hit | hit | hit
    · exact mismatch 0 hit
    · exact mismatch 1 hit
    · exact mismatch 2 hit
  · intro ne
    refine ⟨fun _ => (.variant (3 * i.val + 0) (.base .int), []),
      fun _ _ _ => ⟨.refl _, row_refl _⟩, Or.inl ?_⟩
    simp only [band, ne, ↓reduceIte, Circuit.Holds, Bound.Holds]
    exact ⟨⟨.refl _, row_refl _⟩, .variant (.top _), row_refl _⟩

theorem factors_problem (k : Nat) :
    factors (problem k) = (List.finRange (k+1)).map factor := by
  unfold problem
  rw [List.finRange_succ_last, List.map_append, List.map_map]
  induction List.finRange k with
  | nil => rfl
  | cons i is ih =>
    rw [List.foldr_cons, factors_both, ih]
    rfl

theorem reject (k : Nat) : (problem k).solve (.isolated _) = false := by
  refine Bool.eq_false_iff.mpr fun h => ?_
  obtain ⟨v, flow, sat⟩ := (Circuit.solve_iff ..).mp h
  have all := (factors_iff ..).mpr sat
  rw [factors_problem] at all
  exact (factor_solve (Fin.last k)).mp
    ((Circuit.solve_iff ..).mpr ⟨v, flow, all _ (List.mem_map_of_mem (List.mem_finRange _))⟩) rfl

theorem factor_paths (i : Fin (k+1)) : (factor i).paths = 2 := rfl

theorem full_visits (k : Nat) : (problem k).visits (.isolated _) = 2^(k+1) := by
  rw [Circuit.visits_eq_of_reject (reject k)]
  have count (xs : List (Fin k)) :
      (xs.foldr (fun i p => Circuit.both (factor i.castSucc) p) (factor (Fin.last k))).paths =
        2^(xs.length + 1) := by
    induction xs with
    | nil => rfl
    | cons i is ih =>
      rw [List.foldr_cons, Circuit.paths_both, factor_paths, ih, List.length_cons,
        Nat.pow_succ 2 (is.length+1), Nat.mul_comm]
  rw [problem, count, List.length_finRange]

private def slot : B k → Fin (k+1)
  | .lo i _ | .hi i _ => i

private theorem at_slot (i : Fin (k+1)) :
    ∀ a ∈ (factor i).atoms, slot a = i := by
  simp [factor, band, slot]

private theorem independent {i j : Fin (k+1)} (ne : i ≠ j) :
    Circuit.Apart (.isolated _) (factor i) (factor j) := by
  intro a ha b hb
  have diff : slot a ≠ slot b := by rw [at_slot i _ ha, at_slot j _ hb]; exact ne
  cases a <;> cases b <;> simp only [slot] at diff <;>
    simp [Bound.compatible, Flow.isolated, diff, Ne.symm diff]

theorem partition (k : Nat) : parts single (problem k) = (List.finRange (k+1)).map factor := by
  rw [parts_eq, factors_problem]
  apply divide_id single_routes
  rw [List.pairwise_map]
  exact List.Pairwise.imp (fun h => independent h) (List.nodup_finRange _)

theorem component_paths (k : Nat) :
    ((parts single (problem k)).map Circuit.paths).sum = 2 * (k+1) := by
  rw [partition, List.map_map]
  simp only [Function.comp_def, factor_paths, List.map_const', List.length_finRange,
    List.sum_replicate_nat, Nat.mul_comm]

private theorem vector_sum {α : Type} (xs : List α) (f : α → Nat) :
    ((List.finRange xs.length).map (fun i => f (vector xs)[i.val])).sum =
      (xs.map f).sum := by
  have atIndex : (List.finRange xs.length).map (fun i => (vector xs)[i.val]) = xs := by
    simp only [List.finRange, List.map_ofFn, Function.comp_def,
      vector, Vector.getElem_mk, List.getElem_toArray, List.ofFn_getElem]
  exact congrArg List.sum (show _ = _ by
    simpa only [List.map_map, Function.comp_def] using congrArg (List.map f) atIndex)

private theorem unique_sum {n : Nat} (xs : List (Fin n)) (j : Fin n) (unique : xs.Nodup) :
    (xs.map fun i => if i = j then 3 else 0).sum = if j ∈ xs then 3 else 0 := by
  induction xs with
  | nil => simp
  | cons i is ih =>
    obtain ⟨fresh, distinct⟩ := List.nodup_cons.mp unique
    rw [List.map_cons, List.sum_cons, ih distinct]
    by_cases eq : i = j
    · subst j; simp [fresh]
    · simp [eq, Ne.symm eq]

private theorem copies (i j : Fin (k+1)) :
    ((factor i).atoms.map (Buckets.lowerCopies single j)).sum = (if i = j then 3 else 0) ∧
    ((factor i).atoms.map (Buckets.upperCopies j)).sum = (if i = j then 3 else 0) := by
  by_cases eq : i = j <;> simp [factor, band, Buckets.lowerCopies, Buckets.upperCopies,
    single, eq]

/-- The actual registration table has three lowers and three uppers at
each destination, including the contradictory one. -/
theorem bucket_sizes (j : Fin (k+1)) :
    let row := (Buckets.collect single (vector (factors (problem k))))[j.val]
    row.1.length = 3 ∧ row.2.length = 3 := by
  dsimp only
  rw [Buckets.lower_length, Buckets.upper_length, factors_problem]
  erw [vector_sum _ (fun p : Circuit (B k) => (p.atoms.map (Buckets.lowerCopies single j)).sum),
    vector_sum _ (fun p : Circuit (B k) => (p.atoms.map (Buckets.upperCopies j)).sum)]
  simp only [List.map_map, Function.comp_def, (copies _ j).1, (copies _ j).2,
    unique_sum _ j (List.nodup_finRange _), List.mem_finRange, ↓reduceIte, and_self]

/-- Number of candidate pairs before the same-component shortcut. -/
theorem candidate_pairs (k : Nat) :
    let table := Buckets.collect single (vector (factors (problem k)))
    ((List.finRange (k+1)).map fun i => table[i.val].1.length * table[i.val].2.length).sum =
      9 * (k+1) := by
  dsimp only
  simp only [(bucket_sizes _).1, (bucket_sizes _).2, List.map_const', List.length_finRange,
    List.sum_replicate_nat]
  rw [Nat.mul_comm]

end Yulang.Demand.ComponentScale
