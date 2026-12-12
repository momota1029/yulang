import Fresh.IntervalPairCost

/-! Only incident pairs can emit facts. Even if the reference lists
    test many unrelated pairs, queue traffic is cubic. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def incident (cs : Constraints) (a : Fact) :=
  (nodes cs).flatMap fun z => match a with
    | .le x y => [Fact.le y z,.le z x,.joint x z,.joint z x]
    | .joint x y => [Fact.le x z,.le y z]

variable {cs : Constraints} {a b : Fact} {seen todo : List Fact} {k : Nat} {v : Labels}

theorem unrelated (p : Inside cs b) (miss : b ∉ incident cs a) :
    combine a b ++ combine b a = [] := by
  cases a with
  | le x y =>
    cases b with
    | le l r =>
      have one : y ≠ l := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨r,p.2,.head _⟩)
      have two : r ≠ x := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨l,p.1,.tail _ (.head _)⟩)
      simp [combine,one,two]
    | joint l r =>
      have one : x ≠ l := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨r,p.2,by simp⟩)
      have two : x ≠ r := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨l,p.1,by simp⟩)
      simp [combine,one,two]
  | joint x y =>
    cases b with
    | joint => rfl
    | le l r =>
      have one : l ≠ x := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨r,p.2,.head _⟩)
      have two : l ≠ y := by
        rintro rfl
        exact miss (List.mem_flatMap.mpr ⟨r,p.2,.tail _ (.head _)⟩)
      simp [combine,one,two]

theorem fire_incident (v a) (live : ∀ x ∈ seen, Inside cs x) :
    fire v seen a = fire v (seen.filter fun b => decide (b ∈ incident cs a)) a := by
  simp only [fire,List.flatMap_cons]
  induction seen with
  | nil => rfl
  | cons b bs ih =>
    specialize ih (fun x m => live x (.tail _ m))
    by_cases h : b ∈ incident cs a
    · simp [h,List.append_assoc] at ih ⊢
      exact ih
    · simp only [List.filter_cons,decide_eq_true_eq,h,↓reduceIte,List.flatMap_cons,
        unrelated (live b (.head _)) h,List.nil_append]
      exact ih

theorem Inv.fire_size (h : Inv v cs k seen todo) (a) :
    (fire v seen a).length ≤ 2 + 4 * (4 * (nodes cs).length + 1) := by
  rw [fire_incident v a (cs := cs) (fun x m => h.live x (List.mem_append_left _ m))]
  apply Nat.le_trans (fire_bound _ _ _)
  have sub : seen.filter (fun b => decide (b ∈ incident cs a)) ⊆ incident cs a :=
    fun _ m => of_decide_eq_true (List.mem_filter.mp m).2
  have count := count_subset (h.unique.sublist List.filter_sublist) sub
  have size : (incident cs a).length ≤ 4 * (nodes cs).length := by
    cases a <;> simp only [incident,List.length_flatMap,List.map_const',List.length_cons,
      List.length_nil,List.sum_replicate_nat,Nat.mul_comm (nodes cs).length] <;> omega
  omega

theorem Inv.traffic {k seen todo} (h : Inv v cs k seen todo) :
    (run v k seen todo).pops ≤ todo.length + k * (2 + 4 * (4 * (nodes cs).length + 1)) := by
  cases todo with
  | nil => rw [run.eq_def]; simp
  | cons a todo =>
    rw [run.eq_def]
    dsimp only
    split
    next dup =>
      have := Inv.traffic (h.skip dup)
      simp only [tick,List.length_cons]
      omega
    next fresh =>
      cases k with
      | zero => simp
      | succ k =>
        have tail := Inv.traffic (h.advance fresh)
        rw [List.length_append] at tail
        have := h.fire_size a
        simp only [tick,List.length_cons]
        rw [Nat.succ_mul k]
        omega
termination_by (k,todo.length)

theorem cubic (v cs) :
    let n := (nodes cs).length
    (compute v cs).pops ≤ cs.length + n * 2 + 2 * n * n * (2 + 4 * (4 * n + 1)) := by
  have init : Inv v cs (limit cs) [] (seeds cs) :=
    ⟨.nil,by simp,(inside v cs).seed,List.Subset.refl _,by simp,by simp⟩
  simpa only [compute,limit,seeds,List.length_append,List.length_map,List.length_flatMap,
    List.length_cons,List.length_nil,List.map_const',List.sum_replicate_nat] using init.traffic

end Fresh.Interval.Rigid.Pair
