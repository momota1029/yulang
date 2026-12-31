import Yulang.StructuralReference

/-!
# Size of the visible fields of a structural type

Charge the first visible value of each requested label at most once.
Missing labels cost zero. The bound applies to arbitrary record tails,
including repeated labels and ill-formed record spines.
-/
namespace Yulang.StructuralDecisions

open StructuralBase

variable {ρ : Type u}

private theorem distinct_labels (ls : List Nat) : ls.eraseDups.Nodup := by
  cases ls with
  | nil => exact .nil
  | cons i rest =>
    rw [List.eraseDups_cons, List.nodup_cons]
    exact ⟨by simp, distinct_labels _⟩
termination_by ls.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem labels_unique (t : Ty ρ) : (labels t).eraseDups.Nodup :=
  distinct_labels _

theorem labels_mem (t : Ty ρ) (l : Nat) : l ∈ (labels t).eraseDups ↔ l ∈ labels t :=
  List.mem_eraseDups

private def weight (t : Ty ρ) (l : Nat) : Nat := ((t.lookup l).map nodes).getD 0

private theorem record_weight (l : Nat) (v t : Ty ρ) (ls : List Nat)
    (distinct : ls.Nodup) :
    (ls.map (weight (.record l v t))).sum ≤ nodes v + (ls.map (weight t)).sum := by
  induction ls with
  | nil => simp
  | cons i rest ih =>
    obtain ⟨fresh, unique⟩ := List.nodup_cons.mp distinct
    rw [List.map_cons, List.sum_cons, List.map_cons, List.sum_cons]
    by_cases eq : i = l
    · subst i
      have same : rest.map (weight (.record l v t)) = rest.map (weight t) := by
        apply List.map_congr_left
        intro j mem
        have ne : j ≠ l := fun e => fresh (e ▸ mem)
        simp only [weight, Ty.lookup, ite_eq_right ne]
      have head : weight (.record l v t) l = nodes v := by simp [weight, Ty.lookup]
      rw [same, head]
      omega
    · have head : weight (.record l v t) i = weight t i := by
        simp only [weight, Ty.lookup, ite_eq_right eq]
      rw [head]
      have := ih unique
      omega

private theorem zero_sum (ls : List Nat) : (ls.map (fun _ => 0 : Nat → Nat)).sum = 0 := by
  induction ls <;> simp_all

theorem fields_size (t : Ty ρ) (ls : List Nat) (distinct : ls.Nodup) :
    1 + (ls.map (fun l => ((t.lookup l).map nodes).getD 0)).sum ≤ nodes t := by
  change 1 + (ls.map (weight t)).sum ≤ nodes t
  induction t with
  | record l v t _ ih =>
    rw [nodes]
    have := record_weight l v t ls distinct
    omega
  | _ =>
    unfold weight
    simp only [Ty.lookup, Option.map_none, Option.getD_none, zero_sum, nodes]
    omega

end Yulang.StructuralDecisions
