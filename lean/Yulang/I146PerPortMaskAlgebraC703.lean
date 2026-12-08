import Yulang.I146GroupSharedTailC698

/-! A shared tail can coexist with a different finite head allowance
at every genuine row port. Repeated occurrences of a port intersect
their capture masks, rather than identifying its row with the rows
at other ports. -/
namespace Yulang.I146.C703.Masks

open Common (Row Occurrence rowLe rowJoin rowEmpty)
open CommonSignedRows (Capturable commonResidual)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Tail (allHandled residual_iff_join)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR

def common : List (List Nat) → List Nat
  | [] => []
  | m::ms => m.filter fun k => ms.all fun xs => xs.contains k

theorem key_is_captured_wherever_the_port_occurs
    (ms : List (List Nat)) (nonempty : ms ≠ []) (k : Nat) :
    k ∈ common ms ↔ ∀ m ∈ ms, k ∈ m := by
  cases ms with
  | nil => contradiction
  | cons m ms =>
    simp only [common,List.mem_filter,List.all_eq_true,List.contains_iff_mem,List.forall_mem_cons]

theorem whole_zero_capture_is_preserved_at_every_coordinate
    (ms : List (List Nat)) (nonempty : ms ≠ []) (p : Occurrence) :
    allHandled (common ms) p ↔ ∀ m ∈ ms, allHandled m p := by
  constructor
  · intro placed m h
    exact ⟨(key_is_captured_wherever_the_port_occurs ms nonempty _).mp placed.1 m h,placed.2⟩
  · intro all
    have keys := (key_is_captured_wherever_the_port_occurs ms nonempty _).mpr
      (fun m h => (all m h).1)
    cases ms with
    | nil => contradiction
    | cons m ms => exact ⟨keys,(all m List.mem_cons_self).2⟩

theorem a_port_row_uses_the_intersection_of_its_capture_heads
    (ms : List (List Nat)) (nonempty : ms ≠ []) (row tail : Row) :
    rowLe row (rowJoin (allHandled (common ms)) tail) ↔
      ∀ m ∈ ms, rowLe (commonResidual m row) tail := by
  constructor
  · intro h m found
    apply (residual_iff_join m row tail).mpr
    exact fun o seen => (h o seen).elim
      (fun cap => .inl ((whole_zero_capture_is_preserved_at_every_coordinate ms nonempty o).mp cap m found))
      Or.inr
  · intro ok p seen
    by_cases pass : tail p
    · exact .inr pass
    · refine .inl ((whole_zero_capture_is_preserved_at_every_coordinate ms nonempty p).mpr ?_)
      intro m hm
      rcases (residual_iff_join m row tail).mp (ok m hm) p seen with cap | h
      · exact cap
      · exact False.elim (pass h)

abbrev Entry (α : Type) := α × List Nat

def occurrences [DecidableEq α] (xs : List (Entry α)) (p : α) : List (List Nat) :=
  (xs.filter fun x => x.1 == p).map Prod.snd

def heads [DecidableEq α] (xs : List (Entry α)) (p : α) : List Nat := common (occurrences xs p)

theorem mask_occurs_iff [DecidableEq α] (xs : List (Entry α)) (p : α) (m : List Nat) :
    m ∈ occurrences xs p ↔ (p,m) ∈ xs := by
  unfold occurrences
  constructor
  · intro member
    obtain ⟨⟨p',m'⟩,entry,rfl⟩ := List.mem_map.mp member
    rw [List.mem_filter,beq_iff_eq] at entry
    obtain rfl := entry.2
    exact entry.1
  · intro member
    exact List.mem_map.mpr ⟨(p,m),List.mem_filter.mpr ⟨member,beq_self_eq_true p⟩,rfl⟩

theorem seen_port_has_a_nonempty_mask_family [DecidableEq α] (xs : List (Entry α)) (p : α)
    (seen : p ∈ xs.map Prod.fst) : occurrences xs p ≠ [] := by
  obtain ⟨⟨p',m⟩,entry,rfl⟩ := List.mem_map.mp seen
  have kept := (mask_occurs_iff xs p' m).mpr entry
  intro no
  rw [no] at kept
  exact List.not_mem_nil kept

def rows (ρ : α → Computation) (xs : List (Entry α)) : Row :=
  Fold (xs.map fun x => commonResidual x.2 (ρ x.1).2)

theorem whole_rows_are_bounded_iff_every_piece_is_bounded
    (ρ : α → Computation) (xs : List (Entry α)) (tail : Row) :
    rowLe (rows ρ xs) tail ↔ ∀ x ∈ xs, rowLe (commonResidual x.2 (ρ x.1).2) tail := by
  induction xs with
  | nil =>
    exact ⟨fun _ x no => False.elim (List.not_mem_nil no),fun _ => Common.rowEmpty_le _⟩
  | cons x xs ih =>
    change rowLe (rowJoin (commonResidual x.2 (ρ x.1).2) (rows ρ xs)) tail ↔ _
    rw [Common.rowJoin_le_iff,ih,List.forall_mem_cons]

theorem union_of_masked_port_rows_has_the_exact_shared_tail_constraint [DecidableEq α]
    (ρ : α → Computation) (xs : List (Entry α)) (tail : Row) :
    rowLe (rows ρ xs) tail ↔
      ∀ p ∈ xs.map Prod.fst, rowLe (ρ p).2 (rowJoin (allHandled (heads xs p)) tail) := by
  rw [whole_rows_are_bounded_iff_every_piece_is_bounded]
  constructor
  · intro every p seen
    apply (a_port_row_uses_the_intersection_of_its_capture_heads _ (seen_port_has_a_nonempty_mask_family xs p seen) _ _).mpr
    intro m kept
    exact every (p,m) ((mask_occurs_iff _ _ _).mp kept)
  · intro h x member
    obtain ⟨p,m⟩ := x
    have seen : p ∈ xs.map Prod.fst := List.mem_map.mpr ⟨(p,m),member,rfl⟩
    exact (a_port_row_uses_the_intersection_of_its_capture_heads _ (seen_port_has_a_nonempty_mask_family xs p seen) _ _).mp
      (h p seen) m ((mask_occurs_iff _ _ _).mpr member)

end Yulang.I146.C703.Masks
