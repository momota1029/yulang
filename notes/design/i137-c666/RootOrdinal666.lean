import OccurrenceCoordinates666

namespace Dots.I137.C666.RootOrdinal

/-- A True element is a direct node; a False element is a raw token. Other
fields, ranges and parser semantic owners are not computed by this projection. -/
def rawToNode : List Bool → Nat → Option Nat
  | [], _ => none
  | b::_, 0 => if b then some 0 else none
  | b::bs, k+1 => (rawToNode bs k).map (fun i => i + (if b then 1 else 0))

def nodeToRaw : List Bool → Nat → Option Nat
  | [], _ => none
  | false::bs, k => (nodeToRaw bs k).map Nat.succ
  | true::_, 0 => some 0
  | true::bs, k+1 => (nodeToRaw bs k).map Nat.succ

def nodeCount (xs : List Bool) : Nat := (xs.filter id).length

theorem inverse_rank (xs : List Bool) (raw rank : Nat) :
    rawToNode xs raw = some rank ↔ nodeToRaw xs rank = some raw := by
  induction xs generalizing raw rank with
  | nil => simp [rawToNode,nodeToRaw]
  | cons b bs ih =>
    cases b <;> cases raw <;> cases rank
    all_goals simp [rawToNode,nodeToRaw,ih]
    all_goals rename_i h
    all_goals cases e : rawToNode bs h <;> simp [e]

theorem raw_tag_and_prefix_count (xs : List Bool) (raw rank : Nat) :
    rawToNode xs raw = some rank ↔ xs[raw]? = some true ∧
      rank = nodeCount (xs.take raw) := by
  induction xs generalizing raw rank with
  | nil => simp [rawToNode]
  | cons b bs ih =>
    cases b <;> cases raw with
    | zero => simp [rawToNode,nodeCount,eq_comm]
    | succ raw =>
      cases e : rawToNode bs raw with
      | none =>
        have no : bs[raw]? ≠ some true := by
          intro yes
          have got := (ih raw (nodeCount (bs.take raw))).mpr ⟨yes,rfl⟩
          simp [e] at got
        simp [rawToNode,e,no]
      | some n =>
        have base := (ih raw n).mp e
        simp [rawToNode,e,nodeCount,base.1,base.2,eq_comm]

theorem selected_rank_bound (xs : List Bool) (raw rank : Nat)
    (got : rawToNode xs raw = some rank) : rank < nodeCount xs := by
  induction xs generalizing raw rank with
  | nil => simp [rawToNode] at got
  | cons b bs ih =>
    cases b with
    | false =>
      cases raw with
      | zero => simp [rawToNode] at got
      | succ raw =>
        have h : rawToNode bs raw = some rank := by simpa [rawToNode] using got
        simpa [nodeCount] using ih raw rank h
    | true =>
      cases raw with
      | zero =>
        have h : rank = 0 := by simpa [rawToNode,eq_comm] using got
        simp [nodeCount,h]
      | succ raw =>
        cases e : rawToNode bs raw with
        | none => simp [rawToNode,e] at got
        | some n =>
          have h : rank = n+1 := by simpa [rawToNode,e,eq_comm] using got
          simpa [nodeCount,h] using ih raw n e

theorem prefix_tokens_change_raw_not_rank (pre xs : List Bool) (allToken : ∀ b ∈ pre, b = false)
    (raw : Nat) : rawToNode (pre++xs) (pre.length+raw) = rawToNode xs raw := by
  induction pre with
  | nil => simp
  | cons b bs ih =>
    have eq := allToken b (by simp)
    subst b
    have ht : ∀ b ∈ bs, b = false := fun b m => allToken b (by simp [m])
    simp only [List.cons_append,List.length_cons]
    have e : bs.length+1+raw = (bs.length+raw)+1 := by omega
    rw [e]
    simp [rawToNode,ih ht]

theorem raw_coordinate_and_direct_ordinal_not_interchangeable :
    rawToNode [false,true] 1 = some 0 ∧ rawToNode [false,true] 0 = none := by decide

/-- Compare two supplied observations within the same raw root, not across
different trees that can happen to use the same ordinal. -/
theorem no_distinct_direct_child_with_same_rank (xs : List Bool) (raw other rank : Nat)
    (a : rawToNode xs raw = some rank) (b : rawToNode xs other = some rank) :
    raw = other := by
  have p := (inverse_rank xs raw rank).mp a
  have q := (inverse_rank xs other rank).mp b
  exact Option.some.inj (p.symm.trans q)

theorem nodes_le_raw_length (xs : List Bool) : nodeCount xs ≤ xs.length := by
  induction xs with
  | nil => simp [nodeCount]
  | cons b bs ih =>
    cases b with
    | true => simpa [nodeCount] using ih
    | false =>
      have h := Nat.le.step ih
      simpa [nodeCount] using h

theorem raw_selected_in_bounds (xs : List Bool) (raw rank : Nat)
    (h : rawToNode xs raw = some rank) : raw < xs.length := by
  have got := ((raw_tag_and_prefix_count xs raw rank).mp h).1
  exact (List.getElem?_eq_some_iff.mp got).1

/-- A bounded raw catalogue is sufficient for both the source's direct-root
rank reservation and exact conversion of the chosen raw index. Record
ordinal budgets and identities of distinct parse trees are still separate. -/
theorem bounded_root_gives_both_coordinates (xs : List Bool) (raw rank : Nat)
    (cap : xs.length < Coordinate.u32Modulus)
    (h : rawToNode xs raw = some rank) :
    Coordinate.reserveOrdinal rank = some (rank+1) ∧ Coordinate.checkedChild raw = some raw := by
  have rankLt := selected_rank_bound xs raw rank h
  have nodeLe := nodes_le_raw_length xs
  have h1 : rank+1 < Coordinate.u32Modulus := by omega
  have h2 : raw < Coordinate.u32Modulus := Nat.lt_trans (raw_selected_in_bounds xs raw rank h) cap
  exact ⟨by simp [Coordinate.reserveOrdinal,h1], by simp [Coordinate.checkedChild,h2]⟩

#print axioms inverse_rank
#print axioms raw_tag_and_prefix_count
#print axioms selected_rank_bound
#print axioms prefix_tokens_change_raw_not_rank
#print axioms raw_coordinate_and_direct_ordinal_not_interchangeable
#print axioms no_distinct_direct_child_with_same_rank
#print axioms nodes_le_raw_length
#print axioms raw_selected_in_bounds
#print axioms bounded_root_gives_both_coordinates

end Dots.I137.C666.RootOrdinal
