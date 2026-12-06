import Yulang.I137C662Observer

namespace RootOrdinal663

open I137Observer662

/-- The production walk iterates SyntaxElements, but its direct-root
ordinal counter advances only when it sees a child node. Keeping
element positions as a second number avoids accidental reindexing. -/
inductive Element (α : Type) where
  | token (text : List UInt8)
  | node (data : α)
  deriving Repr

def ordered {α : Type} : Nat → Nat → List (Element α) → List (Nat × Nat × α)
  | _, _, [] => []
  | index, rootOrd, .token _ :: rest => ordered (index+1) rootOrd rest
  | index, rootOrd, .node info :: rest =>
    (index,rootOrd,info) :: ordered (index+1) (rootOrd+1) rest

def asNode {α : Type} : Element α → Option α
  | .token _ => none
  | .node a => some a

def nodesNumbered {α : Type} (start : Nat) (xs : List α) : List (Nat × α) :=
  (List.range' start xs.length).zip xs

theorem walk_ordinals_are_node_only {α : Type} (xs : List (Element α)) (i n : Nat) :
    (ordered i n xs).map Prod.snd = nodesNumbered n (xs.filterMap asNode) := by
  induction xs generalizing i n with
  | nil => rfl
  | cons x xs ih => cases x <;> simp [ordered,List.filterMap_cons,asNode,ih,nodesNumbered,List.range'_succ]

private theorem all_root_lower_bound {α : Type} (xs : List (Element α)) (i n : Nat) :
    ∀ w ∈ ordered i n xs, n ≤ w.2.1 := by
  induction xs generalizing i n with
  | nil => simp [ordered]
  | cons x xs ih =>
    cases x with
    | token t => exact ih (i+1) n
    | node v =>
      intro w hw
      simp only [ordered,List.mem_cons] at hw
      rcases hw with rfl | hw
      · exact Nat.le_refl _
      · exact Nat.le_trans (Nat.le_succ _) (ih _ _ _ hw)

theorem same_root_ord_same_element {α : Type} (xs : List (Element α)) (i n : Nat)
    {x y : Nat × Nat × α} (hx : x ∈ ordered i n xs) (hy : y ∈ ordered i n xs)
    (h : x.2.1 = y.2.1) : x = y := by
  induction xs generalizing i n with
  | nil => simp [ordered] at hx
  | cons el es ih =>
    cases el with
    | token t => exact ih (i+1) n hx hy
    | node v =>
      simp only [ordered,List.mem_cons] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · rfl
      · have low := all_root_lower_bound es (i+1) (n+1) y hy
        simp at h
        omega
      · have low := all_root_lower_bound es (i+1) (n+1) x hx
        simp at h
        omega
      · exact ih _ _ hx hy

/-- Prefix trivia changes the element index but not the child ordinal. -/
theorem prepend_tokens_preserves_root_ord {α : Type} (triv : List (List UInt8))
    (xs : List (Element α)) (i n : Nat) :
    ordered i n (triv.map Element.token ++ xs) = ordered (i+triv.length) n xs := by
  induction triv generalizing i with
  | nil => simp
  | cons t ts ih => simpa [ordered,Nat.add_assoc,Nat.add_comm 1] using ih (i+1)

/-- Half-open positive ranges are disjoint at an abutting boundary.
A zero-width Missing has to be tested separately. -/
theorem touching_terminal_right_boundary (w : Span) (h : w.lo ≤ w.hi) :
    PhysicalTouch w ⟨w.hi,w.hi⟩ ∧ ¬ PhysicalTouch w ⟨w.hi,w.hi+1⟩ := by
  refine ⟨Or.inl ⟨rfl,h,Nat.le_refl _⟩,?_⟩
  simp [PhysicalTouch]

theorem unknown_owner_relevant_iff (window extent : Span) (n : Nat) :
    Interferes window n ⟨none,extent⟩ ↔ PhysicalTouch window extent := by
  simp [Interferes]

theorem missing_must_not_be_filtered_by_owner_only :
    let w : Span := ⟨100,150⟩
    let r : Recovery := ⟨none,⟨150,150⟩⟩
    (r.origin != some 63) = true ∧ recoverySafe (some [r]) w 63 = false := by decide +kernel

end RootOrdinal663

#print axioms RootOrdinal663.walk_ordinals_are_node_only
#print axioms RootOrdinal663.same_root_ord_same_element
#print axioms RootOrdinal663.prepend_tokens_preserves_root_ord
#print axioms RootOrdinal663.touching_terminal_right_boundary
#print axioms RootOrdinal663.unknown_owner_relevant_iff
#print axioms RootOrdinal663.missing_must_not_be_filtered_by_owner_only
