import Yulang.GeneralDeclarativeI65I74SurfaceA2I119Replay622

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

/-- A path includes an actual first edge. A zero-length path is not
a return and is not a certificate even at an inspected root. -/
inductive NonemptyWalk (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | edge {a b} : (a,b) ∈ edges → NonemptyWalk edges a b
  | more {a b c} : (a,b) ∈ edges → NonemptyWalk edges b c → NonemptyWalk edges a c

theorem NonemptyWalk.begins {edges : List (Nat × Nat)} {a b : Nat}
    (p : NonemptyWalk edges a b) : ∃ u, (a,u) ∈ edges := by
  cases p with
  | edge h => exact ⟨_,h⟩
  | more h _ => exact ⟨_,h⟩

theorem singleton_edge_no_return {a b r : Nat} (unequal : a ≠ b) :
    ¬ NonemptyWalk [(a,b)] r r := by
  intro p
  cases p with
  | edge h =>
    have hh := List.mem_singleton.mp h
    exact unequal ((congrArg Prod.fst hh).symm.trans (congrArg Prod.snd hh))
  | more h tail =>
    have hh := List.mem_singleton.mp h
    obtain ⟨_,next⟩ := tail.begins
    have h₂ := List.mem_singleton.mp next
    exact unequal ((congrArg Prod.fst h₂).symm.trans (congrArg Prod.snd hh))

theorem bound_cannot_solve_as_equality (st : Assignment) (a b : Nat) :
    solveSingleGround st ⟨a,b,.lower⟩ = none ∧
    solveSingleGround st ⟨a,b,.upper⟩ = none := by
  simp [solveSingleGround]

theorem ordinary_ground_read_is_recomputed (st : Assignment) (a b : Nat)
    (v : I118.Ground) (has : known st a = some v) (empty : known st b = none) :
    ∃ after, solveSingleGround st ⟨a,b,.equal⟩ = some after ∧ known after b = some v := by
  refine ⟨(b,v)::st,?_,?_⟩
  · simp [solveSingleGround,has,empty]
  · simp [known]

theorem list_and_item_slots_differ (q : Nat) :
    SurfaceA1Goal570.receiverType q ≠ SurfaceA1Goal570.itemType q := by
  unfold SurfaceA1Goal570.receiverType SurfaceA1Goal570.itemType
  omega

theorem ground_scope_has_no_actual_positive_return (q r : Nat) :
    ¬ NonemptyWalk [(SurfaceA1Goal570.receiverType q,SurfaceA1Goal570.itemType q)] r r :=
  singleton_edge_no_return (list_and_item_slots_differ q)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
