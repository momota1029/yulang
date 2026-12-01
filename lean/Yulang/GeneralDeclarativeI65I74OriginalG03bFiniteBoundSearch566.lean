import Yulang.GeneralDeclarativeI65I74OriginalG03bFiniteWitnessClosure566

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566

def searchNodes (g : FreshAfterGraph565) (root : Nat) : List Nat :=
  (root :: g.edges.flatMap (fun e => [e.src,e.dst])).eraseDups

theorem root_searchNodes (g : FreshAfterGraph565) (root : Nat) : root ∈ searchNodes g root := by
  simp [searchNodes]

theorem edge_ends_in_searchNodes (g : FreshAfterGraph565) (root : Nat) {i : Nat} {e : RawEdge565}
    (atSlot : g.edges[i]? = some e) :
    e.src ∈ searchNodes g root ∧ e.dst ∈ searchNodes g root := by
  have seen := List.mem_of_getElem? atSlot
  simp only [searchNodes,List.mem_eraseDups,List.mem_cons,List.mem_flatMap]
  exact ⟨Or.inr ⟨e,seen,by simp⟩,Or.inr ⟨e,seen,by simp⟩⟩

def firstIndex (g : FreshAfterGraph565) (test : Nat → Bool) : Option Nat :=
  (List.range g.edges.length).find? test

theorem firstIndex_sound (g : FreshAfterGraph565) (test : Nat → Bool) {i : Nat}
    (ok : firstIndex g test = some i) : test i = true :=
  List.find?_some ok

theorem firstIndex_complete (g : FreshAfterGraph565) (test : Nat → Bool)
    {i : Nat} (range : i < g.edges.length) (accept : test i = true) :
    ∃ j, firstIndex g test = some j := by
  cases seen : firstIndex g test with
  | some j => exact ⟨j,rfl⟩
  | none =>
    have no := List.find?_eq_none.mp seen i (List.mem_range.mpr range)
    simp [accept] at no

def BoundLeaf (g : FreshAfterGraph565) (a b : Nat) : Prop :=
  a = b ∨ ∃ i : Nat, ListedBoundWalk565 g a b [i]

def boundSeed (g : FreshAfterGraph565) (a b : Nat) : Option (List Nat) :=
  if a = b then some [] else
    (firstIndex g (fun i => decide (readBoundEnd566 g a [i] = some b))).map (fun i => [i])

theorem boundSeed_sound (g : FreshAfterGraph565) (a b : Nat) (wire : List Nat)
    (seen : boundSeed g a b = some wire) : ListedBoundWalk565 g a b wire := by
  unfold boundSeed at seen
  split at seen
  · rename_i eq
    subst b
    have empty := Option.some.inj seen
    subst wire
    exact .nil a
  · obtain ⟨i,atSlot,rfl⟩ := Option.map_eq_some_iff.mp seen
    exact (readBoundEnd566_exact _ _ _ _).mp (of_decide_eq_true (firstIndex_sound _ _ atSlot))

theorem boundSeed_complete (g : FreshAfterGraph565) (a b : Nat)
    (h : BoundLeaf g a b) : ∃ wire, boundSeed g a b = some wire := by
  by_cases eq : a = b
  · exact ⟨[],by simp [boundSeed,eq]⟩
  · rcases h with bad | ⟨i,w⟩
    · exact (eq bad).elim
    · have range : i < g.edges.length := by
        cases w with
        | cons atSlot _ _ => exact (List.getElem?_eq_some_iff.mp atSlot).choose
      have accept := decide_eq_true ((readBoundEnd566_exact _ _ _ _).mpr w)
      obtain ⟨j,seen⟩ := firstIndex_complete g (fun j => decide (readBoundEnd566 g a [j] = some b)) range accept
      exact ⟨[j],by simp [boundSeed,eq,seen]⟩

theorem boundEnd_in_nodes (g : FreshAfterGraph565) (root : Nat) {a b : Nat} {wire : List Nat}
    (start : a ∈ searchNodes g root) (path : ListedBoundWalk565 g a b wire) :
    b ∈ searchNodes g root := by
  induction path with
  | nil => exact start
  | cons atSlot _ _ ih =>
    exact ih (edge_ends_in_searchNodes g root atSlot).2

theorem bound_through_searchNodes (g : FreshAfterGraph565) (root : Nat) {a b : Nat} {wire : List Nat}
    (path : ListedBoundWalk565 g a b wire) :
    Through (BoundLeaf g) (searchNodes g root) a b := by
  induction path with
  | nil => exact .base (Or.inl rfl)
  | @cons i a mid b mark rest atSlot ok _ ih =>
    refine .join (edge_ends_in_searchNodes g root atSlot).2
      (.base (Or.inr ⟨i,.cons atSlot ok (.nil mid)⟩)) ih

def planBounds (g : FreshAfterGraph565) (root : Nat) : WitnessLookup Nat Nat :=
  let nodes := searchNodes g root
  tabled nodes (boundSeed g) nodes

theorem planBounds_sound (g : FreshAfterGraph565) (root a b : Nat)
    (left : a ∈ searchNodes g root) (right : b ∈ searchNodes g root)
    {wire : List Nat} (seen : planBounds g root a b = some wire) :
    ListedBoundWalk565 g a b wire := by
  rw [planBounds,tabled_correct _ _ _ (fun _ h => h) _ _ left right] at seen
  exact formulas_sound (valid := ListedBoundWalk565 g) (fun u v => boundWalk_cat566 u v)
    (boundSeed_sound g) _ _ _ _ seen

theorem planBounds_complete (g : FreshAfterGraph565) (root a b : Nat)
    (left : a ∈ searchNodes g root) (right : b ∈ searchNodes g root)
    {wire : List Nat} (path : ListedBoundWalk565 g a b wire) :
    ∃ u, planBounds g root a b = some u := by
  rw [planBounds,tabled_correct _ _ _ (fun _ h => h) _ _ left right]
  exact formulas_complete (boundSeed_complete g) _ _ _ (bound_through_searchNodes g root path)

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565.FiniteWitness566
