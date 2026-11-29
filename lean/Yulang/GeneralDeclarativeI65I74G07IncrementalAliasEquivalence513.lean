import Yulang.GeneralDeclarativeI65I74G07ExactRawAliasRepresentatives513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

inductive GeneratedAliasConnections513 (edges : List (Nat × Nat)) : Nat → Nat → Prop where
  | refl (a : Nat) : GeneratedAliasConnections513 edges a a
  | forward : (a,b) ∈ edges → GeneratedAliasConnections513 edges a b
  | backward : (b,a) ∈ edges → GeneratedAliasConnections513 edges a b
  | trans : GeneratedAliasConnections513 edges a b → GeneratedAliasConnections513 edges b c →
      GeneratedAliasConnections513 edges a c

def collapseAliasLabels513 (f : Nat → Nat) (a b n : Nat) : Nat :=
  if f n = f a then f b else f n

theorem merging_two_labels_connects_only_the_two_original_components513
    (f : Nat → Nat) (a b x y : Nat) :
    collapseAliasLabels513 f a b x = collapseAliasLabels513 f a b y ↔
      f x = f y ∨ (f x = f a ∧ f y = f b) ∨ (f x = f b ∧ f y = f a) := by
  by_cases xIn : f x = f a <;> by_cases yIn : f y = f a
  · simp [collapseAliasLabels513,xIn,yIn]
  · have rightAway : f a ≠ f y := Ne.symm yIn
    simp [collapseAliasLabels513,xIn,yIn,rightAway,eq_comm]
  · simp [collapseAliasLabels513,xIn,yIn]
  · simp [collapseAliasLabels513,xIn,yIn]

theorem one_literal_edge_extends_exactly_the_two_equivalence_classes513
    (edges : List (Nat × Nat)) (f : Nat → Nat)
    (before : ∀ x y, f x = f y ↔ GeneratedAliasConnections513 edges x y)
    (a b x y : Nat) :
    collapseAliasLabels513 f a b x = collapseAliasLabels513 f a b y ↔
      GeneratedAliasConnections513 ((a,b)::edges) x y := by
  rw [merging_two_labels_connects_only_the_two_original_components513]
  constructor
  · have lift {i j : Nat} (rel : GeneratedAliasConnections513 edges i j) :
        GeneratedAliasConnections513 ((a,b)::edges) i j := by
      induction rel with
      | refl k => exact .refl k
      | forward e => exact .forward (List.mem_cons_of_mem _ e)
      | backward e => exact .backward (List.mem_cons_of_mem _ e)
      | trans _ _ first last => exact .trans first last
    rintro (same|⟨xa,yb⟩|⟨xb,ya⟩)
    · exact lift ((before x y).mp same)
    · exact .trans (lift ((before x a).mp xa))
        (.trans (.forward List.mem_cons_self) (lift ((before b y).mp yb.symm)))
    · exact .trans (lift ((before x b).mp xb))
        (.trans (.backward List.mem_cons_self) (lift ((before a y).mp ya.symm)))
  · intro rel
    have step {i j : Nat} (rel : GeneratedAliasConnections513 ((a,b)::edges) i j) :
        collapseAliasLabels513 f a b i = collapseAliasLabels513 f a b j := by
      induction rel with
      | refl k => rfl
      | forward present =>
        rcases List.mem_cons.mp present with eq|prior
        · cases eq
          exact (merging_two_labels_connects_only_the_two_original_components513 ..).mpr
            (.inr (.inl ⟨rfl,rfl⟩))
        · exact (merging_two_labels_connects_only_the_two_original_components513 ..).mpr
            (.inl ((before ..).mpr (.forward prior)))
      | backward present =>
        rcases List.mem_cons.mp present with eq|prior
        · cases eq
          exact (merging_two_labels_connects_only_the_two_original_components513 ..).mpr
            (.inr (.inr ⟨rfl,rfl⟩))
        · exact (merging_two_labels_connects_only_the_two_original_components513 ..).mpr
            (.inl ((before ..).mpr (.backward prior)))
      | trans _ _ first last => exact first.trans last
    exact (merging_two_labels_connects_only_the_two_original_components513 ..).mp (step rel)

theorem no_written_alias_edges_generate_only_identity513 (i j : Nat) :
    GeneratedAliasConnections513 [] i j ↔ i = j := by
  constructor
  · intro q
    induction q with
    | refl _ => rfl
    | forward h => cases h
    | backward h => cases h
    | trans _ _ left right => exact left.trans right
  · rintro rfl
    exact .refl _

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
