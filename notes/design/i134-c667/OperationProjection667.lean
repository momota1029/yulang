import Yulang.Effects

namespace Dots.I134.C667
open Yulang.Effects

def familyOccurrence (o : Occurrence (OperationKey Family Op Argument)) :
    Occurrence (EffectKey Family Argument) := ⟨o.key.toEffectKey,o.barriers⟩

def familyRow (r : Row (OperationKey Family Op Argument)) : Row (EffectKey Family Argument) :=
  r.map familyOccurrence

theorem exact_projection_equal {a b : Occurrence (OperationKey Family Op Argument)} :
    familyOccurrence a = familyOccurrence b ↔
      a.key.family = b.key.family ∧ a.key.arguments = b.key.arguments ∧ a.barriers = b.barriers := by
  cases a with
  | mk a as =>
    cases b with
    | mk b bs =>
      cases a; cases b
      simp [familyOccurrence,OperationKey.toEffectKey,and_assoc]

theorem equality_of_occurrences_from_operation
    {a b : Occurrence (OperationKey Family Op Argument)} (proj : familyOccurrence a = familyOccurrence b)
    (op : a.key.operation = b.key.operation) : a = b := by
  have parts := exact_projection_equal.mp proj
  cases a with
  | mk ak ast =>
    cases b with
    | mk bk bst =>
      cases ak; cases bk
      simp_all

theorem projected_subset_iff_local_cover (left right : Row (OperationKey Family Op Argument)) :
    RowSubset (familyRow left) (familyRow right) ↔
      ∀ a ∈ left, ∃ b ∈ right,
        a.key.family = b.key.family ∧ a.key.arguments = b.key.arguments ∧ a.barriers = b.barriers := by
  constructor
  · intro h x has
    obtain ⟨y,belongs,eq⟩ := List.mem_map.mp (h _ (List.mem_map.mpr ⟨x,has,rfl⟩))
    exact ⟨y,belongs,exact_projection_equal.mp eq.symm⟩
  · intro h x has
    obtain ⟨old,hx,rfl⟩ := List.mem_map.mp has
    obtain ⟨y,hy,e⟩ := h old hx
    exact List.mem_map.mpr ⟨y,hy,(exact_projection_equal.mpr e).symm⟩

/-- To reflect inclusion at the operation level, it suffices to retain one
operation identity per exact family/arguments/barrier key across the left
and right input rows. This is a shape hypothesis, not a Yulang policy. -/
def CrossSeparated (left right : Row (OperationKey Family Op Argument)) : Prop :=
  ∀ a ∈ left, ∀ b ∈ right, familyOccurrence a = familyOccurrence b → a.key.operation = b.key.operation

theorem exact_reflects_under_local_separation (left right : Row (OperationKey Family Op Argument))
    (sep : CrossSeparated left right) :
    RowSubset (familyRow left) (familyRow right) ↔ RowSubset left right := by
  rw [projected_subset_iff_local_cover]
  constructor
  · intro h a ha
    obtain ⟨b,hb,key⟩ := h a ha
    have proj := exact_projection_equal.mpr key
    have eq := equality_of_occurrences_from_operation proj (sep a ha b hb proj)
    simpa [eq] using hb
  · intro g a ha
    exact ⟨a,g a ha,rfl,rfl,rfl⟩

theorem singletons_disagree_when_operation_identity_is_lost
    (a b : Occurrence (OperationKey Family Op Argument))
    (same : familyOccurrence a = familyOccurrence b)
    (notSame : a.key.operation ≠ b.key.operation) :
    RowSubset (familyRow [a]) (familyRow [b]) ∧ ¬ RowSubset [a] [b] := by
  constructor
  · apply (projected_subset_iff_local_cover _ _).mpr
    intro o h
    simp at h
    subst o
    exact ⟨b,by simp,exact_projection_equal.mp same⟩
  · intro h
    have mem := h a (by simp)
    have eq : a = b := List.mem_singleton.mp mem
    exact notSame (congrArg (fun x => x.key.operation) eq)

theorem no_reflection_problem_for_uniform_chosen_operation
    (left right : Row (OperationKey Family Op Argument))
    (chosen : EffectKey Family Argument → Op)
    (uniformL : ∀ a ∈ left, a.key.operation = chosen (familyOccurrence a).key)
    (uniformR : ∀ a ∈ right, a.key.operation = chosen (familyOccurrence a).key) :
    RowSubset (familyRow left) (familyRow right) ↔ RowSubset left right := by
  apply exact_reflects_under_local_separation
  intro a ma b mb h
  rw [uniformL a ma,uniformR b mb,h]

#print axioms exact_projection_equal
#print axioms equality_of_occurrences_from_operation
#print axioms projected_subset_iff_local_cover
#print axioms exact_reflects_under_local_separation
#print axioms singletons_disagree_when_operation_identity_is_lost
#print axioms no_reflection_problem_for_uniform_chosen_operation

end Dots.I134.C667
