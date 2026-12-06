import AnchoredLift668

namespace Dots.I134.C668
open Yulang.Effects Dots.I134.C667

theorem operand_kernel_anchored_lift {I Fam Op Arg : Type} (enumeration : List I)
    (all : ∀ i, i ∈ enumeration) (reach : I → I → Prop)
    (refl : ∀ i, reach i i) (trans : ∀ i j k, reach i j → reach j k → reach i k)
    (fixed : I → Option (Row (OperationKey Fam Op Arg)))
    (display : I → Row (EffectKey Fam Arg)) :
    (∃ lift : I → Row (OperationKey Fam Op Arg),
      (∀ i j, reach i j → RowSubset (lift i) (lift j)) ∧
      Extends fixed lift ∧ Projects familyOccurrence display lift) ↔
    Flow reach display ∧ FixedOK familyOccurrence reach fixed display ∧
      SharedChoice familyOccurrence reach fixed display :=
  anchored_fiber_lift_exact enumeration all familyOccurrence reach refl trans fixed display

inductive Node where
  | source | left | right
  deriving DecidableEq, Repr

def forkReach (i j : Node) : Prop := (i = j ∨ i = .source)

instance (i j : Node) : Decidable (forkReach i j) := by unfold forkReach; infer_instance

theorem fork_refl (i : Node) : forkReach i i := Or.inl rfl

theorem fork_trans (i j k : Node) (a : forkReach i j) (b : forkReach j k) : forkReach i k := by
  rcases a with rfl|h
  · exact b
  · exact Or.inr h

def call (op : Nat) : Occurrence (OperationKey Nat Nat Nat) := ⟨⟨4,op,[7]⟩,[8,8]⟩

def displayed : Node → Row (EffectKey Nat Nat) := fun _ => [familyOccurrence (call 0)]

def anchored (shared : Bool) : Node → Option (Row (OperationKey Nat Nat Nat))
  | .source => none
  | .left => some [call 0]
  | .right => some (if shared then [call 1,call 0] else [call 1])

theorem call_projection_constant (a b : Nat) :
    familyOccurrence (call a) = familyOccurrence (call b) := rfl

theorem visible_fork_flows : Flow forkReach displayed := by
  intro i j _ a h
  exact h

theorem fixed_fork_compatible (common : Bool) :
    FixedOK familyOccurrence forkReach (anchored common) displayed := by
  constructor
  · intro i row fixed
    cases common <;> cases i <;> simp [anchored] at fixed
    all_goals subst row
    all_goals constructor <;> intro x hx
    all_goals simpa [displayed,show familyOccurrence (call 1) = familyOccurrence (call 0) from rfl] using hx
  · intro i j a b ij sa sb
    rcases ij with rfl|rfl
    · have e := Option.some.inj (sa.symm.trans sb)
      subst b
      exact fun _ x => x
    · simp [anchored] at sa

theorem no_common_operation_in_fork :
    ¬ SharedChoice familyOccurrence forkReach (anchored false) displayed := by
  intro h
  obtain ⟨w,key,both⟩ := h .source rfl (familyOccurrence (call 0)) (by simp [displayed])
  have l := List.mem_singleton.mp (both .left [call 0] (Or.inr rfl) rfl)
  have r := List.mem_singleton.mp (both .right [call 1] (Or.inr rfl) rfl)
  have result := congrArg (fun x => x.key.operation) (l.symm.trans r)
  contradiction

theorem each_sink_separately_has_a_representative :
    ∀ j row, forkReach .source j → anchored false j = some row →
      ∃ a ∈ row, familyOccurrence a = familyOccurrence (call 0) := by
  intro j row _ h
  cases j <;> simp [anchored] at h
  · subst row
    exact ⟨call 0,by simp,rfl⟩
  · subst row
    exact ⟨call 1,by simp,rfl⟩

theorem no_lift_even_despite_pairwise_coverage :
    ¬ ∃ lift, Flow forkReach lift ∧ Extends (anchored false) lift ∧
      Projects familyOccurrence displayed lift := by
  rintro ⟨lift,a,b,c⟩
  exact no_common_operation_in_fork (lift_necessities _ _ _ _ lift a b c).2.2

theorem adding_common_operation_repairs_fork :
    ∃ lift, Flow forkReach lift ∧ Extends (anchored true) lift ∧
      Projects familyOccurrence displayed lift := by
  apply lift_suffices [Node.source,Node.left,Node.right] (by intro i; cases i <;> simp)
       _ _ fork_refl fork_trans _ _ visible_fork_flows (fixed_fork_compatible true)
  intro i hx b hm
  cases i <;> simp [anchored,displayed] at hx hm
  subst b
  refine ⟨call 0,rfl,?_⟩
  intro j row _ eq
  cases j <;> simp [anchored] at eq
  all_goals subst row
  all_goals simp

#print axioms operand_kernel_anchored_lift
#print axioms call_projection_constant
#print axioms visible_fork_flows
#print axioms fixed_fork_compatible
#print axioms no_common_operation_in_fork
#print axioms each_sink_separately_has_a_representative
#print axioms no_lift_even_despite_pairwise_coverage
#print axioms adding_common_operation_repairs_fork

end Dots.I134.C668
