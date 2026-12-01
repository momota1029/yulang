import Yulang.GeneralDeclarativeI65I74G07IncrementalC415Packet513

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open OpenTail414.FiniteClosure496 (Graph Contained Walk run run_exact)

def DirectedTransitive513 (g : Graph) : Prop :=
  ∀ a b c, g a b = true → g b c = true → g a c = true

def sameDirectedClass513 (g : Graph) (a b : Nat) : Bool :=
  (a == b) || (g a b && g b a)

theorem same_directed_class_is_equality_or_two_nonempty_walks513
    (g : Graph) (a b : Nat) :
    sameDirectedClass513 g a b = true ↔ a = b ∨ (g a b = true ∧ g b a = true) := by
  simp [sameDirectedClass513]

theorem finite_nonempty_directed_closure_is_transitive513
    (pool : List Nat) (g : Graph) (support : Contained g pool) :
    DirectedTransitive513 (run pool g) := by
  intro a b c first last
  exact (run_exact support a c).mpr
    (.along ((run_exact support a b).mp first) ((run_exact support b c).mp last))

theorem finite_nonempty_directed_closure_retains_both_actual_endpoints513
    (pool : List Nat) (g : Graph) (support : Contained g pool) :
    Contained (run pool g) pool := by
  have supported : ∀ {a b}, Walk g a b → a ∈ pool ∧ b ∈ pool := by
    intro a b walk
    induction walk with
    | step hit => exact support _ _ hit
    | along _ _ first last => exact ⟨first.1,last.2⟩
  exact fun a b yes => supported ((run_exact support a b).mp yes)

theorem replacing_both_names_by_their_directed_classes_keeps_nonempty_reachability513
    (g : Graph) (compose : DirectedTransitive513 g) {a a' b b' : Nat}
    (first : sameDirectedClass513 g a a' = true) (last : sameDirectedClass513 g b b' = true) :
    g a b = g a' b' := by
  have left (c : Nat) : g a c = g a' c := by
    rcases (same_directed_class_is_equality_or_two_nonempty_walks513 g a a').mp first with equal|twoWays
    · rw [equal]
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => compose a' a c twoWays.2 h,fun h => compose a a' c twoWays.1 h⟩
  have right (c : Nat) : g c b = g c b' := by
    rcases (same_directed_class_is_equality_or_two_nonempty_walks513 g b b').mp last with equal|twoWays
    · rw [equal]
    · apply Bool.eq_iff_iff.mpr
      exact ⟨fun h => compose c b b' h twoWays.1,fun h => compose c b' b h twoWays.2⟩
  exact (left b).trans (right a')

theorem distinct_directed_class_members_have_real_diagonal_reachability513
    (g : Graph) (compose : DirectedTransitive513 g) {a b : Nat} (ne : a ≠ b)
    (related : sameDirectedClass513 g a b = true) : g a a = true ∧ g b b = true := by
  have ⟨first,last⟩ := ((same_directed_class_is_equality_or_two_nonempty_walks513 g a b).mp related).resolve_left ne
  exact ⟨compose a b a first last,compose b a b last first⟩

theorem singleton_class_need_not_have_nonempty_diagonal_reachability513 :
    sameDirectedClass513 (fun _ _ => false) 0 0 = true ∧
      (fun (_ _ : Nat) => false) 0 0 = false := by decide +kernel

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
