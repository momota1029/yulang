import Yulang.GeneralDeclarativeI65I74G21BalancedPairCompleteness547

namespace Yulang.G21OriginalKind535.SharedPlace546

variable {A Key : Type} [DecidableEq Key]

theorem pairing_success_depends_on_the_written_multiset_not_the_order
    (key : A → Key) (left : A → Bool) (order : A → A → Option (A × A))
    (eligible : ∀ a b, (order a b).isSome = true ↔ key b = key a ∧ left b ≠ left a)
    (onlyPairs : ∀ a b a' b', order a b = some (a',b') →
      key b' = key a' ∧ left b' ≠ left a')
    (noLoss : ∀ a b a' b', order a b = some (a',b') → [a,b].Perm [a',b'])
    (xs ys : List A) (perm : xs.Perm ys) :
    (∃ a, gatherPairs order xs.length xs = some a) ↔
      ∃ a, gatherPairs order ys.length ys = some a := by
  have move {u v : List A} (p : u.Perm v) (h : ∃ a, gatherPairs order u.length u = some a) :
      ∃ a, gatherPairs order v.length v = some a := by
    obtain ⟨a,built⟩ := h
    have actual := a_successfully_paired_family_has_balanced_headers key left order onlyPairs noLoss u.length u a built
    apply a_balanced_finite_family_of_halves_can_be_paired_by_the_greedy_gatherer key left order eligible
      v.length v (Nat.le_refl _)
    intro k
    exact (a_permutation_does_not_change_any_signed_header_balance key left k p).symm.trans (actual k)
  exact ⟨move perm,move perm.symm⟩

def exampleHeader (a : Nat × Bool × Nat) : Nat := a.1
def exampleHalfRole (a : Nat × Bool × Nat) : Bool := a.2.1

def exampleHalfOrder (a b : Nat × Bool × Nat) : Option ((Nat × Bool × Nat) × (Nat × Bool × Nat)) :=
  if exampleHeader b = exampleHeader a ∧ exampleHalfRole b ≠ exampleHalfRole a then
    if exampleHalfRole a then some (a,b) else some (b,a)
  else none

theorem crossed_halves_can_be_paired_without_dropping_the_distinct_written_payloads :
    gatherPairs exampleHalfOrder 4
      [(1,false,22),(2,true,31),(1,true,21),(2,false,32)] =
      some [(1,true,21),(1,false,22),(2,true,31),(2,false,32)] := by decide

theorem total_half_counts_are_not_enough_if_the_headers_do_not_match :
    gatherPairs exampleHalfOrder 4
      [(1,true,21),(1,true,31),(1,false,22),(2,false,32)] = none := by decide

end Yulang.G21OriginalKind535.SharedPlace546
