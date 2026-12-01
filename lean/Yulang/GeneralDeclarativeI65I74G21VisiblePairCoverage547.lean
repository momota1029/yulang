import Yulang.GeneralDeclarativeI65I74G21VerifiedVisiblePairGatherer546

namespace Yulang.G21OriginalKind535.SharedPlace546

def adjacentPairsGood {α : Type} (good : α → α → Prop) : List α → Prop
  | [] => True
  | [_] => False
  | a::b::tail => good a b ∧ adjacentPairsGood good tail

theorem successful_gathering_contains_only_the_selected_eligible_adjacent_pairs
    {α : Type} (order : α → α → Option (α × α)) (good : α → α → Prop)
    (certifies : ∀ a b x y, order a b = some (x,y) → good x y)
    (n : Nat) (xs ys : List α) (done : gatherPairs order n xs = some ys) :
    adjacentPairsGood good ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases Option.some.inj done; trivial
    | cons _ _ => cases done
  | succ n ih =>
    cases xs with
    | nil => cases Option.some.inj done; trivial
    | cons a as =>
      unfold gatherPairs at done
      obtain ⟨⟨b,rest⟩,_,next⟩ := Option.bind_eq_some_iff.mp done
      obtain ⟨⟨x,y⟩,got,tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨more,hmore,end'⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj end'
      exact ⟨certifies a b x y got,ih rest more hmore⟩

end Yulang.G21OriginalKind535.SharedPlace546
