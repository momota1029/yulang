import Yulang.GeneralDeclarativeI65I74G21Goal550

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request)
open Yulang.G21OriginalKind535

theorem the_original_kind_receipt_is_unique_on_the_four_raw_ordinals
    {s : State} {q : Request} {w : OriginalKindWire} (a b : OriginalKindInput s q w) : a = b := by
  have decl := Option.some.inj (a.candidateAt.symm.trans b.candidateAt)
  have input := Option.some.inj (a.requestAt.symm.trans b.requestAt)
  have hl := Option.some.inj (a.lowerAt.symm.trans b.lowerAt)
  have hr := Option.some.inj (a.upperAt.symm.trans b.upperAt)
  have wp := Option.some.inj (a.headAt.symm.trans (by rw [decl]; exact b.headAt))
  cases a
  cases b
  cases decl; cases input; cases hl; cases hr; cases wp
  rfl

theorem every_independent_original_kind_receipt_is_read_by_the_original_reader
    {s : State} {q : Request} {w : OriginalKindWire} (a : OriginalKindInput s q w) :
    readOriginalKindInput s q w = some a := by
  have existsData : ∃ b, readOriginalKindInput s q w = some b := by
    unfold readOriginalKindInput
    split
    next d cap l r hd hi hl hr =>
      have dEq := Option.some.inj (hd.symm.trans a.candidateAt)
      have capEq := Option.some.inj (hi.symm.trans a.requestAt)
      have lEq := Option.some.inj (hl.symm.trans a.lowerAt)
      have rEq := Option.some.inj (hr.symm.trans a.upperAt)
      subst d; subst cap; subst l; subst r
      split
      next written hw =>
        split
        next correct => exact ⟨_,rfl⟩
        next bad => exact False.elim (bad ⟨a.lowerSlot,a.upperSlot,a.lowerIssuer,a.upperIssuer⟩)
      next absent => rw [a.headAt] at absent; cases absent
    next notFull =>
      exact False.elim (notFull a.decl a.input a.left a.right a.candidateAt a.requestAt a.lowerAt a.upperAt)
  obtain ⟨b,got⟩ := existsData
  exact got.trans (congrArg some (the_original_kind_receipt_is_unique_on_the_four_raw_ordinals b a))

end Yulang.I107FixedGoals550
