import Yulang.GeneralDeclarativeI65I74SurfaceS1Goal573

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
namespace Canonical573

private theorem ordered_lists_unique {α : Type} {r : α → α → Prop}
    (asym : ∀ a b, r a b → r b a → False) {l m : List α}
    (hl : l.Pairwise r) (hm : m.Pairwise r)
    (members : ∀ a, a ∈ l ↔ a ∈ m) : l = m := by
  have ne : ∀ {a b}, r a b → a ≠ b := by
    intro a b ab eq
    subst b
    exact asym a a ab ab
  have p := (List.perm_ext_iff_of_nodup (hl.imp ne) (hm.imp ne)).2 members
  exact p.eq_of_pairwise
    (fun a b _ _ ab ba => (asym a b ab ba).elim) hl hm

theorem children_unique {f q c t u} (ht : ExactTape f q c t) (hu : ExactTape f q c u) :
    t.children = u.children :=
  ordered_lists_unique (fun _ _ xy yx => Nat.lt_asymm xy yx)
    ht.childOrder hu.childOrder (fun a => (ht.childrenExact a).trans (hu.childrenExact a).symm)

theorem links_unique {f q c t u} (ht : ExactTape f q c t) (hu : ExactTape f q c u) :
    t.links = u.links := by
  refine ordered_lists_unique ?_ ht.linkOrder hu.linkOrder ?_
  · intro a b ab ba
    unfold Link.before at ab ba
    rcases ab with h | ⟨h,h'⟩ <;> rcases ba with k | ⟨k,k'⟩ <;> omega
  · intro a
    exact (ht.allLinks a).trans (hu.allLinks a).symm

theorem top_unique {f q c t u} (ht : ExactTape f q c t) (hu : ExactTape f q c u) :
    t.top = u.top := by
  apply List.ext_getElem?
  intro i
  cases hi : t.top[i]? with
  | some a =>
    exact ((hu.topExact i a).2 ((ht.topExact i a).1 hi)).symm
  | none =>
    cases hj : u.top[i]? with
    | none => rfl
    | some a => rw [(ht.topExact i a).2 ((hu.topExact i a).1 hj)] at hi; contradiction

theorem gaps_unique {f q c t u} (ht : ExactTape f q c t) (hu : ExactTape f q c u) :
    t.gaps = u.gaps := by
  have eqLen := ht.sourceLength.trans hu.sourceLength.symm
  have eqTop := top_unique ht hu
  apply List.ext_getElem?
  intro i
  by_cases h : i ≤ f.statements.length
  · rw [(ht.gapsExact i h).1,(hu.gapsExact i h).1]
    simp only [Tape.gapSpan, eqLen, eqTop]
  · have ht' : t.gaps.length ≤ i := by rw [ht.gapCount]; omega
    have hu' : u.gaps.length ≤ i := by rw [hu.gapCount]; omega
    rw [List.getElem?_eq_none ht',List.getElem?_eq_none hu']

/-- Exactness, if achieved, determines every component of the tape.
No emitter or closure condition is assumed. -/
theorem exact_tape_unique {f q c t u} (ht : ExactTape f q c t) (hu : ExactTape f q c u) :
    t = u := by
  have b := ht.sourceLength.trans hu.sourceLength.symm
  have p := top_unique ht hu
  have x := children_unique ht hu
  have r := ht.allRegistry.trans hu.allRegistry.symm
  have k := links_unique ht hu
  have g := gaps_unique ht hu
  have o := ht.actualCall.1.trans hu.actualCall.1.symm
  cases t; cases u; congr

end Canonical573
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1
