import Yulang.GeneralDeclarativeI65I74G21VisiblePairCoverage547

namespace Yulang.G21OriginalKind535.SharedPlace546

theorem selected_partner_is_a_real_match_and_preserves_multiplicity
    {α : Type} (fits : α → Bool) (xs : List α) {got : α × List α}
    (read : firstPartner fits xs = some got) :
    fits got.1 = true ∧ xs.Perm (got.1 :: got.2) := by
  induction xs generalizing got with
  | nil => cases read
  | cons x xs ih =>
    by_cases h : fits x = true
    · have eq : (x,xs) = got := by simpa [firstPartner,h] using read
      cases eq
      exact ⟨h,List.Perm.refl _⟩
    · have mapped : (firstPartner fits xs).map (fun p => (p.1,x::p.2)) = some got := by
        simpa [firstPartner,h] using read
      obtain ⟨p,res,out⟩ := Option.map_eq_some_iff.mp mapped
      subst got
      obtain ⟨good,perm⟩ := ih res
      exact ⟨good,(perm.cons x).trans (List.Perm.swap _ _ _)⟩

theorem if_any_eligible_written_partner_exists_then_the_first_selection_succeeds
    {α : Type} (fits : α → Bool) (xs : List α)
    (available : ∃ a ∈ xs, fits a = true) : ∃ out, firstPartner fits xs = some out := by
  induction xs with
  | nil =>
    obtain ⟨a,h,_⟩ := available
    cases h
  | cons x xs ih =>
    by_cases hx : fits x = true
    · exact ⟨(x,xs),by simp [firstPartner,hx]⟩
    · obtain ⟨a,ha,matched⟩ := available
      rcases List.mem_cons.mp ha with rfl|old
      · exact False.elim (hx matched)
      · obtain ⟨out,hout⟩ := ih ⟨a,old,matched⟩
        exact ⟨(out.1,x::out.2),by simp [firstPartner,hx,hout]⟩

theorem reordering_eligible_pairs_preserves_original_entry_multiplicity
    {α : Type} (order : α → α → Option (α × α))
    (valid : ∀ a b a' b', order a b = some (a',b') → [a,b].Perm [a',b'])
    (n : Nat) (xs ys : List α) (built : gatherPairs order n xs = some ys) : xs.Perm ys := by
  induction n generalizing xs ys with
  | zero =>
    cases xs with
    | nil => cases Option.some.inj built; exact List.Perm.refl _
    | cons _ _ => cases built
  | succ n ih =>
    cases xs with
    | nil => cases Option.some.inj built; exact List.Perm.refl _
    | cons a as =>
      unfold gatherPairs at built
      obtain ⟨⟨b,rest⟩,pick,next⟩ := Option.bind_eq_some_iff.mp built
      obtain ⟨⟨a',b'⟩,orderOk,tail⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨more,builtRest,done⟩ := Option.bind_eq_some_iff.mp tail
      cases Option.some.inj done
      have h := (selected_partner_is_a_real_match_and_preserves_multiplicity _ _ pick).2.cons a
      have p := (valid a b a' b' orderOk).append (ih rest more builtRest)
      exact h.trans p

end Yulang.G21OriginalKind535.SharedPlace546
