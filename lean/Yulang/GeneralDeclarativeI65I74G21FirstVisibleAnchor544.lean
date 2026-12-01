import Yulang.GeneralDeclarativeI65I74G21MixedVisibleAgreement544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Seen)

def firstVisibleAnchor544 (vs : List AuthoredNominal) (a : AuthoredNominal) : Option AuthoredNominal :=
  vs.find? (fun b => decide (b.place = a.place))

theorem first_written_visible_anchor_belongs_to_the_actual_roster_and_has_the_same_place544
    {vs : List AuthoredNominal} {a b : AuthoredNominal}
    (found : firstVisibleAnchor544 vs a = some b) :
    b ∈ vs ∧ b.place = a.place := by
  exact ⟨List.mem_of_find?_eq_some found,
    of_decide_eq_true (List.find?_some (p := fun c : AuthoredNominal => decide (c.place = a.place)) found)⟩

theorem any_written_visible_occurrence_has_a_first_original_anchor544
    {vs : List AuthoredNominal} {a : AuthoredNominal} (listed : a ∈ vs) :
    ∃ b, firstVisibleAnchor544 vs a = some b := by
  cases h : firstVisibleAnchor544 vs a
  · exact False.elim ((List.find?_eq_none.mp h) a listed (by simp))
  · exact ⟨_,rfl⟩

def checkFirstVisibleAnchor544 (vs : List AuthoredNominal) (a : AuthoredNominal) :
    Option (CheckedMixedVisibleEq544 (fun m => Seen m (canonicalAuthoredViews540 m vs) a)) :=
  match h : firstVisibleAnchor544 vs a with
  | none => none
  | some b => do
    let p ← checkOriginalMixedVisiblePair544 b a
    pure (transportMixedVisibleEq544 (fun m => by
      rw [seeing_an_authored_view_is_exactly_storing_its_evaluated_value540]
      unfold canonicalAuthoredViews540
      change (firstVisibleAnchor544 vs a).map (authoredCanonicalValue540 m) = some (authoredCanonicalValue540 m a) ↔ _
      rw [h]
      simp only [Option.map_some,Option.some.injEq]
      exact (imp_iff_right (first_written_visible_anchor_belongs_to_the_actual_roster_and_has_the_same_place544 h).2).symm) p)

def readFirstAnchorVisible544 (vs : List AuthoredNominal) :
    Option (CheckedMixedVisibleEq544 (fun m => AuthoredViewAgreement540 m vs)) := do
  let checked ← checkAllOriginalMixedVisible544 (fun a m => Seen m (canonicalAuthoredViews540 m vs) a)
    (checkFirstVisibleAnchor544 vs) vs
  pure (transportMixedVisibleEq544 (fun m =>
    ⟨canonical_first_authored_reader_sees_every_view_when_same_place_pairs_agree540,
      an_actual_view_table_enforces_same_place_pair_agreement540 m vs (canonicalAuthoredViews540 m vs)⟩) checked)

def compileFirstAnchorVisible544 (vs : List AuthoredNominal) : Option MixedVisibleData544 :=
  (readFirstAnchorVisible544 vs).map (·.data)

theorem first_anchor_visible_compilation_checks_every_original_pair_even_without_reading_every_pair544
    {vs : List AuthoredNominal} {d : MixedVisibleData544}
    (found : compileFirstAnchorVisible544 vs = some d) :
    (∀ m, MixedVisibleMeaning544 m d ↔ AuthoredViewAgreement540 m vs) ∧
    (∀ p ∈ d.2, visibleValueEqRowIndependent544 p) := by
  obtain ⟨p,_,same⟩ := Option.map_eq_some_iff.mp found
  subst d
  exact ⟨fun m => (p.exact m).symm,p.retained⟩

end Yulang.G21OriginalKind535
