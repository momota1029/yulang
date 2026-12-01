import Yulang.GeneralDeclarativeI65I74G21SupportedVisibleAnchorSubstitution544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open Core.PresenceGeneration (TyTerm)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

structure OriginalAnchorCoordinates544 where
  first : Nat
  second : Nat
  argument : Nat

def anchorEq544 (a : VisibleSourceAnchor544) : TyTerm Nat × TyTerm Nat := (.var a.1,a.2)

def readCheckedOriginalAnchorList544 (vs : List AuthoredNominal) :
    List OriginalAnchorCoordinates544 → Option (List VisibleSourceAnchor544)
  | [] => some []
  | p::ps => do
    let a ← readOriginalValueAnchor544 vs p.first p.second p.argument
    let rest ← readCheckedOriginalAnchorList544 vs ps
    pure (a::rest)

theorem every_checked_anchor_in_a_sequence_is_still_read_from_the_unmodified_original_roster544
    {vs : List AuthoredNominal} {coords : List OriginalAnchorCoordinates544}
    {anchors : List VisibleSourceAnchor544}
    (read : readCheckedOriginalAnchorList544 vs coords = some anchors) :
    ∀ a ∈ anchors, ∃ p ∈ coords, readOriginalValueAnchor544 vs p.first p.second p.argument = some a := by
  induction coords generalizing anchors with
  | nil => cases Option.some.inj read; intro _ no; cases no
  | cons p ps ih =>
    unfold readCheckedOriginalAnchorList544 at read
    obtain ⟨hd,h,rest⟩ := Option.bind_eq_some_iff.mp read
    obtain ⟨tl,t,done⟩ := Option.bind_eq_some_iff.mp rest
    cases Option.some.inj done
    intro a ha
    rcases List.mem_cons.mp ha with rfl|hm
    · exact ⟨p,List.Mem.head _,h⟩
    · obtain ⟨q,hq,ready⟩ := ih t _ hm
      exact ⟨q,List.Mem.tail _ hq,ready⟩

def rewriteAllOriginalAnchors544 (vs : List AuthoredNominal) :
    List VisibleSourceAnchor544 → List AuthoredNominal
  | [] => vs
  | a::as => rewriteAllOriginalAnchors544 (vs.map (rewriteAnchorVisible544 a.1 a.2)) as

theorem sequenced_original_anchor_substitutions_preserve_actual_view_agreement_under_just_their_kept_equations544
    (vs : List AuthoredNominal) (anchors : List VisibleSourceAnchor544) (m : AuthoredAssignment541)
    (ref : RetainedVisibleValuesHold544 m (anchors.map anchorEq544)) :
    AuthoredViewAgreement540 m (rewriteAllOriginalAnchors544 vs anchors) ↔ AuthoredViewAgreement540 m vs := by
  induction anchors generalizing vs with
  | nil => rfl
  | cons a as ih =>
    have head : sameActualAuthoredValue544 (.var a.1) a.2 m := ref _ (List.Mem.head _)
    have tail : RetainedVisibleValuesHold544 m (as.map anchorEq544) :=
      fun p h => ref p (List.Mem.tail _ h)
    exact (ih _ tail).trans
      (anchored_rewritten_view_agreement_matches_the_original_view_agreement_whenever_the_value_anchor_holds544
        a.1 a.2 m head vs)

def compileManyAnchoredOriginalVisible544 (vs : List AuthoredNominal)
    (coords : List OriginalAnchorCoordinates544) : Option MixedVisibleData544 := do
  let anchors ← readCheckedOriginalAnchorList544 vs coords
  let out ← compileFirstAnchorVisible544 (rewriteAllOriginalAnchors544 vs anchors)
  pure (out.1,anchors.map anchorEq544 ++ out.2)

theorem multi_anchor_compilation_is_exact_for_the_unmodified_original_view_list544
    {vs : List AuthoredNominal} {coords : List OriginalAnchorCoordinates544} {d : MixedVisibleData544}
    (ready : compileManyAnchoredOriginalVisible544 vs coords = some d) :
    (∀ m, MixedVisibleMeaning544 m d ↔ AuthoredViewAgreement540 m vs) ∧
    ∀ p ∈ d.2, visibleValueEqRowIndependent544 p := by
  unfold compileManyAnchoredOriginalVisible544 at ready
  obtain ⟨anchors,read,rest⟩ := Option.bind_eq_some_iff.mp ready
  obtain ⟨out,solve,done⟩ := Option.bind_eq_some_iff.mp rest
  cases Option.some.inj done
  have rc := first_anchor_visible_compilation_checks_every_original_pair_even_without_reading_every_pair544 solve
  have certificates := every_checked_anchor_in_a_sequence_is_still_read_from_the_unmodified_original_roster544 read
  refine ⟨fun m => ?_,?_⟩
  · constructor
    · rintro ⟨rows,values⟩
      have pre : RetainedVisibleValuesHold544 m (anchors.map anchorEq544) :=
        fun p h => values p (List.mem_append_left _ h)
      apply (sequenced_original_anchor_substitutions_preserve_actual_view_agreement_under_just_their_kept_equations544
        vs anchors m pre).mp
      exact (rc.1 m).mp ⟨rows,fun p h => values p (List.mem_append_right _ h)⟩
    · intro original
      have pre : RetainedVisibleValuesHold544 m (anchors.map anchorEq544) := by
        intro p h
        obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
        obtain ⟨_,_,w⟩ := certificates a ha
        exact an_original_visible_value_anchor_is_entailed_by_actual_same_place_values544 w m original
      have out := (rc.1 m).mpr
        ((sequenced_original_anchor_substitutions_preserve_actual_view_agreement_under_just_their_kept_equations544
          vs anchors m pre).mpr original)
      exact ⟨out.1,fun p h => (List.mem_append.mp h).elim (pre p) (out.2 p)⟩
  · intro p h
    rcases List.mem_append.mp h with h|h
    · obtain ⟨a,ha,rfl⟩ := List.mem_map.mp h
      obtain ⟨_,_,w⟩ := certificates a ha
      exact ⟨rfl,a_read_value_anchor_requires_no_written_row_variable544 w⟩
    · exact rc.2 p h

end Yulang.G21OriginalKind535
