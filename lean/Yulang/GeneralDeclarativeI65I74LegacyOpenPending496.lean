import Yulang.GeneralDeclarativeI65I74OriginalWhereMeaning496
import Yulang.GeneralDeclarativeI65I74OpenTailIsolation414

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open GeneralDeclarativeOrigins321 (restriction backed_iff)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag alias_mono knows_row)
open RetainedFull445 (FullProblem)

def pointWhereSpan496 {s q} (a : OpenInput s q) (i : Nat) : RawWhereSpan494 :=
  ⟨point a.root,a.label,point a.field,point a.tail,point i⟩

theorem exact_legacy_point_is_a_general_where_span496 {p : Checker408.Problem}
    (a : OpenInput p.state p.root) (i : Nat)
    (written : p.state.core.origins[i]? = some a.origin) :
    OriginalWhereSpan496 p (pointWhereSpan496 a i) := by
  refine ⟨a.args,a.noOutputs,⟨.refl _, .refl _⟩,⟨.refl _,.refl _⟩,?_⟩
  have recordPresent : openRow a.root a.label a.field a.tail ∈
      p.state.core.current.ordinary.equations := by rw [a.exactRows]; exact List.mem_cons_self
  have intPresent : intRow a.field ∈ p.state.core.current.ordinary.equations := by
    rw [a.exactRows]; exact List.mem_cons_of_mem _ List.mem_cons_self
  intro mode
  cases mode <;> exact ⟨⟨a.origin,written,a.originSlot,a.literal⟩,recordPresent,intPresent⟩

theorem every_old_exact_open_tail_is_unknown_under_any_attached_table496
    {p : Checker408.Problem} (a : OpenInput p.state p.root) {t : Table}
    (att : Attached p.state.core.current.ordinary t) :
    ∀ tag, ¬ Knows (restriction (support att)) a.tail tag := by
  intro tag
  rintro ⟨eq,present,link,_⟩
  have includeRows : (restriction (support att)).equations ⊆
      p.state.core.current.ordinary.equations := by
    intro row used
    obtain ⟨origin,actual,_⟩ := (backed_iff _ _).mp used
    exact (support att).ordinary actual
  have onRaw := alias_mono (s := restriction (support att))
    (t := p.state.core.current.ordinary) rfl includeRows link
  exact no_aliased_row_for_actual_tail414 a onRaw eq (includeRows present) rfl

theorem old_exact_open_field_has_no_other_scalar_tag496 {p : Checker408.Problem}
    (a : OpenInput p.state p.root) {t : Table} (att : Attached p.state.core.current.ordinary t) :
    ¬originalWhereHasFieldConflict496 (p := RetainedFull445.liftProblem p) att (pointWhereSpan496 a 0) := by
  rintro ⟨tag,different,eq,present,_,typed⟩
  obtain ⟨origin,backed,_⟩ := (backed_iff _ _).mp present
  have raw := (support att).ordinary backed
  rw [a.exactRows] at raw
  simp only [List.mem_cons,List.not_mem_nil,or_false] at raw
  rcases raw with rfl|rfl
  · simp [openRow,constructorTag] at typed
  · have tagInt : tag = .int := by simpa [intRow,constructorTag,eq_comm] using typed
    exact different tagInt

theorem verified_legacy_pending_still_has_its_local_delayed_report496
    (p : FullProblem) (legacy : OpenVerified p.old) (index ordinal : Nat) {t : Table}
    (att : Attached p.old.state.core.current.ordinary t)
    (roster : CandidateTape485.OriginalRosterCell485 p index (ordinal,legacy.pending.candidate.decl))
    (fieldAuth : intRow legacy.pending.input.field ∈ GeneralDeclarativeWitnessOrigins350.visible t) :
    ClassifiedAs p.old.state p.old.root pendingReport ∧
    ∃ i,
      let a := pointWhereSpan496 legacy.pending.input i
      let prior := legacy.pending.candidate
      let c : RawTailCandidateClaim493 := ⟨index,ordinal,prior.intName,prior.binder,prior.clause⟩
      checkOriginalWhereReport496 p a c t (.lowerDelayed (originalWhereDigest496 p a c)) = true := by
  let input := legacy.pending.input
  let cand := legacy.pending.candidate
  obtain ⟨i,atOrigin⟩ := List.mem_iff_getElem?.mp input.original
  let a := pointWhereSpan496 input i
  let c : RawTailCandidateClaim493 := ⟨index,ordinal,cand.intName,cand.binder,cand.clause⟩
  have raw := exact_legacy_point_is_a_general_where_span496 input i atOrigin
  have originalCandidate : OriginalRosterTailCandidate493 p (a.names .lower) c :=
    (checkOriginalRosterTailCandidate493_exact _ _ _).mp
      (an_existing_X4_candidate_checks_at_its_original_roster_cell493 p input cand index ordinal roster)
  have intKnown : Knows (restriction (support att)) a.field.center (.primitive (.scalar .int) 0) :=
    knows_row (code := .primitive (.scalar .int) []) ((visible_iff att _).mpr fieldAuth) rfl
  have noConflict : ¬ originalWhereHasFieldConflict496 att a :=
    old_exact_open_field_has_no_other_scalar_tag496 input att
  have prep : originalPreparedWhere496 att a c :=
    ⟨legacy.rootSafe,original_correlated_shape_gives_its_field_locator496 raw originalCandidate,
      noConflict,raw,intKnown⟩
  exact ⟨exact_open_input_supplies_pending414 p.old legacy,i,
    (check_original_where_report_exact496 att a c _).mpr ⟨prep,
      (original_span_where_delayed_iff_lower_unknown494 p a (support att)).mpr
        (every_old_exact_open_tail_is_unknown_under_any_attached_table496 input att),rfl⟩⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
