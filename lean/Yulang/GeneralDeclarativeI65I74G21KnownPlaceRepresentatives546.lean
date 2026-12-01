import Yulang.GeneralDeclarativeI65I74G21CertifiedEntryRepresentativeCheck546

/-! Pick a representative only among source entries whose arrow code exists.
An unresolved entry must not hide a conflict between two independently
certified entries, even if it appeared before both of them. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Entry Key Atom Occ : Type} [DecidableEq Key]

def decodedEntries (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) : List Entry :=
  xs.filter (fun a => (view a).isSome)

theorem membership_in_decoded_entries_keeps_the_original_code
    (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) (a : Entry) :
    a ∈ decodedEntries view xs ↔ a ∈ xs ∧ ∃ v, view a = some v := by
  simp only [decodedEntries,List.mem_filter]
  cases view a <;> simp

variable [DecidableEq Atom] [DecidableEq Occ]

def checkKnownPlaces (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ))
    (xs : List Entry) : Check :=
  match checkAnchoredArrows key view (decodedEntries view xs) with
  | .no => .no
  | .yes => if xs.all (fun a => (view a).isSome) then .yes else .unknown
  | .unknown => .unknown

theorem the_decoded_sublist_check_is_exact_on_finite_arrow_meanings
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) :
    (checkAnchoredArrows key view (decodedEntries view xs) = .yes ↔
      ∀ a ∈ xs, ∀ b ∈ xs, key a = key b →
        ∀ v w, view a = some v → view b = some w → v.meaning = w.meaning) := by
  constructor
  · intro done a ha b hb same v w av bw
    have agree := (certified_arrow_code_agreement_has_no_false_positive_or_negative
      key view (fun e => (view e).map ArrowViewCode.meaning) (decodedEntries view xs)
      some (fun _ _ h => Option.some.inj h) (fun e c hc => by simp [hc])).1 done
    have seenA := (membership_in_decoded_entries_keeps_the_original_code view xs a).mpr ⟨ha,v,av⟩
    have seenB := (membership_in_decoded_entries_keeps_the_original_code view xs b).mpr ⟨hb,w,bw⟩
    simpa [av,bw] using agree a seenA b seenB same
  · intro pair
    apply (allChecks_yield_yes_exactly_when_every_item_was_certified _ _).mpr
    intro a ha
    obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
    obtain ⟨hb,kb⟩ := firstAt_is_a_written_member_of_the_requested_key key _ got
    obtain ⟨ha,v,av⟩ := (membership_in_decoded_entries_keeps_the_original_code view xs a).mp ha
    obtain ⟨hb,w,bw⟩ := (membership_in_decoded_entries_keeps_the_original_code view xs b).mp hb
    have ok := (finite_arrow_view_code_checks_the_complete_written_tuple v w).mpr
      (pair a ha b hb kb.symm v w av bw)
    simp [partialEntryAt,got,optionalArrowViewComparison,av,bw,ok]

theorem the_decoded_sublist_never_uses_an_unavailable_code
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) :
    checkAnchoredArrows key view (decodedEntries view xs) ≠ .unknown := by
  classical
  let entries := decodedEntries view xs
  let cmp := fun a b => optionalArrowViewComparison (view a) (view b)
  let one := partialEntryAt key cmp entries
  change allChecks one entries ≠ .unknown
  by_cases bad : ∃ a ∈ entries, one a = .no
  · have h : allChecks one entries = .no := (allChecks_yield_no_exactly_when_a_real_item_was_refuted _ _).mpr bad
    rw [h]
    decide
  · have h : allChecks one entries = .yes := by
      apply (allChecks_yield_yes_exactly_when_every_item_was_certified _ _).mpr
      intro a ha
      obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
      obtain ⟨hb,_⟩ := firstAt_is_a_written_member_of_the_requested_key key _ got
      obtain ⟨_,v,av⟩ := (membership_in_decoded_entries_keeps_the_original_code view xs a).mp ha
      obtain ⟨_,w,bw⟩ := (membership_in_decoded_entries_keeps_the_original_code view xs b).mp hb
      by_cases same : v.same w = true
      · simp [one,cmp,partialEntryAt,got,optionalArrowViewComparison,av,bw,same]
      · exact False.elim (bad ⟨a,ha,by simp [one,cmp,partialEntryAt,got,optionalArrowViewComparison,av,bw,same]⟩)
    rw [h]
    decide

theorem a_known_shared_conflict_cannot_be_hidden_by_an_unresolved_first_entry
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry)
    (a b : Entry) (ha : a ∈ xs) (hb : b ∈ xs) (same : key a = key b)
    (v w : ArrowViewCode Atom Occ) (av : view a = some v) (bw : view b = some w)
    (bad : v.meaning ≠ w.meaning) :
    checkKnownPlaces key view xs = .no := by
  have notYes : checkAnchoredArrows key view (decodedEntries view xs) ≠ .yes :=
    fun yes => bad ((the_decoded_sublist_check_is_exact_on_finite_arrow_meanings key view xs).mp yes
      a ha b hb same v w av bw)
  have notUnknown := the_decoded_sublist_never_uses_an_unavailable_code key view xs
  unfold checkKnownPlaces
  cases h : checkAnchoredArrows key view (decodedEntries view xs)
  · exact False.elim (notYes h)
  · rfl
  · exact False.elim (notUnknown h)

end Yulang.G21OriginalKind535.SharedPlace546
