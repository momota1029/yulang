import Yulang.GeneralDeclarativeI65I74G21FiniteArrowRepresentatives546

/-! Partial comparison can be computed from finite codes attached to source
entries, with independently certified semantics. It never evaluates an
arbitrary semantic equality or treats a missing code as a contradiction. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Entry Key Sem : Type} [DecidableEq Key]

def partialEntryAt (key : Entry → Key) (cmp : Entry → Entry → Check)
    (xs : List Entry) (a : Entry) : Check :=
  match firstAt key (key a) xs with
  | some b => cmp a b
  | none => .unknown

def checkEntryRepresentatives (key : Entry → Key) (cmp : Entry → Entry → Check)
    (xs : List Entry) : Check :=
  allChecks (partialEntryAt key cmp xs) xs

theorem an_entry_check_proves_semantic_agreement_from_certified_source_codes
    (key : Entry → Key) (meaning : Entry → Sem) (cmp : Entry → Entry → Check)
    (sound : ∀ a b, cmp a b = .yes → meaning a = meaning b)
    (xs : List Entry) (passes : checkEntryRepresentatives key cmp xs = .yes) :
    agreement key meaning xs := by
  apply (one_representative_per_place_is_exact_for_all_written_pairs key meaning xs).mp
  intro a ha b got
  have h := (allChecks_yield_yes_exactly_when_every_item_was_certified _ _).mp passes a ha
  exact sound _ _ (by simpa [partialEntryAt,got] using h)

theorem an_entry_check_refutes_semantic_agreement_only_at_a_genuine_shared_place
    (key : Entry → Key) (meaning : Entry → Sem) (cmp : Entry → Entry → Check)
    (sound : ∀ a b, cmp a b = .no → meaning a ≠ meaning b)
    (xs : List Entry) (fails : checkEntryRepresentatives key cmp xs = .no) :
    ∃ a ∈ xs, ∃ b ∈ xs, key a = key b ∧ meaning a ≠ meaning b := by
  obtain ⟨a,ha,h⟩ := (allChecks_yield_no_exactly_when_a_real_item_was_refuted _ _).mp fails
  obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
  obtain ⟨hb,keys⟩ := firstAt_is_a_written_member_of_the_requested_key key _ got
  exact ⟨a,ha,b,hb,keys.symm,sound _ _ (by simpa [partialEntryAt,got] using h)⟩

def checkAnchoredArrows {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ]
    (key : Entry → Key) (view : Entry → Option (ArrowViewCode Atom Occ)) (xs : List Entry) : Check :=
  checkEntryRepresentatives key (fun a b => optionalArrowViewComparison (view a) (view b)) xs

theorem certified_arrow_code_agreement_has_no_false_positive_or_negative
    {Atom Occ : Type} [DecidableEq Atom] [DecidableEq Occ] (key : Entry → Key)
    (view : Entry → Option (ArrowViewCode Atom Occ)) (meaning : Entry → Sem) (xs : List Entry)
    (encode : ArrowViewMeaning Atom Occ → Sem)
    (inj : ∀ a b, encode a = encode b → a = b)
    (cert : ∀ e v, view e = some v → encode v.meaning = meaning e) :
    (checkAnchoredArrows key view xs = .yes → agreement key meaning xs) ∧
    (checkAnchoredArrows key view xs = .no →
      ∃ a ∈ xs, ∃ b ∈ xs, key a = key b ∧ meaning a ≠ meaning b) := by
  constructor
  · exact an_entry_check_proves_semantic_agreement_from_certified_source_codes key meaning _
      (fun a b => (a_certified_arrow_comparison_is_sound_in_any_injective_actual_encoding
        view meaning encode inj cert a b).1) xs
  · exact an_entry_check_refutes_semantic_agreement_only_at_a_genuine_shared_place key meaning _
      (fun a b => (a_certified_arrow_comparison_is_sound_in_any_injective_actual_encoding
        view meaning encode inj cert a b).2) xs

end Yulang.G21OriginalKind535.SharedPlace546
