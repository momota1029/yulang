import Yulang.GeneralDeclarativeI65I74G21SharedPlaceAgreementKernel546

/-! A partial comparison is conservative in both directions. A witnessed
conflict remains decisive even if a different representative was unresolved. -/
namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Entry Key Value : Type} [DecidableEq Key]

inductive Check where
  | yes | no | unknown
  deriving Repr, DecidableEq

def Check.both : Check → Check → Check
  | .no, _ | _, .no => .no
  | .yes, .yes => .yes
  | _, _ => .unknown

def allChecks {A : Type} (compare : A → Check) : List A → Check
  | [] => .yes
  | x :: tail => (compare x).both (allChecks compare tail)

theorem allChecks_yield_yes_exactly_when_every_item_was_certified
    {A : Type} (compare : A → Check) (xs : List A) :
    allChecks compare xs = .yes ↔ ∀ a ∈ xs, compare a = .yes := by
  induction xs with
  | nil => simp [allChecks]
  | cons hd tl ih =>
    have hl : ∀ a b : Check, a.both b = .yes ↔ a = .yes ∧ b = .yes := by
      intro a b; cases a <;> cases b <;> simp [Check.both]
    rw [allChecks,hl,ih]
    simp

theorem allChecks_yield_no_exactly_when_a_real_item_was_refuted
    {A : Type} (compare : A → Check) (xs : List A) :
    allChecks compare xs = .no ↔ ∃ a ∈ xs, compare a = .no := by
  induction xs with
  | nil => simp [allChecks]
  | cons hd tl ih =>
    have hl : ∀ a b : Check, a.both b = .no ↔ a = .no ∨ b = .no := by
      intro a b; cases a <;> cases b <;> simp [Check.both]
    rw [allChecks,hl,ih]
    simp

def checkedAt (key : Entry → Key) (value : Entry → Value) (cmp : Value → Value → Check)
    (xs : List Entry) (a : Entry) : Check :=
  match firstAt key (key a) xs with
  | some b => cmp (value a) (value b)
  | none => .unknown

def checkRepresentatives (key : Entry → Key) (value : Entry → Value)
    (cmp : Value → Value → Check) (xs : List Entry) : Check :=
  allChecks (checkedAt key value cmp xs) xs

theorem a_positive_partial_check_proves_all_same_place_agreements
    (key : Entry → Key) (value : Entry → Value) (cmp : Value → Value → Check)
    (sound : ∀ a b, cmp a b = .yes → a = b) (xs : List Entry)
    (passes : checkRepresentatives key value cmp xs = .yes) :
    agreement key value xs := by
  apply (one_representative_per_place_is_exact_for_all_written_pairs key value xs).mp
  intro a ha b got
  have h := (allChecks_yield_yes_exactly_when_every_item_was_certified _ _).mp passes a ha
  exact sound _ _ (by simpa [checkedAt,got] using h)

theorem a_negative_partial_check_names_two_written_entries_with_the_same_place
    (key : Entry → Key) (value : Entry → Value) (cmp : Value → Value → Check)
    (sound : ∀ a b, cmp a b = .no → a ≠ b) (xs : List Entry)
    (rejects : checkRepresentatives key value cmp xs = .no) :
    ∃ a ∈ xs, ∃ b ∈ xs, key a = key b ∧ value a ≠ value b := by
  obtain ⟨a,ha,check⟩ := (allChecks_yield_no_exactly_when_a_real_item_was_refuted _ _).mp rejects
  obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
  obtain ⟨hb,keys⟩ := firstAt_is_a_written_member_of_the_requested_key key _ got
  exact ⟨a,ha,b,hb,keys.symm,sound _ _ (by simpa [checkedAt,got] using check)⟩

theorem with_an_exact_comparer_the_partial_check_never_stays_unknown
    (key : Entry → Key) (value : Entry → Value) (cmp : Value → Value → Check)
    (exactCmp : ∀ a b, cmp a b = .yes ∨ cmp a b = .no) (xs : List Entry) :
    checkRepresentatives key value cmp xs = .yes ∨ checkRepresentatives key value cmp xs = .no := by
  by_cases bad : ∃ a ∈ xs, checkedAt key value cmp xs a = .no
  · exact .inr ((allChecks_yield_no_exactly_when_a_real_item_was_refuted _ _).mpr bad)
  · apply Or.inl
    apply (allChecks_yield_yes_exactly_when_every_item_was_certified _ _).mpr
    intro a ha
    obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
    rcases exactCmp (value a) (value b) with h|h
    · simpa [checkedAt,got] using h
    · exact False.elim (bad ⟨a,ha,by simpa [checkedAt,got] using h⟩)

end Yulang.G21OriginalKind535.SharedPlace546
