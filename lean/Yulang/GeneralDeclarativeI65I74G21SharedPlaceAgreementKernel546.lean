import Init

/-!
A finite agreement check for authored representations at a common place.
No type or effect equality is built into this module. The value identity supplied
by the caller is a parameter; an unresolved comparison cannot be treated as false.
-/
namespace Yulang.G21OriginalKind535.SharedPlace546

variable {Entry Key Value : Type} [DecidableEq Key]

def agreement (key : Entry → Key) (value : Entry → Value) (xs : List Entry) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, key a = key b → value a = value b

def firstAt (key : Entry → Key) (k : Key) : List Entry → Option Entry
  | [] => none
  | h :: t => if key h = k then some h else firstAt key k t

theorem firstAt_is_a_written_member_of_the_requested_key
    (key : Entry → Key) (k : Key) {xs : List Entry} {a : Entry}
    (got : firstAt key k xs = some a) : a ∈ xs ∧ key a = k := by
  induction xs with
  | nil => simp [firstAt] at got
  | cons head tail ih =>
    by_cases h : key head = k
    · simp [firstAt,h] at got
      subst a
      exact ⟨List.Mem.head _,h⟩
    · simp [firstAt,h] at got
      exact ⟨List.Mem.tail _ (ih got).1,(ih got).2⟩

theorem each_written_entry_has_a_first_representative
    (key : Entry → Key) {xs : List Entry} {a : Entry} (seen : a ∈ xs) :
    ∃ b, firstAt key (key a) xs = some b := by
  induction xs with
  | nil => cases seen
  | cons head tail ih =>
    by_cases h : key head = key a
    · exact ⟨head,by simp [firstAt,h]⟩
    · rcases List.mem_cons.mp seen with identical|inTail
      · subst a
        exact False.elim (h rfl)
      · obtain ⟨b,got⟩ := ih inTail
        exact ⟨b,by simpa [firstAt,h] using got⟩

def agreesWithRepresentative (key : Entry → Key) (value : Entry → Value) (xs : List Entry) : Prop :=
  ∀ a ∈ xs, ∀ b, firstAt key (key a) xs = some b → value a = value b

theorem one_representative_per_place_is_exact_for_all_written_pairs
    (key : Entry → Key) (value : Entry → Value) (xs : List Entry) :
    agreesWithRepresentative key value xs ↔ agreement key value xs := by
  constructor
  · intro h a ha b hb keys
    obtain ⟨r,got⟩ := each_written_entry_has_a_first_representative key ha
    exact (h a ha r got).trans (h b hb r (keys ▸ got)).symm
  · intro h a ha b got
    obtain ⟨seen,keys⟩ := firstAt_is_a_written_member_of_the_requested_key key _ got
    exact h a ha b seen keys.symm

def checkAgainstRepresentatives [DecidableEq Value]
    (key : Entry → Key) (value : Entry → Value) (xs : List Entry) : Bool :=
  xs.all (fun a => match firstAt key (key a) xs with
    | none => false
    | some b => decide (value a = value b))

theorem representative_check_returns_true_exactly_for_finite_agreement [DecidableEq Value]
    (key : Entry → Key) (value : Entry → Value) (xs : List Entry) :
    checkAgainstRepresentatives key value xs = true ↔ agreement key value xs := by
  rw [← one_representative_per_place_is_exact_for_all_written_pairs]
  constructor
  · intro passed a ha b got
    have h := List.all_eq_true.mp passed a ha
    simp only [got,decide_eq_true_eq] at h
    exact h
  · intro agrees
    apply List.all_eq_true.mpr
    intro a ha
    obtain ⟨b,got⟩ := each_written_entry_has_a_first_representative key ha
    simp only [got,decide_eq_true_eq]
    exact agrees a ha b got

end Yulang.G21OriginalKind535.SharedPlace546
