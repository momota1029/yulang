import Init

namespace Yulang.I107FixedGoals550.AbstractSourceCentres554

universe u
variable {α : Type u}

structure JoinOrder554 (α : Type u) where
  le : α → α → Prop
  reflexive : ∀ x, le x x
  transitive : ∀ {x y z}, le x y → le y z → le x z
  bottom : α
  bottomLe : ∀ x, le bottom x
  join : α → α → α
  joinExact : ∀ x y z, le (join x y) z ↔ le x z ∧ le y z

def joinLowers554 (J : JoinOrder554 α) : List (α × α) → α
  | [] => J.bottom
  | a :: more => J.join a.1 (joinLowers554 J more)

theorem join_lowers_le_iff_each_lower_is_le554
    (J : JoinOrder554 α) (ws : List (α × α)) (x : α) :
    J.le (joinLowers554 J ws) x ↔ ∀ w ∈ ws, J.le w.1 x := by
  induction ws with
  | nil =>
    exact ⟨fun _ _ no => False.elim (List.not_mem_nil no),fun _ => J.bottomLe _⟩
  | cons w rest ih =>
    change J.le (J.join w.1 (joinLowers554 J rest)) x ↔ _
    rw [J.joinExact,ih]
    constructor
    · rintro ⟨first,later⟩ b mb
      rcases List.mem_cons.mp mb with rfl|elsewhere
      · exact first
      · exact later _ elsewhere
    · intro upper
      exact ⟨upper _ (List.mem_cons_self ..),fun b mb => upper b (List.mem_cons_of_mem _ mb)⟩

variable {n p : Nat}

def grouped554 (keys : Fin n → Fin p) (ws : Fin n → List (α × α)) (j : Fin p) : List (α × α) :=
  (List.finRange n).flatMap (fun k => if keys k = j then ws k else [])

theorem grouped_membership_iff_actual_source_key554
    (keys : Fin n → Fin p) (ws : Fin n → List (α × α)) (j : Fin p) (b : α × α) :
    b ∈ grouped554 keys ws j ↔ ∃ k, keys k = j ∧ b ∈ ws k := by
  rw [grouped554,List.mem_flatMap]
  constructor
  · rintro ⟨k,_,member⟩
    by_cases atKey : keys k = j
    · exact ⟨k,atKey,by simpa [atKey] using member⟩
    · simp [atKey] at member
  · rintro ⟨k,rfl,member⟩
    exact ⟨k,List.mem_finRange k,by simpa using member⟩

def fitsOriginalKeys554 (J : JoinOrder554 α) (keys : Fin n → Fin p)
    (ws : Fin n → List (α × α)) (values : Fin p → α) : Prop :=
  ∀ k, ∀ w ∈ ws k, J.le w.1 (values (keys k)) ∧ J.le (values (keys k)) w.2

def crossesAtSameKey554 (J : JoinOrder554 α) (keys : Fin n → Fin p)
    (ws : Fin n → List (α × α)) : Prop :=
  ∀ k l, keys k = keys l → ∀ x ∈ ws k, ∀ y ∈ ws l, J.le x.1 y.2

def canonicalByKey554 (J : JoinOrder554 α) (keys : Fin n → Fin p)
    (ws : Fin n → List (α × α)) (j : Fin p) : α :=
  joinLowers554 J (grouped554 keys ws j)

theorem keyed_realization_is_equivalent_to_all_same_key_crossings554
    (J : JoinOrder554 α) (keys : Fin n → Fin p) (ws : Fin n → List (α × α)) :
    (∃ values, fitsOriginalKeys554 J keys ws values) ↔ crossesAtSameKey554 J keys ws := by
  constructor
  · rintro ⟨v,fit⟩ k l same x hx y hy
    have first := (fit k x hx).1
    rw [same] at first
    exact J.transitive first (fit l y hy).2
  · intro crosses
    refine ⟨canonicalByKey554 J keys ws,?_⟩
    intro k w present
    have here := (grouped_membership_iff_actual_source_key554 keys ws (keys k) w).mpr ⟨k,rfl,present⟩
    have lo := (join_lowers_le_iff_each_lower_is_le554 J (grouped554 keys ws (keys k)) _).mp
      (J.reflexive (canonicalByKey554 J keys ws (keys k))) w here
    refine ⟨lo,?_⟩
    apply (join_lowers_le_iff_each_lower_is_le554 J (grouped554 keys ws (keys k)) _).mpr
    intro a ha
    obtain ⟨i,same,inSlot⟩ := (grouped_membership_iff_actual_source_key554 keys ws (keys k) a).mp ha
    exact crosses i k same a inSlot w present

theorem canonical_grouped_choice_is_least_in_each_centre554
    (J : JoinOrder554 α) (keys : Fin n → Fin p) (ws : Fin n → List (α × α))
    (values : Fin p → α) (fit : fitsOriginalKeys554 J keys ws values) (j : Fin p) :
    J.le (canonicalByKey554 J keys ws j) (values j) := by
  apply (join_lowers_le_iff_each_lower_is_le554 J (grouped554 keys ws j) _).mpr
  intro a ha
  obtain ⟨k,same,inSlot⟩ := (grouped_membership_iff_actual_source_key554 keys ws j a).mp ha
  simpa only [same] using (fit k a inSlot).1

end Yulang.I107FixedGoals550.AbstractSourceCentres554
