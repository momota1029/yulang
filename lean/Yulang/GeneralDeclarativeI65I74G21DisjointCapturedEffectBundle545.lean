import Yulang.GeneralDeclarativeI65I74G21OriginalCapturedFrameExact545

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535.FixedEffect545
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)

def shiftFixed (n : Nat) : Term → Term
  | .empty => .empty
  | .free a => .free a
  | .fixed a => .fixed (n+a)
  | .join a b => .join (shiftFixed n a) (shiftFixed n b)

theorem shifting_fixed_row_slots_does_not_rename_any_free_source_row
    (off : Nat) (r f : Rows) (t : Term) :
    (shiftFixed off t).rows r f = t.rows r (fun a => f (off+a)) := by
  induction t with
  | empty => rfl
  | free _ => rfl
  | fixed _ => rfl
  | join a b ha hb =>
    change Common.rowJoin _ _ = Common.rowJoin _ _
    rw [ha,hb]

def shiftFixedConstraints (off : Nat) (c : Constraints) : Constraints :=
  c.map (fun p => (shiftFixed off p.1,shiftFixed off p.2))

theorem shifted_fixed_constraints_preserve_the_identical_row_inclusions_in_their_slot
    (off : Nat) (r f : Rows) (c : Constraints) :
    fits (shiftFixedConstraints off c) r f ↔ fits c r (fun a => f (off+a)) := by
  constructor
  · intro all e he
    have q := all _ (List.mem_map_of_mem he)
    simpa only [shifting_fixed_row_slots_does_not_rename_any_free_source_row] using q
  · intro all e he
    obtain ⟨e,ok,rfl⟩ := List.mem_map.mp he
    simpa only [shifting_fixed_row_slots_does_not_rename_any_free_source_row] using all e ok

def combineVisible (ks : List CapturedArrow) : List AuthoredNominal := ks.flatMap CapturedArrow.views

def combineFixed : Nat → List CapturedArrow → Constraints
  | _,[] => []
  | off,k::ks => shiftFixedConstraints off k.constraints ++ combineFixed (off+2) ks

def independentCapture (k : CapturedArrow) : Prop :=
  valueHasNoWrittenRowVariables543 k.domain = true ∧ valueHasNoWrittenRowVariables543 k.codomain = true

def knownCapturedEffects (seed : AuthoredAssignment541) (f : Rows) :
    Nat → List CapturedArrow → Prop
  | _,[] => True
  | off,k::ks => k.assigns seed (fun a => f (off+a)) ∧ knownCapturedEffects seed f (off+2) ks

def distinctCapturedPlaces (ks : List CapturedArrow) : Prop :=
  ks.Pairwise (fun a b => a.place ≠ b.place)

theorem each_capture_entry_keeps_its_actual_place (k : CapturedArrow) (a : AuthoredNominal)
    (inside : a ∈ k.views) : a.place = k.place := by
  change a ∈ [k.before,k.after] at inside
  simp only [List.mem_cons,List.not_mem_nil,or_false] at inside
  rcases inside with rfl|rfl <;> rfl

theorem disjoint_groups_of_actual_visible_slots_agree_exactly_when_each_group_agrees
    (m : AuthoredAssignment541) (xs ys : List AuthoredNominal)
    (separate : ∀ a ∈ xs, ∀ b ∈ ys, a.place ≠ b.place) :
    AuthoredViewAgreement540 m (xs ++ ys) ↔
      AuthoredViewAgreement540 m xs ∧ AuthoredViewAgreement540 m ys := by
  constructor
  · intro all
    exact ⟨fun a ha b hb eq => all a (List.mem_append_left _ ha) b (List.mem_append_left _ hb) eq,
      fun a ha b hb eq => all a (List.mem_append_right _ ha) b (List.mem_append_right _ hb) eq⟩
  · rintro ⟨left,right⟩ a ha b hb k
    rcases List.mem_append.mp ha with hx|hy <;> rcases List.mem_append.mp hb with bx|by'
    · exact left a hx b bx k
    · exact False.elim (separate a hx b by' k)
    · exact False.elim (separate b bx a hy k.symm)
    · exact right a hy b by' k

theorem disjoint_source_capture_groups_factor_exactly_into_their_independent_fixed_row_slots
    (ks : List CapturedArrow) (off : Nat) {seed m : AuthoredAssignment541} {f : Rows}
    (separate : distinctCapturedPlaces ks) (free : ∀ k ∈ ks, independentCapture k)
    (cap : knownCapturedEffects seed f off ks) (same : remainValues seed m) :
    fits (combineFixed off ks) (fun n => (m n).2) f ↔ AuthoredViewAgreement540 m (combineVisible ks) := by
  induction ks generalizing off with
  | nil => simp [fits,combineFixed,combineVisible,AuthoredViewAgreement540]
  | cons k ks ih =>
    have different := List.pairwise_cons.mp separate
    have data := free k (List.Mem.head _)
    have second : ∀ a ∈ k.views, ∀ b ∈ combineVisible ks, a.place ≠ b.place := by
      intro a ha b hb eq
      obtain ⟨other,member,hb⟩ := List.mem_flatMap.mp hb
      exact different.1 other member
        ((each_capture_entry_keeps_its_actual_place k a ha).symm.trans
          (eq.trans (each_capture_entry_keeps_its_actual_place other b hb)))
    change fits (shiftFixedConstraints off k.constraints ++ combineFixed (off+2) ks)
      (fun n => (m n).2) f ↔ AuthoredViewAgreement540 m (k.views ++ combineVisible ks)
    rw [fixed_constraints_append,shifted_fixed_constraints_preserve_the_identical_row_inclusions_in_their_slot,
      disjoint_groups_of_actual_visible_slots_agree_exactly_when_each_group_agrees m _ _ second]
    exact and_congr
      (read_captured_arrow_constraints_are_exact_in_the_preserved_value_frame k data.1 data.2 cap.1 same)
      (ih (off+2) different.2 (fun k hk => free k (List.Mem.tail _ hk)) cap.2)

end Yulang.G21OriginalKind535.FixedEffect545
