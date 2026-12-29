import Std

/-!
# Checking a proposed packet layout for every live payload (§4b.1, §6.5)

A missing payload has no layout requirement. A present scalar occupies
one leaf. The provisional layout uses the same leaf for both. Before
allocating a packet shared by all arms, check the original samples again.

This model covers finite option, list and fixed product layouts. An
empty list or nil supplies a hole beneath its frame. A choice combines
the samples of the live alternatives. The producer identities, their
coverage and any column completion for empty writers are inputs. Record
width, nominal tags and register allocation are outside this check.
-/
namespace Yulang.PacketLayouts

inductive Frame where
  | opt | rows
  deriving DecidableEq, Repr

inductive Layout where
  | leaf
  | unary (frame : Frame) (child : Layout)
  | pair (left right : Layout)
  deriving DecidableEq, Repr

inductive Sample where
  | hole
  | scalar
  | unary (frame : Frame) (child : Sample)
  | pair (left right : Sample)
  | choice (left right : Sample)
  deriving Repr

def fits : Sample → Layout → Bool
  | .hole, _ => true
  | .scalar, .leaf => true
  | .unary f x, .unary g a => decide (f = g) && fits x a
  | .pair x y, .pair a b => fits x a && fits y b
  | .choice x y, a => fits x a && fits y a
  | _, _ => false

def combine : Layout → Layout → Option Layout
  | .leaf, t | t, .leaf => some t
  | .unary f x, .unary g y =>
    if f = g then (combine x y).map (.unary f) else none
  | .pair x y, .pair a b => return .pair (← combine x a) (← combine y b)
  | _, _ => none

def propose : Sample → Option Layout
  | .hole | .scalar => some .leaf
  | .unary f x => (propose x).map (.unary f)
  | .pair x y => return .pair (← propose x) (← propose y)
  | .choice x y => do combine (← propose x) (← propose y)

def check (s : Sample) := (propose s).filter (fits s)

def Below : Layout → Layout → Prop
  | .leaf, _ => True
  | .unary f x, .unary g y => f = g ∧ Below x y
  | .pair x y, .pair a b => Below x a ∧ Below y b
  | _, _ => False

def Bounded (x : Option Layout) (t : Layout) := ∃ a, x = some a ∧ Below a t

@[simp] theorem some_iff (a t : Layout) : Bounded (some a) t ↔ Below a t := by
  simp [Bounded]

@[simp] theorem none_iff (t : Layout) : ¬Bounded none t := by
  simp [Bounded]

theorem refl (a : Layout) : Below a a := by
  induction a <;> simp_all [Below]

theorem unary_iff (x : Option Layout) (f g : Frame) (a : Layout) :
    Bounded (x.map (.unary f)) (.unary g a) ↔ f = g ∧ Bounded x a := by
  cases x <;> simp [Below]

theorem pair_iff (x y : Option Layout) (a b : Layout) :
    Bounded (do return .pair (← x) (← y)) (.pair a b) ↔ Bounded x a ∧ Bounded y b := by
  cases x <;> cases y <;> simp [Below]

theorem combine_iff (a b t : Layout) :
    Bounded (combine a b) t ↔ Below a t ∧ Below b t := by
  induction a generalizing b t with
  | leaf => simp [combine, Below]
  | unary f x ih =>
    cases b with
    | leaf => simp [combine, Below]
    | unary g y =>
      by_cases h : f = g
      · subst g
        cases t with
        | unary => simp [combine, unary_iff, ih, Below, and_left_comm, and_assoc]
        | _ => cases e : combine x y <;> simp [combine, e, Below]
      · cases t <;> simp [combine, h, Below] <;> grind
    | pair => cases t <;> simp [combine, Below]
  | pair x y hx hy =>
    cases b with
    | leaf => simp [combine, Below]
    | unary => cases t <;> simp [combine, Below]
    | pair u v =>
      cases t with
      | pair =>
        rw [combine, pair_iff, hx, hy, Below, Below]
        grind
      | _ => cases e : combine x u <;> cases h : combine y v <;> simp [combine, e, h, Below]

theorem choice_iff (x y : Sample) (t : Layout) :
    Bounded (propose (.choice x y)) t ↔
      Bounded (propose x) t ∧ Bounded (propose y) t := by
  cases a : propose x <;> cases b : propose y <;> simp [propose, a, b, combine_iff]

theorem necessary {s : Sample} {t : Layout} (h : fits s t = true) :
    Bounded (propose s) t := by
  induction s generalizing t with
  | hole => simp [propose, Below]
  | scalar => cases t <;> simp_all [fits, propose, Below]
  | unary f x ih =>
    cases t with
    | unary =>
      simp [fits] at h
      rw [propose, unary_iff]
      exact ⟨h.1, ih h.2⟩
    | _ => simp [fits] at h
  | pair x y hx hy =>
    cases t with
    | pair =>
      simp [fits] at h
      rw [propose, pair_iff]
      exact ⟨hx h.1, hy h.2⟩
    | _ => simp [fits] at h
  | choice x y hx hy =>
    simp [fits] at h
    exact (choice_iff _ _ _).mpr ⟨hx h.1, hy h.2⟩

-- A valid layout cannot turn an occupied scalar slot into a product.
-- Only the holes can acquire additional structure.
theorem intermediate {s : Sample} {t a : Layout}
    (h : fits s t = true) (lo : Bounded (propose s) a) (hi : Below a t) :
    fits s a = true := by
  induction s generalizing a t with
  | hole => rfl
  | scalar => cases t <;> cases a <;> simp_all [fits, Below]
  | unary f x ih =>
    cases t with
    | unary g b =>
      simp [fits] at h
      cases a with
      | unary k c =>
        rw [propose, unary_iff] at lo
        simp [Below] at hi
        simpa [fits, lo.1] using ih h.2 lo.2 hi.2
      | _ => cases e : propose x <;> simp [propose, e, Below] at lo
    | _ => simp [fits] at h
  | pair x y hx hy =>
    cases t with
    | pair =>
      simp [fits] at h
      cases a with
      | pair =>
        rw [propose, pair_iff] at lo
        simp [Below] at hi
        simp [fits, hx h.1 lo.1 hi.1, hy h.2 lo.2 hi.2]
      | _ => cases e : propose x <;> cases f : propose y <;> simp [propose, e, f, Below] at lo
    | _ => simp [fits] at h
  | choice x y hx hy =>
    simp [fits] at h
    rw [choice_iff] at lo
    simp [fits, hx h.1 lo.1 hi, hy h.2 lo.2 hi]

theorem verified {s : Sample} {a : Layout} (h : check s = some a) :
    propose s = some a ∧ fits s a = true := by
  simpa [check, Option.filter_eq_some_iff] using h

theorem least {s : Sample} {t : Layout} (h : fits s t = true) :
    Bounded (check s) t := by
  obtain ⟨a, ha, below⟩ := necessary h
  have ok := intermediate h ⟨a, ha, refl a⟩ below
  exact ⟨a, by simp [check, ha, ok], below⟩

theorem check_iff (s : Sample) :
    (∃ a, check s = some a) ↔ ∃ t, fits s t = true := by
  constructor
  · rintro ⟨a, ha⟩
    exact ⟨a, (verified ha).2⟩
  · rintro ⟨t, ht⟩
    obtain ⟨a, ha, _⟩ := least ht
    exact ⟨a, ha⟩

theorem fallback_iff (s : Sample) :
    check s = none ↔ ∀ t, fits s t = false := by
  have h := not_congr (check_iff s)
  cases e : check s <;> simp [e] at h ⊢ <;> exact h

theorem antisymm (a b : Layout) (h : Below a b) (k : Below b a) : a = b := by
  induction a generalizing b <;> cases b <;> simp_all [Below] <;> grind

-- The proposal after verification is the least representation that
-- covers every nonempty contribution in the sample.
theorem exact_iff (s : Sample) (a : Layout) :
    check s = some a ↔ fits s a = true ∧ ∀ t, fits s t = true → Below a t := by
  constructor
  · intro h
    refine ⟨(verified h).2, fun t ht => ?_⟩
    simpa [h] using least ht
  · rintro ⟨h, minimal⟩
    obtain ⟨x, h₁, h₂⟩ := least h
    rw [h₁, antisymm x a h₂ (minimal x (verified h₁).2)]

def selected (b : Bool) (x y : Sample) := if b then x else y

theorem selected_fits {x y : Sample} {a : Layout}
    (h : check (.choice x y) = some a) (b : Bool) :
    fits (selected b x y) a = true := by
  have ok := (verified h).2
  simp [fits] at ok
  cases b
  · exact ok.2
  · exact ok.1

-- The fallback can select either arm and use its own checked layout.
-- It needs no common storage for the payloads of the two arms.
theorem split {x y : Sample} {a b : Layout}
    (left : check x = some a) (right : check y = some b) (q : Bool) :
    fits (selected q x y) (if q then a else b) = true := by
  cases q
  · exact (verified right).2
  · exact (verified left).2

def just (x : Sample) := Sample.unary .opt x
def absent := Sample.unary .opt .hole

theorem present_pair :
    check (.choice (just .scalar) (just (.pair .scalar .scalar))) = none := by
  decide +kernel

theorem absent_pair :
    check (.choice absent (just (.pair .scalar .scalar))) =
      some (.unary .opt (.pair .leaf .leaf)) := by
  decide +kernel

namespace Replay

def check (s : Sample) (observed : Option Layout) :=
  decide (PacketLayouts.check s = observed)

theorem check_iff (s : Sample) (observed : Option Layout) :
    check s observed = true ↔
      match observed with
      | none => ∀ t, fits s t = false
      | some a => fits s a = true ∧ ∀ t, fits s t = true → Below a t := by
  cases observed <;> simp only [check, decide_eq_true_eq, fallback_iff, exact_iff]

end Replay
end Yulang.PacketLayouts
