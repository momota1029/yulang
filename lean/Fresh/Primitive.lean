import Std

/-! §4.1. A primitive type denotes its possible representation tags.
    Subsumption changes which tags are permitted. A concrete numeric
    operation can then widen an operand to the selected representation. -/
namespace Fresh

inductive Base where
  | int | str | bool | rat | float
  deriving DecidableEq, Repr

namespace Base

def names : List Base := [.int,.str,.bool,.rat,.float]

theorem complete (a : Base) : a ∈ names := by cases a <;> decide

def below : Base → Base → Bool
  | .int, .rat | .int, .float | .rat, .float => true
  | a, b => decide (a = b)

@[simp] theorem refl (a : Base) : below a a := by cases a <;> rfl

theorem trans {a b c} (ab : below a b) (bc : below b c) : below a c := by
  cases b <;> cases a <;> cases c <;> first | rfl | contradiction

theorem antisymm {a b} (ab : below a b) (ba : below b a) : a = b := by
  cases a <;> cases b <;> first | rfl | contradiction

/-- Union and intersection of downsets are again downsets. -/
abbrev Mask := Base → Bool
def Closed (p : Mask) := ∀ a b, below a b → p b → p a
def principal (b : Base) : Mask := fun a => below a b
def Sub (p q : Mask) := ∀ a, p a → q a
def join (p q : Mask) : Mask := fun a => p a || q a
def meet (p q : Mask) : Mask := fun a => p a && q a
def close (p : Mask) : Mask := fun a => names.any fun b => p b && below a b

theorem principal_closed (b) : Closed (principal b) := fun _ _ => trans

theorem principal_sub (a b) : Sub (principal a) (principal b) ↔ below a b :=
  ⟨fun h => h a (refl _),fun h _ ha => trans ha h⟩

theorem closed_join {p q} (hp : Closed p) (hq : Closed q) : Closed (join p q) := by
  intro a b h e
  rw [join,Bool.or_eq_true] at e ⊢
  exact e.imp (hp a b h) (hq a b h)

theorem closed_meet {p q} (hp : Closed p) (hq : Closed q) : Closed (meet p q) := by
  intro a b h e
  rw [meet,Bool.and_eq_true] at e ⊢
  exact ⟨hp a b h e.1,hq a b h e.2⟩

theorem join_le (p q r) : Sub (join p q) r ↔ Sub p r ∧ Sub q r := by
  simp only [Sub,join,Bool.or_eq_true]
  exact ⟨fun h => ⟨fun a x => h a (.inl x),fun a y => h a (.inr y)⟩,
    fun ⟨l,r⟩ a h => h.elim (l a) (r a)⟩

theorem le_meet (p q r) : Sub p (meet q r) ↔ Sub p q ∧ Sub p r := by
  simp only [Sub,meet,Bool.and_eq_true]
  exact ⟨fun h => ⟨fun a x => (h a x).1,fun a y => (h a y).2⟩,
    fun ⟨l,r⟩ a h => ⟨l a h,r a h⟩⟩

theorem close_exact (p a) : close p a ↔ ∃ b, p b ∧ below a b := by
  simp only [close,List.any_eq_true,complete,true_and,Bool.and_eq_true]

theorem closed (p) : Closed (close p) := by
  intro a b ab h
  obtain ⟨c,hc,bc⟩ := (close_exact ..).mp h
  exact (close_exact ..).mpr ⟨c,hc,trans ab bc⟩

theorem least {p q} (hq : Closed q) : Sub (close p) q ↔ Sub p q := by
  constructor
  · exact fun h a m => h a ((close_exact ..).mpr ⟨a,m,refl _⟩)
  · intro h a m
    obtain ⟨b,hb,ab⟩ := (close_exact ..).mp m
    exact hq a b ab (h b hb)

theorem absorbs {a b} (h : below a b) :
    join (principal a) (principal b) = principal b ∧
    meet (principal a) (principal b) = principal a := by
  have le := (principal_sub ..).mpr h
  constructor <;> funext k <;> apply Bool.eq_iff_iff.mpr
  · rw [join,Bool.or_eq_true]
    exact ⟨fun m => m.elim (le k) id,.inr⟩
  · rw [meet,Bool.and_eq_true]
    exact ⟨And.left,fun m => ⟨m,le k m⟩⟩

end Base
end Fresh
