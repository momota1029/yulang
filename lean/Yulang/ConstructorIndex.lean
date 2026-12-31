import Std

/-!
# Indexed constructor declarations

An append-only table can be read through a port's slot, or enumerated
to seed a fresh constructor solution. Port order and insertion order
may differ. A declaration includes the entire payload, for example
both children and the latent effect variable of an arrow.
-/
namespace Yulang.UnifiedInference.ConstructorIndex

variable {A : Type}

structure Table (A : Type) where
  entries : List (Nat × A)
  slot : Nat → Option Nat

def Table.Valid (t : Table A) : Prop :=
  ∀ i j, t.slot i = some j ↔ ∃ a, t.entries[j]? = some (i, a)

def Table.read (t : Table A) (i : Nat) : Option A :=
  (t.slot i).bind fun j => t.entries[j]?.map Prod.snd

def empty : Table A := ⟨[], fun _ => none⟩

theorem initial : (empty (A := A)).Valid := by
  simp [Table.Valid, empty]

def Table.add (t : Table A) (p : Nat) (a : A) : Table A :=
  ⟨t.entries ++ [(p, a)], fun i => if i = p then some t.entries.length else t.slot i⟩

variable {t : Table A} {p : Nat} {a : A}

theorem extend (v : t.Valid) (fresh : t.slot p = none) (a : A) :
    (t.add p a).Valid := by
  intro i j
  by_cases lt : j < t.entries.length
  · simp only [Table.add, List.getElem?_append_left lt, ← v i j]
    by_cases h : i = p
    · simp [h, fresh, Nat.ne_of_gt lt]
    · simp [h]
  · have le := Nat.le_of_not_gt lt
    have old : t.slot i ≠ some j := by
      rw [Ne, v i j]
      simp [List.getElem?_eq_none le]
    simp only [Table.add, List.getElem?_append_right le]
    rcases Nat.eq_or_lt_of_le le with eq | gt
    · subst j
      by_cases h : i = p <;> simp [h, Ne.symm, old] <;> grind
    · have miss : [(p, a)][j - t.entries.length]? = none :=
        List.getElem?_eq_none (by simp; omega)
      by_cases h : i = p <;> simp [miss, h, old, Nat.ne_of_lt gt]

theorem enumeration (v : t.Valid) :
    t.read p = some a ↔ (p, a) ∈ t.entries := by
  rw [List.mem_iff_getElem?]
  constructor
  · unfold Table.read
    cases h : t.slot p with
    | none => simp
    | some j =>
      obtain ⟨b, hb⟩ := (v p j).mp h
      simp [hb]
      intro eq
      exact ⟨j, eq ▸ hb⟩
  · rintro ⟨j, h⟩
    simp [Table.read, (v p j).mpr ⟨a, h⟩, h]

theorem pointwise (v : t.Valid) (fresh : t.slot p = none) (a : A) (i : Nat) :
    (t.add p a).read i = if i = p then some a else t.read i := by
  by_cases h : i = p
  · subst i
    rw [ite_eq_left rfl, enumeration (extend v fresh a)]
    simp [Table.add]
  · rw [ite_eq_right h]
    apply Option.ext
    intro x
    rw [enumeration (extend v fresh a), enumeration v]
    simp [Table.add, h]

theorem seed (v : t.Valid) (init : Nat → Option A)
    (writes : ∀ i a, init i = some a ↔ (i, a) ∈ t.entries) :
    init = t.read := by
  funext i
  apply Option.ext
  intro a
  rw [writes, enumeration v]

end Yulang.UnifiedInference.ConstructorIndex
