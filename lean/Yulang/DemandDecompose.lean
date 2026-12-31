import Yulang.DemandResult
import Yulang.StructuralDecisions

/-!
# Finite inverse images of product and variant constructors

A union offers a choice of possible decompositions. An intersection must
use the same component types on both sides. Combining whole alternatives
before taking componentwise meets preserves that constraint even for
expressions whose typings are not closed under intersection.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (Comparison)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "T" => Ty d K

private def combine {α : Type} (xs ys : List α) (f : α → α → α) : List α :=
  xs.flatMap fun x => ys.map (f x)

private theorem mem_combine {α : Type} {xs ys : List α} {f : α → α → α} {z : α} :
    z ∈ combine xs ys f ↔ ∃ x ∈ xs, ∃ y ∈ ys, f x y = z := by
  simp [combine]

def pairOptions : T → List (T × T)
  | .top => [(.top, .top)]
  | .pair a b => [(a, b)]
  | .union a b => pairOptions a ++ pairOptions b
  | .inter a b => combine (pairOptions a) (pairOptions b) fun p q =>
      (.inter p.1 q.1, .inter p.2 q.2)
  | _ => []

def tagOptions (l : Nat) : T → List T
  | .top => [.top]
  | .variant j t => if l = j then [t] else []
  | .union a b => tagOptions l a ++ tagOptions l b
  | .inter a b => combine (tagOptions l a) (tagOptions l b) .inter
  | _ => []

private theorem rowTrans {a b c : Directed.Row d K} (ab : RowLe a b) (bc : RowLe b c) :
    RowLe a c := fun o h => bc o (ab o h)

theorem pairOptions_spec (a b t : T) :
    Subtype (.pair a b) t ↔ ∃ p ∈ pairOptions t, Subtype a p.1 ∧ Subtype b p.2 := by
  induction t with
  | top =>
    exact ⟨fun _ => ⟨(.top, .top), .head _, .top _, .top _⟩, fun _ => .top _⟩
  | pair x y =>
    rw [pairOptions]
    simp only [List.mem_singleton, exists_eq_left]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | refl => exact ⟨.refl _, .refl _⟩
      | pair left right => exact ⟨left.sound, right.sound⟩
      | record shape => cases shape
    · exact fun ⟨ha, hb⟩ => .pair ha hb
  | union x y ihx ihy =>
    rw [pairOptions]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | unionLeft left =>
        obtain ⟨p, hp, le⟩ := ihx.mp left.sound
        exact ⟨p, List.mem_append.mpr (.inl hp), le⟩
      | unionRight right =>
        obtain ⟨p, hp, le⟩ := ihy.mp right.sound
        exact ⟨p, List.mem_append.mpr (.inr hp), le⟩
      | record shape => cases shape
    · rintro ⟨p, hp, le⟩
      rcases List.mem_append.mp hp with left | right
      · exact .trans (ihx.mpr ⟨p, left, le⟩) (.unionLeft _ _)
      · exact .trans (ihy.mpr ⟨p, right, le⟩) (.unionRight _ _)
  | inter x y ihx ihy =>
    rw [pairOptions]
    constructor
    · intro h
      obtain ⟨p, hp, la, lb⟩ := ihx.mp (.trans h (.interLeft _ _))
      obtain ⟨q, hq, ra, rb⟩ := ihy.mp (.trans h (.interRight _ _))
      exact ⟨_, mem_combine.mpr ⟨p, hp, q, hq, rfl⟩, .interIntro la ra, .interIntro lb rb⟩
    · rintro ⟨r, mem, ha, hb⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_combine.mp mem
      exact .interIntro
        (ihx.mpr ⟨p, hp, .trans ha (.interLeft _ _), .trans hb (.interLeft _ _)⟩)
        (ihy.mpr ⟨q, hq, .trans ha (.interRight _ _), .trans hb (.interRight _ _)⟩)
  | _ =>
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | record shape => cases shape
    · simp [pairOptions]

theorem tagOptions_spec (l : Nat) (a t : T) :
    Subtype (.variant l a) t ↔ ∃ u ∈ tagOptions l t, Subtype a u := by
  induction t with
  | top => exact ⟨fun _ => ⟨.top, .head _, .top _⟩, fun _ => .top _⟩
  | variant j x =>
    rw [tagOptions]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | refl => exact ⟨_, by simp, .refl _⟩
      | variant arg => exact ⟨_, by simp, arg.sound⟩
      | record shape => cases shape
    · by_cases eq : l = j
      · subst j
        simp only [ite_true, List.mem_singleton, exists_eq_left]
        exact fun le => .variant le
      · simp [eq]
  | union x y ihx ihy =>
    rw [tagOptions]
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | unionLeft left =>
        obtain ⟨u, hu, le⟩ := ihx.mp left.sound
        exact ⟨u, List.mem_append.mpr (.inl hu), le⟩
      | unionRight right =>
        obtain ⟨u, hu, le⟩ := ihy.mp right.sound
        exact ⟨u, List.mem_append.mpr (.inr hu), le⟩
      | record shape => cases shape
    · rintro ⟨u, hu, le⟩
      rcases List.mem_append.mp hu with left | right
      · exact .trans (ihx.mpr ⟨u, left, le⟩) (.unionLeft _ _)
      · exact .trans (ihy.mpr ⟨u, right, le⟩) (.unionRight _ _)
  | inter x y ihx ihy =>
    rw [tagOptions]
    constructor
    · intro h
      obtain ⟨p, hp, left⟩ := ihx.mp (.trans h (.interLeft _ _))
      obtain ⟨q, hq, right⟩ := ihy.mp (.trans h (.interRight _ _))
      exact ⟨_, mem_combine.mpr ⟨p, hp, q, hq, rfl⟩, .interIntro left right⟩
    · rintro ⟨r, mem, ha⟩
      obtain ⟨p, hp, q, hq, rfl⟩ := mem_combine.mp mem
      exact .interIntro (ihx.mpr ⟨p, hp, .trans ha (.interLeft _ _)⟩)
        (ihy.mpr ⟨q, hq, .trans ha (.interRight _ _)⟩)
  | _ =>
    constructor
    · intro h
      cases Comparison.complete (leRow := @RowLe d K) rowTrans h with
      | record shape => cases shape
    · simp [tagOptions]

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))} {x y : Expr Op K (Fin d)} {l : Nat}

theorem pairOptions_iff {c : C} : Typing M V s Γ (.pair x y) c ↔
    ∃ p ∈ pairOptions c.1, Typing M V s Γ x (p.1, c.2) ∧ Typing M V s Γ y (p.2, c.2) := by
  rw [pair_iff]
  constructor
  · rintro ⟨a, b, hx, hy, h⟩
    obtain ⟨p, hp, left, right⟩ := (pairOptions_spec a b c.1).mp h
    exact ⟨p, hp, widen hx ⟨left, row_refl _⟩, widen hy ⟨right, row_refl _⟩⟩
  · rintro ⟨p, hp, hx, hy⟩
    exact ⟨p.1, p.2, hx, hy, (pairOptions_spec ..).mpr ⟨p, hp, .refl _, .refl _⟩⟩

theorem tagOptions_iff {c : C} : Typing M V s Γ (.variant l x) c ↔
    ∃ t ∈ tagOptions l c.1, Typing M V s Γ x (t, c.2) := by
  rw [variant_iff]
  constructor
  · rintro ⟨a, hx, h⟩
    obtain ⟨t, ht, le⟩ := (tagOptions_spec l a c.1).mp h
    exact ⟨t, ht, widen hx ⟨le, row_refl _⟩⟩
  · rintro ⟨t, ht, hx⟩
    exact ⟨t, hx, (tagOptions_spec ..).mpr ⟨t, ht, .refl _⟩⟩

end Yulang.Demand
