import Yulang.RecursiveEffects
import Yulang.SignedStructural

/-! # Passing a result demand to subexpressions

In the finite structural model, widening the result preserves a derivation
even through a captured polymorphic binding. Consequently many of the
existential intermediate computations in `RecursiveEffects.Typing` can be
chosen directly from the target. Signed boundaries admit a true inverse.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K

private theorem rows {a b c : Directed.Row d K} (ab : RowLe a b) (bc : RowLe b c) :
    RowLe a c := fun o h => bc o (ab o h)

private theorem through {a b c : Comp (model d K)}
    (ab : Comp.le M a b) (bc : Comp.le M b c) : Comp.le M a c :=
  ⟨.trans ab.1 bc.1, rows ab.2 bc.2⟩

variable [DecidableEq K] {s : Op → Signature (model d K) K}
  {Γ : List (Binding (model d K) Op K (Fin d))}
  {e f x y g n : Expr Op K (Fin d)} {a c : Comp (model d K)}
  {l : Nat} {op : Op}

/-- Subsumption includes prescribed signatures and captured polymorphic bodies. -/
theorem widen (h : Typing M V s Γ e a) (le : Comp.le M a c) : Typing M V s Γ e c := by
  revert c
  induction h using Typing.rec
    (motive_2 := fun b t _ => ∀ {c}, Comp.le M t c → BindingTyping M V s b c) with
  | var found _ ih => exact fun h => .var found (ih h)
  | lit ht => exact fun h => .lit (through ht h)
  | lam body ht _ => exact fun h => .lam body (through ht h)
  | app hf hx ht _ _ => exact fun h => .app hf hx (through ht h)
  | letValue hv ha _ _ ih => exact fun h => .letValue hv ha (ih h)
  | letComputed ha hb ht _ _ => exact fun h => .letComputed ha hb (through ht h)
  | branch hg hy hn ht _ _ _ => exact fun h => .branch hg hy hn (through ht h)
  | pair hx hy ht _ _ => exact fun h => .pair hx hy (through ht h)
  | fst hx ht _ => exact fun h => .fst hx (through ht h)
  | snd hx ht _ => exact fun h => .snd hx (through ht h)
  | emptyRecord ht => exact fun h => .emptyRecord (through ht h)
  | record hx hy shape ht _ _ => exact fun h => .record hx hy shape (through ht h)
  | field hx ht _ => exact fun h => .field hx (through ht h)
  | variant hx ht _ => exact fun h => .variant hx (through ht h)
  | request hx ht hr _ => exact fun h => .request hx (.trans ht h.1) (rows hr h.2)
  | boundary hx ht hr _ => exact fun h => .boundary hx (.trans ht h.1) (rows hr h.2)
  | handler hi hr ho ht he _ _ _ =>
    exact fun h => .handler hi hr ho (.trans ht h.1) (rows he h.2)
  | mono ht h => exact .mono (through ht h)
  | poly _ _ ih h => exact .poly (ih ⟨h.1, row_refl _⟩) (row_bottom _)
  | signature ht h => exact .signature (through ht h)

theorem app_iff : Typing M V s Γ (.app f x) c ↔
    ∃ a, Typing M V s Γ f (Comp.arrow M a c, c.2) ∧ Typing M V s Γ x a := by
  rw [Typing.app_iff]
  constructor
  · rintro ⟨a, b, ef, hf, hx, h⟩
    exact ⟨a, widen hf ⟨.arrow (.refl _) (row_refl _) h.1 (rows (row_join_right _ _) h.2),
      rows (row_join_left _ _) h.2⟩, hx⟩
  · rintro ⟨a, hf, hx⟩
    exact ⟨a, c, c.2, hf, hx, .refl _, row_join_least (row_refl _) (row_refl _)⟩

theorem branch_iff : Typing M V s Γ (.branch g y n) c ↔
    Typing M V s Γ g (.base .bool, c.2) ∧ Typing M V s Γ y c ∧ Typing M V s Γ n c := by
  rw [Typing.branch_iff]
  constructor
  · rintro ⟨eg, a, b, hg, hy, hn, h⟩
    have rest := rows (row_join_right eg ((model d K).join a.2 b.2)) h.2
    exact ⟨widen hg ⟨.refl _, rows (row_join_left _ _) h.2⟩,
      widen hy ⟨.trans (.unionLeft _ _) h.1, rows (row_join_left _ _) rest⟩,
      widen hn ⟨.trans (.unionRight _ _) h.1, rows (row_join_right _ _) rest⟩⟩
  · rintro ⟨hg, hy, hn⟩
    exact ⟨c.2, c, c, hg, hy, hn, .unionElim (.refl _) (.refl _),
      row_join_least (row_refl _) (row_join_least (row_refl _) (row_refl _))⟩

theorem fst_iff : Typing M V s Γ (.fst x) c ↔ Typing M V s Γ x (.pair c.1 .top, c.2) := by
  rw [Typing.fst_iff]
  constructor
  · rintro ⟨a, b, r, hx, h⟩
    exact widen hx ⟨.pair h.1 (.top _), h.2⟩
  · exact fun hx => ⟨c.1, .top, c.2, hx, .refl _, row_refl _⟩

theorem snd_iff : Typing M V s Γ (.snd x) c ↔ Typing M V s Γ x (.pair .top c.1, c.2) := by
  rw [Typing.snd_iff]
  constructor
  · rintro ⟨a, b, r, hx, h⟩
    exact widen hx ⟨.pair (.top _) h.1, h.2⟩
  · exact fun hx => ⟨.top, c.1, c.2, hx, .refl _, row_refl _⟩


omit [DecidableEq K] in
private theorem singleton_record {a b : Ty d K} (h : Subtype a b) :
    Subtype (.record l a .emptyRecord) (.record l b .emptyRecord) := by
  refine .record (.field .empty) (.field .empty) ?_ ?_
  · intro i value hi
    by_cases same : i = l
    · exact ⟨a, by simp [StructuralBase.Ty.lookup, same]⟩
    · simp [StructuralBase.Ty.lookup, same] at hi
  · intro i actual expected ha he
    by_cases same : i = l
    · simp [StructuralBase.Ty.lookup, same] at ha he
      rw [← ha, ← he]
      exact h
    · simp [StructuralBase.Ty.lookup, same] at ha

theorem field_iff : Typing M V s Γ (.field l x) c ↔
    Typing M V s Γ x (.record l c.1 .emptyRecord, c.2) := by
  rw [Typing.field_iff]
  constructor
  · rintro ⟨a, r, hx, h⟩
    exact widen hx ⟨singleton_record h.1, h.2⟩
  · exact fun hx => ⟨c.1, c.2, hx, .refl _, row_refl _⟩

theorem request_iff : Typing M V s Γ (.request op x) c ↔
    Typing M V s Γ x ((s op).input, c.2) ∧ Subtype (s op).output c.1 ∧
    RowLe ((A).join ((A).head (s op).key) (RowInference.keysRow A (s op).extra)) c.2 := by
  rw [Typing.request_iff]
  constructor
  · rintro ⟨r, hx, ht, hr⟩
    exact ⟨widen hx ⟨.refl _, rows (row_join_left _ _) hr⟩, ht, rows (row_join_right _ _) hr⟩
  · rintro ⟨hx, ht, hr⟩
    exact ⟨c.2, hx, ht, row_join_least (row_refl _) hr⟩

theorem handler_iff : Typing M V s Γ (.handler op x y n) c ↔
    ∃ input, Typing M V s Γ x input ∧
      Typing M V s (.mono (Comp.pure M input.1) :: Γ) y c ∧
      Typing M V s (.mono (Comp.pure M (s op).input) ::
        .mono (Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) input)) :: Γ) n c ∧
      RowLe ((A).residual [(s op).key] input.2) c.2 := by
  rw [Typing.handler_iff]
  constructor
  · rintro ⟨input, a, b, hi, hr, ho, ht, he⟩
    have rest := rows (row_join_right ((A).residual [(s op).key] input.2) ((A).join a.2 b.2)) he
    exact ⟨input, hi,
      widen hr ⟨.trans (.unionLeft _ _) ht, rows (row_join_left _ _) rest⟩,
      widen ho ⟨.trans (.unionRight _ _) ht, rows (row_join_right _ _) rest⟩,
      rows (row_join_left _ _) he⟩
  · rintro ⟨input, hi, hr, ho, he⟩
    exact ⟨input, c, c, hi, hr, ho, .unionElim (.refl _) (.refl _),
      row_join_least he (row_join_least (row_refl _) (row_refl _))⟩


def inverse : RowInference.Boundary K (Fin d) → RowInference.Boundary K (Fin d)
  | .protect scope mask => .release scope mask
  | .release scope mask => .protect scope mask

private theorem map_inverse {X : Type} {f g : X → X}
    (inv : ∀ x, g (f x) = x) {a b : List X}
    (h : ∀ z, z ∈ a.map f → z ∈ b) : ∀ x, x ∈ a → x ∈ b.map g := by
  intro x hx
  exact List.mem_map.mpr ⟨f x, h _ (List.mem_map.mpr ⟨x, hx, rfl⟩), inv x⟩

/-- No row guess is needed for either direction of a signed boundary. -/
theorem boundary_iff {b : RowInference.Boundary K (Fin d)} :
    Typing M V s Γ (.boundary b x) c ↔
    Typing M V s Γ x (c.1, (inverse b).row A c.2) := by
  rw [Typing.boundary_iff]
  constructor
  · rintro ⟨input, hx, ht, hr⟩
    refine widen hx ⟨ht, ?_⟩
    cases b with
    | protect scope mask => exact map_inverse (Directed.release_protect scope mask) hr
    | release scope mask => exact map_inverse (Directed.protect_release scope mask) hr
  · intro hx
    refine ⟨_, hx, .refl _, ?_⟩
    have by_eq : ∀ a : Directed.Row d K, a = c.2 → RowLe a c.2 := fun _ h => h ▸ row_refl _
    cases b with
    | protect scope mask => exact by_eq _ (Directed.release_row_protect scope mask c.2)
    | release scope mask => exact by_eq _ (Directed.protect_row_release scope mask c.2)

theorem pair_iff : Typing M V s Γ (.pair x y) c ↔
    ∃ a b : Ty d K, Typing M V s Γ x (a, c.2) ∧ Typing M V s Γ y (b, c.2) ∧
      Subtype (.pair a b) c.1 := by
  rw [Typing.pair_iff]
  constructor
  · rintro ⟨a, b, hx, hy, h⟩
    exact ⟨a.1, b.1, widen hx ⟨.refl _, rows (row_join_left _ _) h.2⟩,
      widen hy ⟨.refl _, rows (row_join_right _ _) h.2⟩, h.1⟩
  · rintro ⟨a, b, hx, hy, ht⟩
    exact ⟨_, _, hx, hy, ht, row_join_least (row_refl _) (row_refl _)⟩

theorem record_iff : Typing M V s Γ (.record l x y) c ↔
    ∃ a b : Ty d K, Typing M V s Γ x (a, c.2) ∧ Typing M V s Γ y (b, c.2) ∧
      Subtype b .emptyRecord ∧ Subtype (.record l a b) c.1 := by
  rw [Typing.record_iff]
  constructor
  · rintro ⟨a, b, hx, hy, shape, h⟩
    exact ⟨a.1, b.1, widen hx ⟨.refl _, rows (row_join_left _ _) h.2⟩,
      widen hy ⟨.refl _, rows (row_join_right _ _) h.2⟩, shape, h.1⟩
  · rintro ⟨a, b, hx, hy, shape, ht⟩
    exact ⟨_, _, hx, hy, shape, ht, row_join_least (row_refl _) (row_refl _)⟩

theorem variant_iff : Typing M V s Γ (.variant l x) c ↔
    ∃ a : Ty d K, Typing M V s Γ x (a, c.2) ∧ Subtype (.variant l a) c.1 := by
  rw [Typing.variant_iff]
  constructor
  · rintro ⟨a, hx, h⟩
    exact ⟨a.1, widen hx ⟨.refl _, h.2⟩, h.1⟩
  · rintro ⟨a, hx, ht⟩
    exact ⟨_, hx, ht, row_refl _⟩

end Yulang.Demand
