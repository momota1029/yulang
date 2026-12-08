import Yulang.I145NamedRowReadbackC697

/-! One elimination for a fresh argument. Checking variance is on existing
type code, not source shapes. In particular, a fresh occurrence under an
arrow input is not always substitutable by the actual argument; polarity
must be flipped there. Captured variables and operation labels are fixed
through the substitution. -/
namespace Yulang.I145.C697.Parametric

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Arrow
open Yulang.I145.C697.Clamp (Le upper_left upper_right union_mono inter_mono)
open Yulang.I145.C697.Surface
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

inductive Sign where | pos | neg
  deriving DecidableEq

def flip : Sign → Sign | .pos => .neg | .neg => .pos

def rowsPositive (key : α → Bool) : Sign → RowTerm α → Bool
  | .pos, _ => true
  | .neg, .empty => true
  | .neg, .var a => !key a
  | .neg, .join a b => rowsPositive key .neg a && rowsPositive key .neg b

theorem positive_row (k : α → Bool) (r : RowTerm α) : rowsPositive k .pos r = true := by
  cases r <;> rfl

theorem splitAnd {a b : Bool} (h : (a && b) = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all

def valuesPositive (key : α → Bool) (pol : Sign) : TyTerm α → Bool
  | .var a => if pol = .pos then true else !key a
  | .base _ | .bottom | .top | .exactEmpty => true
  | .pair a b | .union a b | .inter a b | .record _ a b =>
      valuesPositive key pol a && valuesPositive key pol b
  | .variant _ a => valuesPositive key pol a
  | .arrow a r b s =>
      valuesPositive key (flip pol) a && rowsPositive key (flip pol) r &&
        valuesPositive key pol b && rowsPositive key pol s
  | .required _ _ | .recordDefault _ _ _ | .emptyRecord => false

def follows {α : Type} (rel : α → α → Prop) (pol : Sign) (x y : α) : Prop :=
  match pol with | .pos => rel x y | .neg => rel y x

theorem follows_flip (rel : α → α → Prop) (pol : Sign) (a b : α) :
    follows rel (flip pol) a b ↔ follows rel pol b a := by cases pol <;> rfl

def widening (own : α → Bool) (x y : α → Computation) : Prop :=
  (∀ j, Le (x j) (y j)) ∧ (∀ j, own j = false → x j = y j)

theorem compatible_rows (key : α → Bool) (pol : Sign) (r : RowTerm α)
    (a b : α → Computation) (w : widening key a b)
    (isPos : rowsPositive key pol r = true) :
    follows Common.rowLe pol (r.eval Common.model a) (r.eval Common.model b) := by
  induction r with
  | empty => cases pol <;> exact Common.rowLe_refl _
  | var j =>
    cases pol with
    | pos => exact (w.1 j).2
    | neg =>
      have eq : a j = b j := w.2 j (by simpa [rowsPositive] using isPos)
      change Common.rowLe (b j).2 (a j).2
      exact Eq.mpr (congrArg (fun t : Computation => Common.rowLe (b j).2 t.2) eq) (Common.rowLe_refl _)
  | join x y ihx ihy =>
    cases pol with
    | pos =>
      exact fun p h => h.elim (fun hx => .inl (ihx (positive_row key x) p hx)) (fun hy => .inr (ihy (positive_row key y) p hy))
    | neg =>
      have h := (splitAnd isPos)
      exact fun p e => e.elim (fun hx => .inl (ihx h.1 p hx)) (fun hy => .inr (ihy h.2 p hy))

theorem compatible_ty (key : α → Bool) (pol : Sign) (ty : TyTerm α)
    (a b : α → Computation) (w : widening key a b)
    (isPos : valuesPositive key pol ty = true) :
    follows Common.Subtype pol (ty.eval Common.model a) (ty.eval Common.model b) := by
  induction ty generalizing pol with
  | var j =>
    cases pol with
    | pos => exact (w.1 j).1
    | neg =>
      have eq : a j = b j := w.2 j (by simpa [valuesPositive] using isPos)
      change Common.Subtype (b j).1 (a j).1
      exact Eq.mpr (congrArg (fun t : Computation => Common.Subtype (b j).1 t.1) eq)
        (Common.subtype_refl _)
  | base | top | bottom | exactEmpty => cases pol <;> exact Common.subtype_refl _
  | emptyRecord | required | recordDefault => cases isPos
  | pair x y ihx ihy =>
    have h := splitAnd isPos
    have x' := ihx pol h.1
    have y' := ihy pol h.2
    cases pol <;> exact (Common.common_pair_iff _ _ _ _).mpr ⟨x',y'⟩
  | union x y ihx ihy =>
    have h := splitAnd isPos
    have x' := ihx pol h.1
    have y' := ihy pol h.2
    cases pol <;> exact union_mono x' y'
  | inter x y ihx ihy =>
    have h := splitAnd isPos
    have x' := ihx pol h.1
    have y' := ihy pol h.2
    cases pol <;> exact inter_mono x' y'
  | record tag x y ihx ihy =>
    have h := splitAnd isPos
    have x' := ihx pol h.1
    have y' := ihy pol h.2
    cases pol <;> exact Common.common_record_mono tag x' y'
  | variant tag x ih =>
    have h := ih pol isPos
    cases pol <;> exact (Common.common_variant_iff tag _ _).mpr h
  | arrow d i t o ihd iht =>
    have h₁ := splitAnd isPos
    have h₂ := splitAnd h₁.1
    have h₃ := splitAnd h₂.1
    have dom := ihd (flip pol) h₃.1
    have ri := compatible_rows key (flip pol) i a b w h₃.2
    have ret := iht pol h₂.2
    have ro := compatible_rows key pol o a b w h₁.2
    cases pol <;> exact (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr ⟨dom,ri,ret,ro⟩

def own : Option α → Bool | .none => true | .some _ => false

def supported (body : CompTerm (Option α)) : Bool := valuesPositive own .pos body.ty

theorem open_code_mono (body : CompTerm (Option α)) (h : supported body = true)
    (γ : α → Computation) (x y : Computation) (up : Le x y) :
    Le (body.eval Common.model (extend γ x)) (body.eval Common.model (extend γ y)) := by
  have widen : widening own (extend γ x) (extend γ y) :=
    ⟨fun
      | none => up
      | some _ => comp_refl _,
      fun
      | none, absurd => nomatch absurd
      | some _, _ => rfl⟩
  exact ⟨compatible_ty own .pos body.ty _ _ widen h,
    compatible_rows own .pos body.row _ _ widen (positive_row own body.row)⟩

/-- Bounded fresh arguments can be specialized in one step; the argument
check is retained exactly. Because generalization is local, the context γ
does not change. This theorem consumes no closure/source recognizer. -/
theorem apply_bounded (body : CompTerm (Option α)) (h : supported body = true)
    (γ : α → Computation) (bounds : Computation → Prop) (down :
      ∀ {a b}, Le a b → bounds b → bounds a)
    (row : Common.Row) (x out : Computation) :
    (∃ a, bounds a ∧ readApp (fnValue a (body.eval Common.model (extend γ a)) row) x out) ↔
      bounds x ∧ Le (evalRows row (body.eval Common.model (extend γ x))) out := by
  constructor
  · rintro ⟨a,fit,application⟩
    obtain ⟨aa,below⟩ := (fixed_function _ _ _ _ _).mp application
    exact ⟨down aa fit,le_trans _ _ _
      (rows_mono (Common.rowLe_refl _) (open_code_mono body h γ x a aa)) below⟩
  · rintro ⟨fit,below⟩
    exact ⟨x,fit,(fixed_function _ _ _ _ _).mpr ⟨comp_refl _,below⟩⟩

def replaceSlot (argument : CompTerm α) : Option α → CompTerm α
  | .none => argument
  | .some i => .var i

def specialize (body : CompTerm (Option α)) (argument : CompTerm α) : CompTerm α :=
  body.subst (replaceSlot argument)

theorem substitution_at_argument (body : CompTerm (Option α)) (arg : CompTerm α)
    (γ : α → Computation) :
    (specialize body arg).eval Common.model γ =
      body.eval Common.model (extend γ (arg.eval Common.model γ)) := by
  rw [specialize,CompTerm.eval_subst]
  congr 1
  funext i
  cases i <;> rfl

end Yulang.I145.C697.Parametric
