import Yulang.DemandSymbolic

/-!
# A shared block of lambda inputs

An assignment is in de Bruijn order, with the innermost binder in slot
zero. The outermost arrow therefore consumes the last slot. Each new
abstraction is pure, while every parameter and the final body retain
their full signed effect rows.
-/
namespace Yulang.Demand.Spine

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M

def lams (n : Nat) (body : Expr Op K (Fin d)) : Expr Op K (Fin d) :=
  match n with
  | 0 => body
  | k + 1 => .lam (lams k body)

def arrow {n : Nat} (v : Fin n → C) (b : C) : C :=
  match n with
  | 0 => b
  | k + 1 =>
    Comp.pure M (Comp.arrow M (v (Fin.last k)) (arrow (fun i : Fin k => v i.castSucc) b))

/-- Inspect the captured context only when the fresh parameters alone
do not suffice. The new slots have no assumed arrow shape. -/
def directedMany (n : Nat) (ctx : Locals C) (body : Expr Op K (Fin d)) : Bool :=
  let fresh := List.replicate n false
  directedAt fresh body || directedAt (fresh ++ captured ctx) body

private theorem prepend {flags : List Bool} {Γ : List (Binding M Op K (Fin d))}
    (known : MonoPrefix flags Γ) {n : Nat} (v : Fin n → C) :
    MonoPrefix (List.replicate n false ++ flags) (((List.ofFn v).map Binding.mono) ++ Γ) := by
  induction n with
  | zero => simpa using known
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, List.ofFn_succ, List.map_cons, List.cons_append]
    exact (ih (fun i => v i.succ)).push (v 0)

variable [DecidableEq K]

theorem directedMany_least {n : Nat} (v : Fin n → C) {ctx : Locals C}
    {s : Op → Signature M K} {Γ : List (Binding M Op K (Fin d))}
    {body : Expr Op K (Fin d)}
    (h : Matches ctx Γ) (ok : directedMany n ctx body = true) :
    HasLeast s (((List.ofFn v).map Binding.mono) ++ Γ) body := by
  intro a ha
  rcases Bool.or_eq_true_iff.mp ok with plain | outer
  · have empty : MonoPrefix [] Γ := by intro i f get; simp at get
    have known := prepend empty v
    rw [List.append_nil] at known
    exact directedAt_least known plain ha
  · exact directedAt_least (prepend (captured_sound h) v) outer ha

/-- Intermediate widenings of a nested lambda can be postponed to
the outer result because the body computation is covariant. -/
theorem typing_iff (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d)))
    (n : Nat) (body : Expr Op K (Fin d)) (w : C) :
    Typing M V s Γ (lams n body) w ↔
      ∃ (v : Fin n → C) (b : C), Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body b ∧
        Comp.le M (arrow v b) w := by
  induction n generalizing Γ w with
  | zero =>
    constructor
    · intro h
      exact ⟨Fin.elim0, w, h, .refl _, row_refl _⟩
    · rintro ⟨v, b, hb, le⟩
      exact widen hb le
  | succ k ih =>
    rw [lams, Typing.lam_iff]
    constructor
    · rintro ⟨arg, res, typed, le⟩
      obtain ⟨u, b, hb, sub⟩ := (ih _ _).mp typed
      let v : Fin (k+1) → C := Fin.lastCases (motive := fun _ => C) arg u
      refine ⟨v, b, ?_, ?_⟩
      · rw [List.ofFn_succ_last, List.map_append, List.append_assoc]
        simpa only [v, Fin.lastCases_castSucc, Fin.lastCases_last, List.map_cons,
          List.map_nil, List.cons_append, List.nil_append] using hb
      · rw [arrow]
        simp only [v, Fin.lastCases_castSucc, Fin.lastCases_last]
        exact ⟨.trans (.arrow (.refl _) (row_refl _) sub.1 sub.2) le.1, le.2⟩
    · rintro ⟨v, b, hb, le⟩
      rw [List.ofFn_succ_last, List.map_append, List.append_assoc] at hb
      let u : Fin k → C := fun i => v i.castSucc
      exact ⟨v (Fin.last k), arrow u b,
        (ih _ _).mpr ⟨u, b, hb, .refl _, row_refl _⟩, le⟩

theorem shared_iff (s : Op → Signature M K) (Γ : List (Binding M Op K (Fin d)))
    (n : Nat) (body : Expr Op K (Fin d)) (uses : Plan C) :
    Shared s Γ (lams n body) uses ↔
      ∃ (v : Fin n → C) (b : C), Typing M V s (((List.ofFn v).map Binding.mono) ++ Γ) body b ∧
        Plan.Holds (BindingLookup M V s (.mono (arrow v b) :: Γ)) uses := by
  constructor
  · rintro ⟨w, typed, used⟩
    obtain ⟨v, b, hb, le⟩ := (typing_iff s Γ n body w).mp typed
    exact ⟨v, b, hb, narrow_close le used⟩
  · rintro ⟨v, b, hb, used⟩
    exact ⟨arrow v b, (typing_iff s Γ n body _).mpr ⟨v, b, hb, .refl _, row_refl _⟩, used⟩

end Yulang.Demand.Spine
