import Yulang.DemandBudget
import Yulang.DemandTrace
import Yulang.DemandPrincipal

/-!
# Eliminating let witnesses

The body is checked first. Only its trace crosses the binder. Once the
local requirements are known, the monomorphic witness is their meet,
and the polymorphic witnesses check the retained pure demands. Both
interpretations leave the same outside demands on this path.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact signedRowCheck signedRowCheck_exact)

variable {d : Nat} {K Op : Type}
local notation "M" => model d K
local notation "V" => rowView d K
local notation "C" => Comp M
local notation "T" => Ty d K

variable [DecidableEq K] {s : Op → Signature (model d K) K} {Γ : List (Binding (model d K) Op K (Fin d))}

def checkComp (a b : C) : Bool :=
  checkSigned a.1 b.1 && signedRowCheck a.2 b.2

@[simp] theorem checkComp_iff (a b : C) : checkComp a b = true ↔ Comp.le M a b := by
  rw [checkComp, Bool.and_eq_true]
  exact and_congr (checkSigned_exact a.1 b.1) (signedRowCheck_exact a.2 b.2)

def close (a : C) (body : Query C) : Query C :=
  plug body fun ds => test (ds.all (checkComp a))

theorem lookup_push (b : Binding M Op K (Fin d)) :
    BindingLookup M V s (b :: Γ) = push (BindingTyping M V s b) (BindingLookup M V s Γ) := by
  funext n c
  cases n <;> simp [BindingLookup, push]

@[simp] theorem sat_close (a : C) (body : Query C) :
    Sat (BindingLookup M V s Γ) (close a body) ↔
      Sat (BindingLookup M V s (.mono a :: Γ)) body := by
  rw [close, sat_plug, lookup_push, sat_push]
  simp only [sat_test, List.all_eq_true, checkComp_iff, BindingTyping.mono_iff]

theorem narrow_close {a b : C} {body : Query C} (le : Comp.le M a b)
    (h : Sat (BindingLookup M V s (.mono b :: Γ)) body) :
    Sat (BindingLookup M V s (.mono a :: Γ)) body := by
  rw [lookup_push, sat_push] at h ⊢
  obtain ⟨t, ht, he, hb⟩ := h
  refine ⟨t, ht, he, fun c hc => ?_⟩
  have bc := (BindingTyping.mono_iff ..).mp (hb c hc)
  exact .mono ⟨.trans le.1 bc.1, fun o ho => bc.2 o (le.2 o ho)⟩

variable (mode : Policy)

def discharge (v : Bool) (ε : Directed.Row d K) (rhs : C → Query C) (body : Query C) :
    Query C :=
  plug body fun ds => plans rhs (schedule v ε (mode.select ds))

private theorem joint (ds : List C) (a : T) :
    Subtype a (meet (mode.select ds)) ↔ ∀ p ∈ ds, Subtype a p.1 := by
  rw [le_meet, mode.all ds (Subtype a) (fun h le => .trans h le)]
  exact and_iff_right (.top _)

private theorem separate (ds : List C) (v : Expr Op K (Fin d)) :
    (∀ t ∈ mode.select ds, Typing M V s Γ v (Comp.pure M t)) ↔
      Typing M V s Γ v (Comp.pure M .top) ∧
      ∀ p ∈ ds, Typing M V s Γ v (Comp.pure M p.1) :=
  mode.all ds _ (fun h le => widen h ⟨le, row_refl _⟩)

theorem sat_discharge {v e : Expr Op K (Fin d)} {rhs : C → Query C} {body : Query C} {c : C}
    (hv : ∀ a, Sat (BindingLookup M V s Γ) (rhs a) ↔ Typing M V s Γ v a)
    (he : ∀ b, Sat (BindingLookup M V s (b :: Γ)) body ↔ Typing M V s (b :: Γ) e c) :
    Sat (BindingLookup M V s Γ) (discharge mode v.isValue c.2 rhs body) ↔
      Typing M V s Γ (.letE v e) c := by
  have step (ds : List C) :
      Sat (BindingLookup M V s Γ) (plans rhs (schedule v.isValue c.2 (mode.select ds))) ↔
        Typing M V s Γ v (meet (mode.select ds), c.2) ∨
        v.isValue = true ∧ Typing M V s Γ v (Comp.pure M .top) ∧
        ∀ p ∈ ds, Typing M V s Γ v (Comp.pure M p.1) := by
    simp only [sat_plans, hv]
    erw [schedule_iff v.isValue c.2 _ (mode.nonempty ds) (Typing M V s Γ v) (fun h le => widen h le)]
    exact or_congr_right (and_congr_right fun _ => separate mode ds v)
  unfold discharge
  rw [sat_plug]
  simp only [step]
  constructor
  · rintro ⟨t, ht, hΓ, h | ⟨val, decl, uses⟩⟩
    · refine .letComputed h ((he _).mp ?_) ⟨.refl _, row_join_least (row_refl _) (row_refl _)⟩
      rw [lookup_push, sat_push]
      refine ⟨t, ht, hΓ, fun p hp => .mono ⟨?_, row_bottom _⟩⟩
      exact (joint mode _ _).mp (.refl _) p hp
    · refine .letValue val decl ((he _).mp ?_)
      rw [lookup_push, sat_push]
      exact ⟨t, ht, hΓ, fun p hp => .poly (uses p hp) (row_bottom _)⟩
  · intro h
    cases h with
    | letComputed rhsTyped bodyTyped le =>
      have hbody := (he _).mpr (widen bodyTyped ⟨le.1,
        fun o ho => le.2 o (row_join_right _ _ o ho)⟩)
      rw [lookup_push, sat_push] at hbody
      obtain ⟨t, ht, hΓ, uses⟩ := hbody
      refine ⟨t, ht, hΓ, .inl (widen rhsTyped ⟨(joint mode _ _).mpr ?_,
        fun o ho => le.2 o (row_join_left _ _ o ho)⟩)⟩
      exact fun p hp => ((BindingTyping.mono_iff ..).mp (uses p hp)).1
    | letValue val decl bodyTyped =>
      have hbody := (he _).mpr bodyTyped
      rw [lookup_push, sat_push] at hbody
      obtain ⟨t, ht, hΓ, uses⟩ := hbody
      exact ⟨t, ht, hΓ, .inr ⟨val, widen decl ⟨.top _, row_refl _⟩,
        fun p hp => ((BindingTyping.poly_iff ..).mp (uses p hp)).1⟩⟩

/-- A conditional least computation bypasses the entire comparison among
uses. Its residual must succeed even if the body has no local demands. -/
theorem let_principal {v e : Expr Op K (Fin d)} {a c : C} {body : Query C}
    (bound : principal s v = some a)
    (he : ∀ b, Sat (BindingLookup M V s (b :: Γ)) body ↔ Typing M V s (b :: Γ) e c) :
    Typing M V s Γ (.letE v e) c ↔
      Typing M V s Γ v a ∧ RowLe a.2 c.2 ∧
      Typing M V s (.mono (Comp.pure M a.1) :: Γ) e c := by
  constructor
  · intro h
    cases h with
    | letComputed rhsTyped bodyTyped le =>
      obtain ⟨rhs, lower, row⟩ := (principal_exact bound Γ _).mp rhsTyped
      have hbody := (he _).mpr (widen bodyTyped ⟨le.1,
        fun o ho => le.2 o (row_join_right _ _ o ho)⟩)
      exact ⟨rhs, fun o ho => le.2 o (row_join_left _ _ o (row o ho)),
        (he _).mp (narrow_close (b := Comp.pure M _) ⟨lower, row_refl _⟩ hbody)⟩
    | letValue _ decl bodyTyped =>
      obtain ⟨rhs, _, row⟩ := (principal_exact bound Γ _).mp decl
      refine ⟨rhs, fun o ho => row_bottom _ o (row o ho), (he _).mp ?_⟩
      have hbody := (he _).mpr bodyTyped
      rw [lookup_push, sat_push] at hbody ⊢
      obtain ⟨t, ht, hΓ, uses⟩ := hbody
      refine ⟨t, ht, hΓ, fun p hp => ?_⟩
      have use := ((BindingTyping.poly_iff ..).mp (uses p hp)).1
      exact .mono ⟨((principal_exact bound Γ _).mp use).2.1, row_bottom _⟩
  · rintro ⟨rhs, row, hbody⟩
    exact .letComputed rhs hbody ⟨.refl _, row_join_least row (row_refl _)⟩

end Yulang.Demand
