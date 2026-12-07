import Yulang.I143ScopedLower678

/-! Greatest-value substitution in an existential *computation* slot.
The chosen value replaces only its value projection; its actual
existential row remains shared in every consumer. -/
namespace Yulang.I143.C679.ComputationUpper
open Core.PresenceGeneration (TyTerm RowTerm CompTerm extend)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open CommonEffectPolarity (Orientation Ordered Directed goodFormula formula_ordered)
open Yulang.I143.C678.ScopedLower (conj conj_exact flatten flatten_exact)

variable {scopes : Nat} {α : Type}

def free : TyTerm (Option α) → Bool
  | .var n => n.isSome
  | .top | .bottom | .base _ | .emptyRecord | .exactEmpty => true
  | .pair a b | .union a b | .inter a b | .record _ a b | .recordDefault _ a b
  | .arrow a _ b _ => free a && free b
  | .required _ a | .variant _ a => free a

theorem free_eval (a : TyTerm (Option α)) (yes : free a = true) (e : α → Computation)
    (x y : Common.Ty) (row : Common.Row) :
    a.eval Common.model (extend e (x,row)) = a.eval Common.model (extend e (y,row)) := by
  induction a with
  | var n => cases n <;> first | contradiction | rfl
  | arrow a ri b ro ha hb =>
    have ab := Bool.and_eq_true_iff.mp yes
    have eqRow (r : RowTerm (Option α)) :
        r.eval Common.model (extend e (x,row)) = r.eval Common.model (extend e (y,row)) :=
      CommonEffectRowQuantifiers.rowTerm_congr _ _ _ (fun n => by cases n <;> rfl)
    simp only [TyTerm.eval,ha ab.1,hb ab.2,eqRow]
  | _ => simp_all only [free,TyTerm.eval,Bool.and_eq_true]

def plug (b : TyTerm (Option α)) : Option α → CompTerm (Option α)
  | none => ⟨b,.var none⟩
  | some a => .var (some a)

theorem plug_eval (b : TyTerm (Option α)) (e : α → Computation) (x : Computation) :
    (fun a => (plug b a).eval Common.model (extend e x)) =
      extend e (b.eval Common.model (extend e x),x.2) := by
  funext n
  cases n <;> rfl

def orientation : Orientation (Option α)
  | none => some true
  | some _ => none

theorem ordered (e : α → Computation) (x : Computation) (v : Common.Ty)
    (below : Common.Subtype x.1 v) : Ordered orientation (extend e x) (extend e (v,x.2)) := by
  refine ⟨fun n => by cases n <;> rfl,?_⟩
  intro n
  cases n with
  | none => exact below
  | some a => exact Common.equivalent_refl _

def head (bound : TyTerm (Option α)) : Formula scopes (Option α) :=
  .core (.tyLe (.var none) bound)

theorem exact_slot (bound : TyTerm (Option α)) (tail : Formula scopes (Option α))
    (independent : free bound = true) (accepted : goodFormula orientation tail = true)
    (e : α → Computation) :
    (Formula.existsSlot (tail.subst (plug bound))).Holds e ↔
      (Formula.existsSlot (.and (head bound) tail)).Holds e := by
  change (∃ x, (tail.subst (plug bound)).Holds (extend e x)) ↔
      ∃ x : Computation, Common.Subtype x.1 (bound.eval Common.model (extend e x)) ∧ tail.Holds (extend e x)
  constructor
  · rintro ⟨⟨x,row⟩,held⟩
    let value := bound.eval Common.model (extend e (x,row))
    rw [Formula.holds_subst,plug_eval] at held
    refine ⟨(value,row),?_,held⟩
    change Common.Subtype value (bound.eval Common.model (extend e (value,row)))
    rw [← free_eval bound independent e x value row]
    exact Common.subtype_refl _
  · rintro ⟨x,below,tailHeld⟩
    refine ⟨x,?_⟩
    rw [Formula.holds_subst,plug_eval]
    exact formula_ordered tail _ _ _ (ordered e x _ below) accepted tailHeld

def trySlot : Formula scopes (Option α) → Option (Formula scopes (Option α))
  | .and (.core (.tyLe (.var none) bound)) tail =>
    if free bound && goodFormula orientation tail then some (tail.subst (plug bound)) else none
  | _ => none

theorem trySlot_exact (before after : Formula scopes (Option α))
    (yes : trySlot before = some after) (e : α → Computation) :
    (Formula.existsSlot after).Holds e ↔ (Formula.existsSlot before).Holds e := by
  unfold trySlot at yes
  split at yes
  next bound tail =>
    split at yes
    next checks =>
      cases yes
      have both := Bool.and_eq_true_iff.mp checks
      exact exact_slot bound tail both.1 both.2 e
    next => contradiction
  next => contradiction

local notation "Fml" => Formula scopes (Option α)

def pick (seen : List Fml) : List Fml → Option Fml
  | [] => none
  | f :: more =>
    match trySlot (.and f (conj (seen ++ more))) with
    | some out => some out
    | none => pick (f :: seen) more

theorem pick_exact (seen todo : List Fml) (out : Fml)
    (h : pick seen todo = some out) (e : α → Computation) :
    (Formula.existsSlot out).Holds e ↔ (Formula.existsSlot (conj (seen ++ todo))).Holds e := by
  induction todo generalizing seen with
  | nil => cases h
  | cons a rest ih =>
    unfold pick at h
    split at h
    next v proof =>
      obtain rfl := Option.some.inj h
      apply (trySlot_exact _ _ proof e).trans
      change (∃ x, _) ↔ ∃ x, _
      apply exists_congr
      intro x
      simp only [Formula.Holds,conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_left_comm
    next _ =>
      apply (ih (a :: seen) h).trans
      change (∃ x, _) ↔ ∃ x, _
      apply exists_congr
      intro x
      simp only [conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_assoc.trans and_left_comm

def atSlot (f : Fml) : Fml := (pick [] (flatten f)).getD f

theorem atSlot_exact (f : Fml) (e : α → Computation) :
    (Formula.existsSlot (atSlot f)).Holds e ↔ (Formula.existsSlot f).Holds e := by
  unfold atSlot
  cases p : pick [] (flatten f) with
  | none => rfl
  | some next =>
    exact (pick_exact [] (flatten f) next p e).trans
      (exists_congr (fun x => flatten_exact _ (extend e x)))

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core a => .core a
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (atSlot (pass a))
  | _, .existsTypes n a => .existsTypes n (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes α) (e : α → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact (atSlot_exact _ e).trans (exists_congr (fun x => ha (extend e x)))
  | existsTypes n a ha => exact exists_congr (fun _ => ha _)
  | forallTypes n a ha => exact forall_congr' (fun _ => ha _)

end Yulang.I143.C679.ComputationUpper
