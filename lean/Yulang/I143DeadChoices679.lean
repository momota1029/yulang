import Yulang.CommonEffectFormula

/-! Removal of syntactically impossible branches, including failure
wrapped inside a finite telescope. No live formula disjunction is
distributed through a quantifier, weakened, or treated as a type join. -/
namespace Yulang.I143.C679.DeadChoices

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (extend)

variable {scopes : Nat} {α : Type}

def deadCore : {β : Type} → Core.PresenceGeneration.Formula β → Bool
  | _, .bot => true
  | _, .and a b => deadCore a || deadCore b
  | _, .or a b => deadCore a && deadCore b
  | _, .existsSlot a => deadCore a
  | _, _ => false

theorem deadCore_false (f : Core.PresenceGeneration.Formula α) (h : deadCore f = true)
    (e : α → Computation) : ¬ f.Holds Common.model e := by
  induction f with
  | bot => exact id
  | top | tyLe | rowLe => contradiction
  | and a b ha hb =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fun model => ha h e model.1
    · exact fun model => hb h e model.2
  | or a b ha hb =>
    have q := Bool.and_eq_true_iff.mp h
    exact fun model => model.elim (ha q.1 e) (hb q.2 e)
  | existsSlot a ha =>
    rintro ⟨w, model⟩
    exact ha h (extend e w) model

def dead : {β : Type} → Formula scopes β → Bool
  | _, .core a => deadCore a
  | _, .rowLe _ _ => false
  | _, .and a b => dead a || dead b
  | _, .or a b => dead a && dead b
  | _, .existsSlot a => dead a
  | _, .existsTypes _ a => dead a
  | _, .forallTypes _ a => dead a

theorem dead_false (f : Formula scopes α) (h : dead f = true) (e : α → Computation) :
    ¬ f.Holds e := by
  induction f with
  | core a => exact deadCore_false a h e
  | rowLe => contradiction
  | and a b ha hb =>
    rcases Bool.or_eq_true_iff.mp h with h | h
    · exact fun model => ha h e model.1
    · exact fun model => hb h e model.2
  | or a b ha hb =>
    have q := Bool.and_eq_true_iff.mp h
    exact fun model => model.elim (ha q.1 e) (hb q.2 e)
  | existsSlot a ha =>
    rintro ⟨w, model⟩
    exact ha h _ model
  | existsTypes n a ha =>
    rintro ⟨w, model⟩
    exact ha h _ model
  | forallTypes n a ha =>
    intro model
    exact ha h _ (model (fun _ => .bottom))

def or (a b : Formula scopes α) : Formula scopes α :=
  if dead a then b else if dead b then a else .or a b

theorem or_exact (a b : Formula scopes α) (e : α → Computation) :
    (or a b).Holds e ↔ (.or a b : Formula scopes α).Holds e := by
  unfold or
  split
  next yes => exact (or_iff_right (dead_false a yes e)).symm
  next no =>
    split
    next yes => exact (or_iff_left (dead_false b yes e)).symm
    next => rfl

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core a => if deadCore a then .core .bot else .core a
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .existsTypes n a => .existsTypes n (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes α) (e : α → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core a =>
    simp only [pass]
    split
    next yes => exact ⟨False.elim, deadCore_false a yes e⟩
    next => rfl
  | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact (or_exact _ _ e).trans (or_congr (ha e) (hb e))
  | existsSlot a ha => exact exists_congr (fun _ => ha _)
  | existsTypes n a ha => exact exists_congr (fun _ => ha _)
  | forallTypes n a ha => exact forall_congr' (fun _ => ha _)

end Yulang.I143.C679.DeadChoices
