import Yulang.I143ScopedLower678
import Yulang.CommonEffectUniversalArms

/-! Several lower comparisons into the *same* existential value can be
replaced by the union of their sources. This operation does not merge
variables, witnesses from separate scopes, or branches of a disjunction. -/
namespace Yulang.I143.C679.JoinSplice

open Yulang.I143.C678.ScopedLower
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm)
open CommonEffectUniversalArms (union_le_iff)

variable {scopes n : Nat} {α β : Type}
local notation "Fml" => Formula scopes (α ⊕ Fin n)

def lowerFor (i : Fin n) : Fml → Option (TyTerm (α ⊕ Fin n))
  | .core (.tyLe lb (.var (.inr j))) => if j = i then some lb else none
  | _ => none

theorem lowerFor_exact (i : Fin n) (f : Fml) (lb : TyTerm (α ⊕ Fin n))
    (h : lowerFor i f = some lb) : f = head (scopes := scopes) i lb := by
  unfold lowerFor at h
  split at h
  next x j =>
    split at h
    next same =>
      subst j
      cases h
      rfl
    next => contradiction
  next => contradiction

def gather (i : Fin n) (lb : TyTerm (α ⊕ Fin n)) :
    List Fml → TyTerm (α ⊕ Fin n) × List Fml
  | [] => (lb, [])
  | f :: rest =>
    match lowerFor i f with
    | some extra => gather i (.union lb extra) rest
    | none =>
      let p := gather i lb rest
      (p.1, f :: p.2)

theorem gather_exact (i : Fin n) (lb : TyTerm (α ⊕ Fin n)) (todo : List Fml)
    (e : (α ⊕ Fin n) → Computation) :
    (head (scopes := scopes) i (gather i lb todo).1).Holds e ∧ (conj (gather i lb todo).2).Holds e ↔
      (head (scopes := scopes) i lb).Holds e ∧ (conj todo).Holds e := by
  induction todo generalizing lb with
  | nil => rfl
  | cons f rest ih =>
    unfold gather
    split
    next extra h =>
      rw [ih, lowerFor_exact i f extra h]
      change Common.Subtype (.union (lb.eval Common.model e) (extra.eval Common.model e))
        (e (.inr i)).1 ∧ (conj rest).Holds e ↔
          Common.Subtype (lb.eval Common.model e) (e (.inr i)).1 ∧
          (Common.Subtype (extra.eval Common.model e) (e (.inr i)).1 ∧ (conj rest).Holds e)
      exact (and_congr (union_le_iff _ _ _) Iff.rfl).trans and_assoc
    next _ =>
      change (head (scopes := scopes) i (gather i lb rest).1).Holds e ∧
        (f.Holds e ∧ (conj (gather i lb rest).2).Holds e) ↔
          (head (scopes := scopes) i lb).Holds e ∧ (f.Holds e ∧ (conj rest).Holds e)
      rw [and_left_comm, ih lb, and_left_comm]

def pickJoined (seen : List Fml) : List Fml → Option Fml
  | [] => none
  | f :: todo =>
    let next := match f with
      | .core (.tyLe lb (.var (.inr i))) =>
        let p := gather i lb (seen ++ todo)
        trySplice (.and (head (scopes := scopes) i p.1) (conj p.2))
      | _ => none
    match next with
    | some out => some out
    | none => pickJoined (f :: seen) todo

private theorem joined_next_exact (seen todo : List Fml) (f out : Fml)
    (h : (match f with
      | .core (.tyLe lb (.var (.inr i))) =>
        let p := gather i lb (seen ++ todo)
        trySplice (.and (head (scopes := scopes) i p.1) (conj p.2))
      | _ => none) = some out) (e : α → Computation) :
    (Formula.existsTypes n out).Holds e ↔
      (Formula.existsTypes n (.and f (conj (seen ++ todo)))).Holds e := by
  split at h
  next lb i =>
    refine (trySplice_exact _ _ h e).trans ?_
    exact exists_congr (fun ts => gather_exact i lb (seen ++ todo) (localEnv e ts))
  next => contradiction

theorem pickJoined_exact (seen todo : List Fml) (out : Fml)
    (h : pickJoined seen todo = some out) (e : α → Computation) :
    (Formula.existsTypes n out).Holds e ↔
      (Formula.existsTypes n (conj (seen ++ todo))).Holds e := by
  induction todo generalizing seen with
  | nil => cases h
  | cons f rest ih =>
    unfold pickJoined at h
    dsimp only at h
    split at h
    next result found =>
      obtain rfl := Option.some.inj h
      refine (joined_next_exact seen rest f result found e).trans ?_
      apply exists_congr
      intro ts
      simp only [Formula.Holds,conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_left_comm
    next _ =>
      refine (ih (f :: seen) h).trans ?_
      apply exists_congr
      intro ts
      simp only [conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_assoc.trans and_left_comm

def splice (fuel : Nat) (body : Fml) : Fml :=
  match fuel with
  | 0 => body
  | fuel + 1 =>
    match pickJoined [] (flatten body) with
    | none => body
    | some next => splice fuel next

theorem splice_exact (fuel : Nat) (body : Fml) (e : α → Computation) :
    (Formula.existsTypes n (splice fuel body)).Holds e ↔ (Formula.existsTypes n body).Holds e := by
  induction fuel generalizing body with
  | zero => rfl
  | succ fuel ih =>
    unfold splice
    split
    next => rfl
    next next found =>
      refine (ih next).trans ((pickJoined_exact [] (flatten body) next found e).trans ?_)
      exact exists_congr (fun ts => flatten_exact _ (localEnv e ts))

def dropWidth : Core.PresenceGeneration.Formula β → Core.PresenceGeneration.Formula β
  | .tyLe .exactEmpty .emptyRecord => .top
  | a => a

theorem dropWidth_exact (f : Core.PresenceGeneration.Formula β) (e : β → Computation) :
    (dropWidth f).Holds Common.model e ↔ f.Holds Common.model e := by
  unfold dropWidth
  split
  · exact iff_of_true True.intro Common.exactEmpty_below_width
  · rfl

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core a => .core (dropWidth a)
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .existsTypes n a => .existsTypes n (splice n (pass a))
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core a => exact dropWidth_exact a e
  | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr (fun _ => ha _)
  | existsTypes n a ha => exact (splice_exact n (pass a) e).trans (exists_congr (fun _ => ha _))
  | forallTypes n a ha => exact forall_congr' (fun _ => ha _)

/-- Splitting a union in the *source type of one comparison* is exact.
It is not a change to formula disjunction or to a target union. -/
def splitType : TyTerm β → TyTerm β → Core.PresenceGeneration.Formula β
  | .union a b, out => .and (splitType a out) (splitType b out)
  | .exactEmpty, .emptyRecord => .top
  | .base a, .base b => if a = b then .top else .tyLe (.base a) (.base b)
  | a, b => .tyLe a b

theorem splitType_exact (a b : TyTerm β) (e : β → Computation) :
    (splitType a b).Holds Common.model e ↔
      Common.Subtype (a.eval Common.model e) (b.eval Common.model e) := by
  induction a generalizing b with
  | union a c ha hc =>
    change ((splitType a b).Holds Common.model e ∧ (splitType c b).Holds Common.model e) ↔ _
    exact (and_congr (ha b) (hc b)).trans (union_le_iff _ _ _).symm
  | exactEmpty =>
    cases b <;> try rfl
    exact iff_of_true True.intro Common.exactEmpty_below_width
  | base a =>
    cases b <;> try rfl
    rename_i b
    change (if a = b then .top else .tyLe (.base a) (.base b) :
      Core.PresenceGeneration.Formula β).Holds Common.model e ↔ _
    split
    next h =>
      subst b
      exact iff_of_true True.intro (Common.subtype_refl _)
    next => rfl
  | _ => rfl

def cleanCore : {β : Type} → Core.PresenceGeneration.Formula β → Core.PresenceGeneration.Formula β
  | _, .and a b => .and (cleanCore a) (cleanCore b)
  | _, .or a b => .or (cleanCore a) (cleanCore b)
  | _, .existsSlot a => .existsSlot (cleanCore a)
  | _, .tyLe a b => splitType a b
  | _, a => a

theorem cleanCore_exact (f : Core.PresenceGeneration.Formula β) (e : β → Computation) :
    (cleanCore f).Holds Common.model e ↔ f.Holds Common.model e := by
  induction f with
  | top | bot | rowLe => rfl
  | tyLe a b => exact splitType_exact a b e
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr (fun _ => ha _)

/-- The literal comparison can be exposed by splicing, so inspect again
after the substitution and factoring passes. This does not identify empty
record with the width type in any other position. -/
def clean : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core a => .core (cleanCore a)
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (clean a) (clean b)
  | _, .or a b => .or (clean a) (clean b)
  | _, .existsSlot a => .existsSlot (clean a)
  | _, .existsTypes n a => .existsTypes n (clean a)
  | _, .forallTypes n a => .forallTypes n (clean a)

theorem clean_exact (f : Formula scopes β) (e : β → Computation) :
    (clean f).Holds e ↔ f.Holds e := by
  induction f with
  | core a => exact cleanCore_exact a e
  | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr (fun _ => ha _)
  | existsTypes n a ha => exact exists_congr (fun _ => ha _)
  | forallTypes n a ha => exact forall_congr' (fun _ => ha _)

end Yulang.I143.C679.JoinSplice
