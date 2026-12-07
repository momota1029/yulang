import Yulang.I143ScopedLower678

/-! A dual exact step for a pure existential type slot with a checked
upper bound. Remaining consumers must accept increasing this slot and
the upper expression may not refer to the slot's own value. Rows are
unchanged. Live choices and witnesses are never pulled past a binder. -/
namespace Yulang.I143.C679.ScopedUpper

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm)
open CommonEffectPolarity (goodFormula formula_ordered Ordered Directed)
open Yulang.I143.C678.ScopedLower
  (valueFree replace replace_same valueFree_replace plug plug_eval conj conj_exact flatten flatten_exact)

variable {scopes count : Nat} {α β : Type}

def positive (i : Fin count) : CommonEffectPolarity.Orientation (α ⊕ Fin count)
  | .inl _ => none
  | .inr j => if j = i then some true else none

theorem ordered_raise (i : Fin count) (env : α → Computation) (ts : Fin count → Common.Ty)
    (topBound : Common.Ty) (below : Common.Subtype (ts i) topBound) :
    Ordered (positive i) (localEnv env ts) (localEnv env (replace i topBound ts)) := by
  refine ⟨fun n => by cases n <;> rfl,?_⟩
  intro name
  cases name with
  | inl a => exact Common.equivalent_refl _
  | inr j =>
    by_cases h : j=i
    · subst j
      simpa [positive,Directed,localEnv,Core.PresenceGeneration.Comp.pure] using below
    · simpa [positive,replace,h,localEnv,Core.PresenceGeneration.Comp.pure] using
        Common.equivalent_refl (ts j)

def upperHead (i : Fin count) (bound : TyTerm (α ⊕ Fin count)) : Formula scopes (α ⊕ Fin count) :=
  .core (.tyLe (.var (.inr i)) bound)

theorem upper_exact (i : Fin count) (bound : TyTerm (α ⊕ Fin count))
    (tail : Formula scopes (α ⊕ Fin count))
    (free : valueFree i bound = true) (good : goodFormula (positive i) tail = true)
    (env : α → Computation) :
    (Formula.existsTypes count (tail.subst (plug i bound))).Holds env ↔
      (Formula.existsTypes count (.and (upperHead i bound) tail)).Holds env := by
  change (∃ ts, (tail.subst (plug i bound)).Holds (localEnv env ts)) ↔
    ∃ ts : Fin count → Common.Ty,
      Common.Subtype (ts i) (bound.eval Common.model (localEnv env ts)) ∧
      tail.Holds (localEnv env ts)
  constructor
  · rintro ⟨ts,held⟩
    let b : Common.Ty := bound.eval Common.model (localEnv env ts)
    rw [Formula.holds_subst,plug_eval] at held
    refine ⟨replace i b ts, ?_,held⟩
    have h' : Common.Subtype (replace i b ts i) b := by simpa only [replace_same] using Common.subtype_refl b
    exact (valueFree_replace i bound free env ts b).symm ▸ h'
  · rintro ⟨ts,below,held⟩
    refine ⟨ts, ?_⟩
    rw [Formula.holds_subst,plug_eval]
    exact formula_ordered tail _ _ _ (ordered_raise i env ts _ below) good held

def tryUpper : Formula scopes (α ⊕ Fin count) → Option (Formula scopes (α ⊕ Fin count))
  | .and (.core (.tyLe (.var (.inr i)) bound)) tail =>
    if valueFree i bound && goodFormula (positive i) tail
    then some (tail.subst (plug i bound))
    else none
  | _ => none

theorem tryUpper_exact (body result : Formula scopes (α ⊕ Fin count))
    (checked : tryUpper body = some result) (env : α → Computation) :
    (Formula.existsTypes count result).Holds env ↔ (Formula.existsTypes count body).Holds env := by
  unfold tryUpper at checked
  split at checked
  next i bound tail =>
    split at checked
    next h =>
      obtain rfl := Option.some.inj checked
      obtain ⟨free,good⟩ := Bool.and_eq_true_iff.mp h
      exact upper_exact i bound tail free good env
    next => contradiction
  next => contradiction

local notation "Fml" => Formula scopes (α ⊕ Fin count)

def pick (seen : List Fml) : List Fml → Option Fml
  | [] => none
  | a :: more =>
    match tryUpper (.and a (conj (seen ++ more))) with
    | some out => some out
    | none => pick (a :: seen) more

theorem pick_exact (seen todo : List Fml) (out : Fml)
    (h : pick seen todo = some out) (e : α → Computation) :
    (Formula.existsTypes count out).Holds e ↔
      (Formula.existsTypes count (conj (seen ++ todo))).Holds e := by
  induction todo generalizing seen with
  | nil => cases h
  | cons a rest ih =>
    unfold pick at h
    split at h
    next v proof =>
      obtain rfl := Option.some.inj h
      apply (tryUpper_exact _ _ proof e).trans
      change (∃ ts, _) ↔ ∃ ts, _
      apply exists_congr
      intro ts
      simp only [Formula.Holds,conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_left_comm
    next _ =>
      apply (ih (a :: seen) h).trans
      change (∃ ts, _) ↔ ∃ ts, _
      apply exists_congr
      intro ts
      simp only [conj_exact,List.mem_append,List.mem_cons,or_imp,forall_and,forall_eq]
      exact and_assoc.trans and_left_comm

def spliceFuel : Nat → Fml → Fml
  | 0, body => body
  | fuel + 1, body =>
    match pick [] (flatten body) with
    | none => body
    | some next => spliceFuel fuel next

theorem spliceFuel_exact (fuel : Nat) (body : Fml) (e : α → Computation) :
    (Formula.existsTypes count (spliceFuel fuel body)).Holds e ↔
      (Formula.existsTypes count body).Holds e := by
  induction fuel generalizing body with
  | zero => rfl
  | succ fuel ih =>
    unfold spliceFuel
    split
    next => rfl
    next next h =>
      refine (ih next).trans ((pick_exact [] (flatten body) next h e).trans ?_)
      exact exists_congr (fun locals => flatten_exact _ (localEnv e locals))

/-- Traverse the original scope tree. Existential alternatives and scope
boundaries are never fused across separate arms. -/
def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core body => .core body
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => .existsSlot (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)
  | _, .existsTypes n a => .existsTypes n (spliceFuel n (pass a))

theorem pass_exact (f : Formula scopes β) (e : β → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact exists_congr fun _ => ha _
  | forallTypes _ a ha => exact forall_congr' fun _ => ha _
  | existsTypes n a ha =>
    exact (spliceFuel_exact n (pass a) e).trans (exists_congr fun _ => ha _)

end Yulang.I143.C679.ScopedUpper
