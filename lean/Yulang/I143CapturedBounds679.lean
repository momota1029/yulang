import Yulang.I143DenseClauses679
import Yulang.I143ScopedLower678

/-! A type comparison whose *every actual name* is already captured can
be factored out of an inner existential. Choices and universal scopes
are barriers. Capture includes both components of the computation. -/
namespace Yulang.I143.C679.CapturedBounds

open Core.PresenceGeneration (TyTerm CompTerm extend)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.I143.C678.ScopedLower (conj conj_exact)

variable {scopes : Nat} {α β : Type}

abbrev View (β α : Type) := β → Option α
def Agrees (v : View β α) (actual : β → Computation) (e : α → Computation) : Prop :=
  ∀ x y, v x = some y → actual x = e y

def sub (v : View β α) (x : β) : CompTerm α :=
  match v x with
  | some a => .var a
  | none => .pure .bottom

def lower (v : View β α) (t : TyTerm β) : Option (TyTerm α) :=
  if (DenseClauses.tyNames t).all (fun x => (v x).isSome) then some (t.subst (sub v)) else none

theorem lower_exact (v : View β α) (actual : β → Computation) (e : α → Computation)
    (h : Agrees v actual e) (t : TyTerm β) (z : TyTerm α) (accepted : lower v t = some z) :
    z.eval Common.model e = t.eval Common.model actual := by
  unfold lower at accepted
  split at accepted
  next good =>
    obtain rfl := Option.some.inj accepted
    rw [TyTerm.eval_subst]
    apply DenseClauses.ty_congr
    intro x hx
    have present := List.all_eq_true.mp good x hx
    cases hx : v x with
    | none => simp [hx] at present
    | some y => simpa only [sub,hx,CompTerm.eval_var] using (h x y hx).symm
  next => contradiction

def extract (v : View β α) : Formula scopes β → Option (Formula scopes α)
  | .core (.tyLe a b) => (lower v a).bind fun x => (lower v b).map fun y => .core (.tyLe x y)
  | _ => none

theorem extract_exact (v : View β α) (actual : β → Computation) (e : α → Computation)
    (agreement : Agrees v actual e) (f : Formula scopes β) (g : Formula scopes α)
    (h : extract v f = some g) : f.Holds actual ↔ g.Holds e := by
  unfold extract at h
  split at h
  next a b =>
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff] at h
    obtain ⟨x,hx,y,hy,rfl⟩ := h
    simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,
      lower_exact _ _ _ agreement _ _ hx,lower_exact _ _ _ agreement _ _ hy]
  next => contradiction

def slot (v : View β α) : View (Option β) α
  | none => none
  | some n => v n

def tel (v : View β α) : View (β ⊕ Fin n) α
  | .inl x => v x
  | .inr _ => none

structure Parts (scopes : Nat) (β α : Type) where
  bounds : List (Formula scopes α)
  rest : Formula scopes β

def leaf (v : View β α) (f : Formula scopes β) : Parts scopes β α :=
  match extract v f with
  | none => ⟨[],f⟩
  | some g => ⟨[g],.core .top⟩

def factor : {β : Type} → View β α → Formula scopes β → Parts scopes β α
  | _, v, .and a b =>
    let l := factor v a
    let r := factor v b
    ⟨l.bounds ++ r.bounds,.and l.rest r.rest⟩
  | _, v, .existsSlot a =>
    let p := factor (slot v) a
    ⟨p.bounds,.existsSlot p.rest⟩
  | _, v, .existsTypes n a =>
    let p := factor (tel v) a
    ⟨p.bounds,.existsTypes n p.rest⟩
  | _, v, a => leaf v a

theorem leaf_exact (v : View β α) (actual : β → Computation) (e : α → Computation)
    (h : Agrees v actual e) (f : Formula scopes β) :
    f.Holds actual ↔ (conj (leaf v f).bounds).Holds e ∧ (leaf v f).rest.Holds actual := by
  unfold leaf
  split
  next => simp [conj,Formula.Holds,Core.PresenceGeneration.Formula.Holds]
  next g found =>
    simpa [conj,Formula.Holds,Core.PresenceGeneration.Formula.Holds] using
      extract_exact v actual e h f g found

theorem slot_agrees (v : View β α) (actual : β → Computation) (e : α → Computation)
    (h : Agrees v actual e) (w : Computation) : Agrees (slot v) (extend actual w) e := by
  intro x y hxy
  cases x with
  | none => contradiction
  | some x => exact h _ _ hxy

theorem tel_agrees (v : View β α) (actual : β → Computation) (e : α → Computation)
    (h : Agrees v actual e) (w : Fin n → Common.Ty) : Agrees (tel v) (localEnv actual w) e := by
  intro x y hxy
  cases x with
  | inl x => exact h _ _ hxy
  | inr x => contradiction

theorem factor_exact (f : Formula scopes β) (v : View β α) (actual : β → Computation)
    (e : α → Computation) (h : Agrees v actual e) :
    f.Holds actual ↔ (conj (factor v f).bounds).Holds e ∧ (factor v f).rest.Holds actual := by
  induction f with
  | and a b ha hb =>
    simp only [factor,Formula.Holds,conj_exact,List.mem_append,or_imp,forall_and]
    simpa only [conj_exact] using ((and_congr (ha v actual h) (hb v actual h)).trans and_and_and_comm)
  | existsSlot f ih =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun x => ih (slot v) (extend actual x) (slot_agrees _ _ _ h x))).trans
      ⟨fun ⟨x,top,rest⟩ => ⟨top,x,rest⟩,fun ⟨top,x,rest⟩ => ⟨x,top,rest⟩⟩
  | existsTypes n f ih =>
    simp only [factor,Formula.Holds]
    exact (exists_congr (fun x => ih (tel v) (localEnv actual x) (tel_agrees _ _ _ h x))).trans
      ⟨fun ⟨x,top,rest⟩ => ⟨top,x,rest⟩,fun ⟨top,x,rest⟩ => ⟨x,top,rest⟩⟩
  | core | rowLe | or | forallTypes => exact leaf_exact _ _ _ h _

def pullSlot (f : Formula scopes (Option α)) : Formula scopes α :=
  let p := factor (slot some) f
  .and (conj p.bounds) (.existsSlot p.rest)

theorem pullSlot_exact (f : Formula scopes (Option α)) (e : α → Computation) :
    (pullSlot f).Holds e ↔ (Formula.existsSlot f).Holds e := by
  have each (w : Computation) := factor_exact f (slot some) (extend e w) e
    (slot_agrees some e e (fun _ _ eq => congrArg e (Option.some.inj eq)) w)
  exact ⟨fun ⟨a,w,b⟩ => ⟨w,(each w).mpr ⟨a,b⟩⟩,fun ⟨w,h⟩ =>
    let h' := (each w).mp h
    ⟨h'.1,w,h'.2⟩⟩

def pullTypes (f : Formula scopes (α ⊕ Fin n)) : Formula scopes α :=
  let p := factor (tel some) f
  .and (conj p.bounds) (.existsTypes n p.rest)

theorem pullTypes_exact (f : Formula scopes (α ⊕ Fin n)) (e : α → Computation) :
    (pullTypes f).Holds e ↔ (Formula.existsTypes n f).Holds e := by
  have each (w : Fin n → Common.Ty) := factor_exact f (tel some) (localEnv e w) e
    (tel_agrees some e e (fun _ _ eq => congrArg e (Option.some.inj eq)) w)
  exact ⟨fun ⟨a,w,b⟩ => ⟨w,(each w).mpr ⟨a,b⟩⟩,fun ⟨w,h⟩ =>
    let h' := (each w).mp h
    ⟨h'.1,w,h'.2⟩⟩

def pass : {β : Type} → Formula scopes β → Formula scopes β
  | _, .core a => .core a
  | _, .rowLe a b => .rowLe a b
  | _, .and a b => .and (pass a) (pass b)
  | _, .or a b => .or (pass a) (pass b)
  | _, .existsSlot a => pullSlot (pass a)
  | _, .existsTypes _ a => pullTypes (pass a)
  | _, .forallTypes n a => .forallTypes n (pass a)

theorem pass_exact (f : Formula scopes α) (e : α → Computation) :
    (pass f).Holds e ↔ f.Holds e := by
  induction f with
  | core | rowLe => rfl
  | and a b ha hb => exact and_congr (ha e) (hb e)
  | or a b ha hb => exact or_congr (ha e) (hb e)
  | existsSlot a ha => exact (pullSlot_exact _ e).trans (exists_congr (fun x => ha (extend e x)))
  | existsTypes n a ha => exact (pullTypes_exact _ e).trans (exists_congr (fun x => ha (localEnv e x)))
  | forallTypes n a ha => exact forall_congr' (fun x => ha (localEnv e x))

end Yulang.I143.C679.CapturedBounds
