import Yulang.I143ConcreteEnvelope681
import Yulang.I143RepeatedResidual680

/-! Exact rewrite of the compact repeated-axis residual. Capture is
confirmed by rebuilding both full endpoints. Other quantified shapes
and live branches are not merged, and no row is guessed. -/
namespace Yulang.I143.C681.EnvelopeRewrite

open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C680

structure Atom (α : Type) where
  incoming : RowTerm α
  outgoing : RowTerm α
  result : TyTerm α
  upper : TyTerm α

def Atom.sides (x : Atom α) : TyTerm (α ⊕ Fin 1) × TyTerm (α ⊕ Fin 1) :=
  let a : TyTerm (α ⊕ Fin 1) := .var (.inr 0)
  let b := TyTerm.arrow (TyTerm.arrow a .empty a .empty) .empty .bottom .empty
  (.arrow b (x.incoming.rename Sum.inl) (x.result.rename Sum.inl) (x.outgoing.rename Sum.inl),
    x.upper.rename Sum.inl)

def Atom.reduced (x : Atom α) : Formula s α :=
  let d := TyTerm.arrow (.arrow .bottom .empty .top .empty) .empty .bottom .empty
  .core (.tyLe (.arrow d x.incoming x.result x.outgoing) x.upper)

def Atom.original (x : Atom α) : Formula s α :=
  .forallTypes 1 (.core (.tyLe x.sides.1 x.sides.2))

theorem Atom.exact (x : Atom α) (e : α → Computation) :
    (x.reduced (s := s)).Holds e ↔ (x.original (s := s)).Holds e := by
  unfold Atom.reduced Atom.original Atom.sides
  simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,TyTerm.eval_rename,
    RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
  refine (ConcreteEnvelope.least _ _ _ _).symm.trans ?_
  exact ⟨fun all ls => all (ls 0),fun all a => all (fun _ => a)⟩

def detect [DecidableEq α] (l r : TyTerm (α ⊕ Fin 1)) : Option (Atom α) :=
  match l with
  | .arrow (.arrow (.arrow (.var (.inr _)) .empty (.var (.inr _)) .empty)
      .empty .bottom .empty) incoming result outgoing =>
    let data : Atom α := ⟨incoming.subst AxesUpper.drop,outgoing.subst AxesUpper.drop,
      result.subst AxesUpper.drop,r.subst AxesUpper.drop⟩
    if (l,r) = data.sides then some data else none
  | _ => none

theorem detect_exact [DecidableEq α] (l r : TyTerm (α ⊕ Fin 1)) (x : Atom α) (found : detect l r = some x) :
    (l,r) = x.sides := by
  unfold detect at found
  split at found
  next i j ri t ro =>
    dsimp only at found
    split at found
    next eq =>
      cases found
      exact eq
    next => contradiction
  next => contradiction

def rebuild [DecidableEq α] : (n : Nat) → Formula s (α ⊕ Fin n) → Formula s α
  | 1, .core (.tyLe l r) =>
    match detect l r with
    | some x => x.reduced
    | none => .forallTypes 1 (.core (.tyLe l r))
  | n, f => .forallTypes n f

theorem rebuild_exact [DecidableEq α] (n : Nat) (f : Formula s (α ⊕ Fin n)) (e : α → Computation) :
    (rebuild n f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  unfold rebuild
  split
  next l r =>
    split
    next x found =>
      have all := detect_exact l r x found
      have el := congrArg Prod.fst all
      have er := congrArg Prod.snd all
      change l = x.sides.1 at el
      change r = x.sides.2 at er
      rw [el,er]
      exact x.exact e
    next => rfl
  next => rfl

def pass : {α : Type} → [DecidableEq α] → Formula s α → Formula s α
  | _, _, .core f => .core f
  | _, _, .rowLe l r => .rowLe l r
  | _, _, .and l r => .and (pass l) (pass r)
  | _, _, .or l r => .or (pass l) (pass r)
  | _, _, .existsSlot f => .existsSlot (pass f)
  | _, _, .existsTypes n f => .existsTypes n (pass f)
  | _, _, .forallTypes n f => rebuild n (pass f)

theorem pass_exact : {α : Type} → (d : DecidableEq α) → (f : Formula s α) →
    (e : α → Computation) → (@pass s α d f).Holds e ↔ f.Holds e
  | _, _, .core _, _ | _, _, .rowLe .., _ => Iff.rfl
  | _, d, .and l r, e => and_congr (pass_exact d l e) (pass_exact d r e)
  | _, d, .or l r, e => or_congr (pass_exact d l e) (pass_exact d r e)
  | _, d, .existsSlot f, _ => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance f _)
  | _, d, .existsTypes _ f, _ => by
    letI := d
    exact exists_congr (fun _ => pass_exact inferInstance f _)
  | _, d, .forallTypes n f, e => by
    letI := d
    exact (rebuild_exact n (pass f) e).trans (forall_congr' (fun _ => pass_exact inferInstance f _))

end Yulang.I143.C681.EnvelopeRewrite
