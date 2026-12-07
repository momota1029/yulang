import Yulang.I143FreeAxisFamily680

/-! For the deadline counterexample, the inner two occurrences share a
binder but the response's outer result need not. When its binder is
distinct we can eliminate that one dimension by variance, without
pretending we can independently vary the two occurrences of the
remaining binder. This leaves a one-variable symbolic obligation. -/
namespace Yulang.I143.C680.RepeatedPartial

open Yulang.I143.C679
open NoFiniteProbes (edge)
open Common (Ty Row Subtype arrow)
open CommonEffectTypeNormalisation (bottom_subtype)
open OrderedArrowMeet (atAxes)
open CommonEffectFormula (Formula)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I142.C677 (Declarative)

def residualArrow (ri ro : Row) (r a : Ty) : Ty :=
  arrow (edge (edge a a) .bottom) ri r ro

theorem independent_lowering (i k : Fin n) (different : i ≠ k) (ri ro : Row) (r upper : Ty) :
    (∀ ls, Subtype (atAxes i i k ri ro r ls) upper) ↔
      ∀ a, Subtype (residualArrow ri ro r a) upper := by
  constructor
  · intro all a
    let ls : Fin n → Ty := fun j => if j = i then a else .bottom
    have symmetry : k ≠ i := Ne.symm different
    simpa [atAxes,residualArrow,ls,symmetry] using all ls
  · intro bound ls
    exact Common.subtype_trans
      (ArrowJoin.arrow_mono _ _ (ArrowJoin.arrow_mono _ _ (Common.subtype_refl _)
        (bottom_subtype _)) (Common.subtype_refl _)) (bound (ls i))

structure Atom (n : Nat) (α : Type) where
  axis : Fin n
  varyingResult : Fin n
  separate : axis ≠ varyingResult
  incoming : RowTerm α
  outgoing : RowTerm α
  result : TyTerm α
  upper : TyTerm α

def Atom.sides (x : Atom n α) : TyTerm (α ⊕ Fin n) × TyTerm (α ⊕ Fin n) :=
  (AxesUpper.sourceSide x.axis x.axis x.varyingResult x.incoming x.outgoing x.result,
    x.upper.rename Sum.inl)

def Atom.source (x : Atom n α) : Formula s α :=
  .forallTypes n (.core (.tyLe x.sides.1 x.sides.2))

def Atom.compact (x : Atom n α) : Formula s α :=
  let a : TyTerm (α ⊕ Fin 1) := .var (.inr 0)
  let aa := TyTerm.arrow a .empty a .empty
  let d := TyTerm.arrow aa .empty .bottom .empty
  let inner := TyTerm.arrow d (x.incoming.rename Sum.inl)
    (x.result.rename Sum.inl) (x.outgoing.rename Sum.inl)
  .forallTypes 1 (.core (.tyLe inner (x.upper.rename Sum.inl)))

theorem Atom.exact (x : Atom n α) (e : α → Computation) :
    (x.compact (s := s)).Holds e ↔ (x.source (s := s)).Holds e := by
  unfold Atom.compact Atom.source Atom.sides AxesUpper.sourceSide
  simp only [Formula.Holds,Core.PresenceGeneration.Formula.Holds,TyTerm.eval,
    TyTerm.eval_rename,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
  have one : (∀ ls : Fin 1 → Ty, Subtype
      (residualArrow (x.incoming.eval Common.model e) (x.outgoing.eval Common.model e)
        (x.result.eval Common.model e) (ls 0)) (x.upper.eval Common.model e)) ↔
      ∀ a : Ty, Subtype
      (residualArrow (x.incoming.eval Common.model e) (x.outgoing.eval Common.model e)
        (x.result.eval Common.model e) a) (x.upper.eval Common.model e) :=
    ⟨fun all a => all (fun _ => a),fun all ls => all (ls 0)⟩
  exact one.trans (independent_lowering x.axis x.varyingResult x.separate _ _ _ _).symm

theorem actual_repeated (key : Nat) (out : Computation) :
    Declarative (FreeAxisFamily.input key 0 1) out ↔
    ∀ a, Subtype (residualArrow Common.rowEmpty (FreeAxisFamily.row key) FreeAxisFamily.unitTy a) out.1 :=
  (FreeAxisFamily.family_exact key 0 1 out).trans
    (independent_lowering 0 1 (by decide) _ _ _ _)


def recognise [DecidableEq α] (l r : TyTerm (α ⊕ Fin n)) : Option (Atom n α) :=
  match l with
  | .arrow (.arrow (.arrow (.var (.inr i)) .empty (.var (.inr j)) .empty)
      .empty (.var (.inr k)) .empty) ri t ro =>
    if i = j then
      if separate : i ≠ k then
        let x : Atom n α := ⟨i,k,separate,ri.subst AxesUpper.drop,ro.subst AxesUpper.drop,
          t.subst AxesUpper.drop,r.subst AxesUpper.drop⟩
        if (l,r) = x.sides then some x else none
      else none
    else none
  | _ => none

theorem recognise_exact [DecidableEq α] (l r : TyTerm (α ⊕ Fin n)) (x : Atom n α)
    (checked : recognise l r = some x) : (l,r) = x.sides := by
  unfold recognise at checked
  split at checked
  next i j k ri t ro =>
    split at checked
    · split at checked
      next separate =>
        dsimp only at checked
        split at checked
        next eq =>
          cases checked
          exact eq
        next => contradiction
      next => contradiction
    · contradiction
  next => contradiction

def rebuild [DecidableEq α] (n : Nat) (f : Formula s (α ⊕ Fin n)) : Formula s α :=
  match f with
  | .core (.tyLe l r) =>
    match recognise l r with
    | some x => x.compact
    | none => .forallTypes n f
  | _ => .forallTypes n f

theorem rebuild_exact [DecidableEq α] (n : Nat) (f : Formula s (α ⊕ Fin n)) (e : α → Computation) :
    (rebuild n f).Holds e ↔ (Formula.forallTypes n f).Holds e := by
  unfold rebuild
  split
  next l r =>
    split
    next x hx =>
      have same := recognise_exact l r x hx
      have el := congrArg Prod.fst same
      have er := congrArg Prod.snd same
      change l = x.sides.1 at el
      change r = x.sides.2 at er
      rw [el,er]
      exact x.exact e
    next => rfl
  next => rfl

end Yulang.I143.C680.RepeatedPartial
