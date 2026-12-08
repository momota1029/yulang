import Yulang.I145RowRegularTransportC697

/-! Equivariance of the existing CompTerm language under row transforms that
preserve empty and joins. Named rows need to be fixed separately when
using it as a public code; the transported free computation may have
arbitrary nested regular value type, including legacy graphs. -/
namespace Yulang.I145.C697.RowSymmetry

open Common (Row rowLe rowEmpty rowJoin)
open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)

def CompPair (f : Row → Row) (a b : Computation) : Prop :=
  TyPair f a.1 b.1 ∧ b.2 = f a.2

theorem transport_comp (f : Row → Row) (a : Computation) :
    ∃ b, CompPair f a b := by
  obtain ⟨ct,h⟩ := transport_type f a.1
  exact ⟨(ct,f a.2),h,rfl⟩

theorem comp_sub_pair (f : Row → Row) (inv : ∀ r, f (f r) = r)
    (order : ∀ a b, rowLe (f a) (f b) ↔ rowLe a b)
    {a a' b b' : Computation} (left : CompPair f a a') (right : CompPair f b b') :
    Comp.le Common.model a' b' ↔ Comp.le Common.model a b := by
  refine and_congr (subtype_pair f inv order left.1 right.1) ?_
  change rowLe a'.2 b'.2 ↔ rowLe a.2 b.2
  rw [left.2,right.2]
  exact order _ _

theorem row_code (f : Row → Row) (empty : f rowEmpty = rowEmpty)
    (join : ∀ a b, f (rowJoin a b) = rowJoin (f a) (f b))
    (ρ σ : α → Computation) (moves : ∀ i, CompPair f (ρ i) (σ i))
    (r : RowTerm α) :
    r.eval Common.model σ = f (r.eval Common.model ρ) := by
  induction r with
  | var a => exact (moves a).2
  | empty => exact empty.symm
  | join l r hl hr =>
    change rowJoin (l.eval Common.model σ) (r.eval Common.model σ) =
      f (rowJoin (l.eval Common.model ρ) (r.eval Common.model ρ))
    exact (congr (congrArg rowJoin hl) hr).trans (join _ _).symm

theorem ty_code (f : Row → Row) (empty : f rowEmpty = rowEmpty)
    (join : ∀ a b, f (rowJoin a b) = rowJoin (f a) (f b))
    (ρ σ : α → Computation) (moves : ∀ i, CompPair f (ρ i) (σ i))
    (t : TyTerm α) : TyPair f (t.eval Common.model ρ) (t.eval Common.model σ) := by
  induction t with
  | var a => exact (moves a).1
  | base | top | bottom | exactEmpty | emptyRecord => intro _; rfl
  | union a b ha hb => intro d; exact congr (congrArg CommonFinite.Ty.union (ha d)) (hb d)
  | inter a b ha hb => intro d; exact congr (congrArg CommonFinite.Ty.inter (ha d)) (hb d)
  | pair a b ha hb =>
    intro d; cases d with
    | zero => rfl
    | succ d => exact congr (congrArg CommonFinite.Ty.pair (ha d)) (hb d)
  | required k a ih =>
    intro d; cases d with
    | zero => rfl
    | succ d => exact congrArg (fun t => CommonFinite.Ty.record k t .emptyRecord) (ih d)
  | record k a b ha hb =>
    intro d; cases d with
    | zero => exact congrArg (CommonFinite.Ty.record k .bottom) (hb 0)
    | succ d => exact congr (congrArg (CommonFinite.Ty.record k) (ha d)) (hb (d+1))
  | recordDefault k a b ha hb =>
    intro d; cases d with
    | zero => exact congrArg (CommonFinite.Ty.record k .bottom) (ha 0)
    | succ d => exact congr (congrArg (CommonFinite.Ty.recordDefault k) (ha (d+1))) (hb d)
  | variant tag a ih =>
    intro d; cases d with
    | zero => rfl
    | succ d => exact congrArg (CommonFinite.Ty.variant tag) (ih d)
  | arrow a i b o ha hb =>
    have rowIn := row_code f empty join ρ σ moves i
    have rowOut := row_code f empty join ρ σ moves o
    intro d
    cases d with
    | zero =>
      exact congr (congrArg (fun x y => CommonFinite.Ty.arrow .bottom x .bottom y) rowIn) rowOut
    | succ d =>
      exact congr (congr (congr (congrArg CommonFinite.Ty.arrow (ha d)) rowIn) (hb d)) rowOut

theorem code_pair (f : Row → Row) (empty : f rowEmpty = rowEmpty)
    (join : ∀ a b, f (rowJoin a b) = rowJoin (f a) (f b))
    (ρ σ : α → Computation) (moves : ∀ i, CompPair f (ρ i) (σ i))
    (c : CompTerm α) :
    CompPair f (c.eval Common.model ρ) (c.eval Common.model σ) :=
  ⟨ty_code f empty join ρ σ moves c.ty,row_code f empty join ρ σ moves c.row⟩

end Yulang.I145.C697.RowSymmetry
