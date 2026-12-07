import Yulang.I143StrongPiece685

namespace Yulang.I143.C685.Coeffective
open Common (Ty)
open Core.PresenceGeneration (TyTerm)
open Yulang.I143.C682
open Yulang.I143.C684

private theorem at_pair (d : Nat) (a b : Ty) :
    Common.observeTy (d+1) (Common.pair a b) = .pair (Common.observeTy d a) (Common.observeTy d b) := rfl
private theorem at_variant (d l : Nat) (a : Ty) :
    Common.observeTy (d+1) (Common.variant l a) = .variant l (Common.observeTy d a) := rfl

variable {ι : Type}
private def seed : ι → Ty := fun _ => .top
def pair (a b : Directional.Lower ι) : Directional.Lower ι where
  value e := Common.pair (a.value e) (b.value e)
  bound := Common.pair a.bound b.bound
  bracket e := (Common.common_pair_iff _ _ _ _).mpr ⟨a.bracket e,b.bracket e⟩
  transfer := by
    intro d r Q all
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [at_pair] at *
      have each ls := (CovariantChannels.pair_target _ _ _ _).mp (all ls)
      exact (CovariantChannels.pair_target _ _ _ _).mpr ⟨(each seed).1,
        a.transfer d r _ (fun ls => (each ls).2.1),
        b.transfer d r _ (fun ls => (each ls).2.2)⟩

def variant (l : Nat) (a : Directional.Lower ι) : Directional.Lower ι where
  value e := Common.variant l (a.value e)
  bound := Common.variant l a.bound
  bracket e := (Common.common_variant_iff _ _ _).mpr (a.bracket e)
  transfer := by
    intro d r Q all
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [at_variant] at *
      have each ls := (CovariantChannels.variant_target _ _ _ _).mp (all ls)
      exact (CovariantChannels.variant_target _ _ _ _).mpr ⟨(each seed).1,
        a.transfer d r _ (fun ls => (each ls).2)⟩

variable {n : Nat} {α : Type}
abbrev Lo := DirectionalPiece.LowerPiece n α
abbrev Hi := UpperContext.Piece n α

def pairTerm (a b : Lo (n := n) (α := α)) : Lo (n := n) (α := α) where
  term := .pair a.term b.term
  pole := .pair a.pole b.pole
  den e := pair (a.den e) (b.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,b.interp,pair]; rfl
  low e := by simp only [TyTerm.eval,a.low,b.low,pair]; rfl

def variantTerm (l : Nat) (a : Lo (n := n) (α := α)) : Lo (n := n) (α := α) where
  term := .variant l a.term
  pole := .variant l a.pole
  den e := variant l (a.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,variant]; rfl
  low e := by simp only [TyTerm.eval,a.low,variant]; rfl

def select (t : TyTerm (α ⊕ Fin n)) : Option {p : DirectionalPiece.SelectPiece n α // p.term = t} :=
  (StrongPiece.parse t).orElse fun _ => DirectionalPiece.select t

def lower : (t : TyTerm (α ⊕ Fin n)) → Option {p : Lo (n := n) (α := α) // p.term = t}
  | .pair a b => (do
      let a' ← lower a
      let b' ← lower b
      some (⟨pairTerm a'.val b'.val,by simp only [pairTerm,a'.property,b'.property]⟩ :
        {p : Lo (n := n) (α := α) // p.term = TyTerm.pair a b})).orElse
        fun _ => DirectionalPiece.parseLower (.pair a b)
  | .variant l a => ((lower a).map fun b => (⟨variantTerm l b.val,
        by simp only [variantTerm,b.property]⟩ :
        {p : Lo (n := n) (α := α) // p.term = TyTerm.variant l a})).orElse
        fun _ => DirectionalPiece.parseLower (.variant l a)
  | .arrow a ri b ro => (do
      let a' ← select a
      let b' ← lower b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some (⟨DirectionalPiece.lowerFn a'.val b'.val ri' ro',
          by simp only [DirectionalPiece.lowerFn,a'.property,b'.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩ :
          {p : Lo (n := n) (α := α) // p.term = TyTerm.arrow a ri b ro})
      | _,_ => none).orElse fun _ => DirectionalPiece.parseLower (.arrow a ri b ro)
  | t => DirectionalPiece.parseLower t
termination_by structural t => t

def upper : (t : TyTerm (α ⊕ Fin n)) → Option {p : Hi (n := n) (α := α) // p.term = t}
  | .pair a b => (do
      let a' ← upper a
      let b' ← upper b
      some (⟨MeetContext.pairTerm a'.val b'.val,
        by simp only [MeetContext.pairTerm,a'.property,b'.property]⟩ :
        {p : Hi (n := n) (α := α) // p.term = TyTerm.pair a b})).orElse
        fun _ => MeetContext.parse (.pair a b)
  | .variant l a => ((upper a).map fun b => (⟨MeetContext.variantTerm l b.val,
        by simp only [MeetContext.variantTerm,b.property]⟩ :
        {p : Hi (n := n) (α := α) // p.term = TyTerm.variant l a})).orElse
        fun _ => MeetContext.parse (.variant l a)
  | .arrow a ri b ro => (do
      let a' ← lower a
      let b' ← upper b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some (⟨DirectionalPiece.upperFn a'.val b'.val ri' ro',
          by simp only [DirectionalPiece.upperFn,a'.property,b'.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩ :
          {p : Hi (n := n) (α := α) // p.term = TyTerm.arrow a ri b ro})
      | _,_ => none).orElse fun _ => MeetContext.parse (.arrow a ri b ro)
  | t => MeetContext.parse t
termination_by structural t => t

end Yulang.I143.C685.Coeffective
