import Yulang.I143MeetPiece685

namespace Yulang.I143.C685.MeetContext
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
open Yulang.I143.C684

private theorem at_pair (d : Nat) (a b : Ty) :
    Common.observeTy (d+1) (Common.pair a b) = .pair (Common.observeTy d a) (Common.observeTy d b) := rfl

private theorem at_variant (d l : Nat) (a : Ty) :
    Common.observeTy (d+1) (Common.variant l a) = .variant l (Common.observeTy d a) := rfl

variable {ι : Type}
private def seed : ι → Ty := fun _ => .top

def pair (a b : UpperContext.Upper ι) : UpperContext.Upper ι where
  value e := Common.pair (a.value e) (b.value e)
  bound := Common.pair a.bound b.bound
  bracket e := (Common.common_pair_iff _ _ _ _).mpr ⟨a.bracket e,b.bracket e⟩
  transfer := by
    intro d r Q all
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [at_pair] at *
      have each ls := (CovariantChannels.pair_source _ _ _ _).mp (all ls)
      exact (CovariantChannels.pair_source _ _ _ _).mpr ⟨(each seed).1,
        fun xs m => a.transfer d r _ (fun ls => (each ls).2.1 xs m),
        fun xs m => b.transfer d r _ (fun ls => (each ls).2.2 xs m)⟩

def variant (l : Nat) (a : UpperContext.Upper ι) : UpperContext.Upper ι where
  value e := Common.variant l (a.value e)
  bound := Common.variant l a.bound
  bracket e := (Common.common_variant_iff _ _ _).mpr (a.bracket e)
  transfer := by
    intro d r Q all
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [at_variant] at *
      have each ls := (CovariantChannels.variant_source _ _ _ _).mp (all ls)
      exact (CovariantChannels.variant_source _ _ _ _).mpr ⟨(each seed).1,
        fun xs m => a.transfer d r _ (fun ls => (each ls).2 xs m)⟩

variable {n : Nat} {α : Type}
abbrev Piece := UpperContext.Piece n α

def pairTerm (a b : Piece (n := n) (α := α)) : Piece (n := n) (α := α) where
  term := .pair a.term b.term
  pole := .pair a.pole b.pole
  den e := pair (a.den e) (b.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,b.interp,pair]; rfl
  hi e := by simp only [TyTerm.eval,a.hi,b.hi,pair]; rfl

def variantTerm (l : Nat) (a : Piece (n := n) (α := α)) : Piece (n := n) (α := α) where
  term := .variant l a.term
  pole := .variant l a.pole
  den e := variant l (a.den e)
  interp e ls := by simp only [TyTerm.eval,a.interp,variant]; rfl
  hi e := by simp only [TyTerm.eval,a.hi,variant]; rfl

def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece (n := n) (α := α) // p.term = t}
  | .pair a b => (do
      let a' ← parse a
      let b' ← parse b
      some (⟨pairTerm a'.val b'.val,by simp only [pairTerm,a'.property,b'.property]⟩ :
        {p : Piece (n := n) (α := α) // p.term = TyTerm.pair a b})).orElse
        fun _ => DirectionalPiece.parseUpper (.pair a b)
  | .variant l a => ((parse a).map fun b => (⟨variantTerm l b.val,
        by simp only [variantTerm,b.property]⟩ :
        {p : Piece (n := n) (α := α) // p.term = TyTerm.variant l a})).orElse
        fun _ => DirectionalPiece.parseUpper (.variant l a)
  | .arrow a ri b ro => (do
      let a' ← DirectionalPiece.parseLower a
      let b' ← parse b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some (⟨DirectionalPiece.upperFn a'.val b'.val ri' ro',
          by simp only [DirectionalPiece.upperFn,a'.property,b'.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩ :
          {p : Piece (n := n) (α := α) // p.term = TyTerm.arrow a ri b ro})
      | _,_ => none).orElse fun _ => DirectionalPiece.parseUpper (.arrow a ri b ro)
  | t => (MeetPiece.parse t).orElse fun _ => DirectionalPiece.parseUpper t
termination_by structural t => t

end Yulang.I143.C685.MeetContext
