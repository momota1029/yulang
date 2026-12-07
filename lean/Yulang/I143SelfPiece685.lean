import Yulang.I143SelfResult685

namespace Yulang.I143.C685.SelfPiece
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
open Yulang.I143.C684

structure Shape (n : Nat) (α : Type) where
  reverse : Bool
  axis : Fin n
  inputRow : RowTerm α
  outputRow : RowTerm α

variable {n : Nat} {α : Type}
def Shape.term (s : Shape n α) : TyTerm (α ⊕ Fin n) :=
  let x := MeetPiece.bare s.axis
  let l := .arrow x (s.inputRow.rename Sum.inl) x (s.outputRow.rename Sum.inl)
  if s.reverse then .inter l x else .inter x l

def Shape.pole (s : Shape n α) : TyTerm α :=
  .arrow .bottom s.inputRow .top s.outputRow

def Shape.strong (s : Shape n α) : DirectionalPiece.SelectPiece n α where
  term := s.term
  pole := s.pole
  den e := SelfResult.select s.reverse s.axis (s.inputRow.eval Common.model e) (s.outputRow.eval Common.model e)
  interp e ls := by
    cases s with
    | mk rev j ri ro =>
      cases rev <;>
        simp only [Shape.term,SelfResult.select,SelfResult.family,Bool.false_eq_true,↓reduceIte,
          TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl] <;> rfl
  hi _ := rfl

def Shape.upper (s : Shape n α) : UpperContext.Piece n α where
  term := s.term
  pole := s.pole
  den e := SelfResult.upper s.reverse s.axis (s.inputRow.eval Common.model e) (s.outputRow.eval Common.model e)
  interp e ls := s.strong.interp e ls
  hi _ := rfl

def build (reverse : Bool) (i j k : Fin n) (ri ro : RowTerm (α ⊕ Fin n)) :
    Option {p : Shape n α //
      p.term = (if reverse then .inter (.arrow (MeetPiece.bare j) ri (MeetPiece.bare k) ro) (MeetPiece.bare i)
        else .inter (MeetPiece.bare i) (.arrow (MeetPiece.bare j) ri (MeetPiece.bare k) ro))} :=
  if hj : j = i then
    if hk : k = i then
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some r, some s =>
        some ⟨⟨reverse,i,r,s⟩,by
          subst j
          subst k
          cases reverse <;> simp only [Shape.term,Bool.false_eq_true,↓reduceIte,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩
      | _,_ => none
    else none
  else none

def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Shape n α // p.term = t}
  | .inter (.var (.inr i)) (.arrow (.var (.inr j)) ri (.var (.inr k)) ro) => build false i j k ri ro
  | .inter (.arrow (.var (.inr j)) ri (.var (.inr k)) ro) (.var (.inr i)) => build true i j k ri ro
  | _ => none

def select : ProbeContext.SelectDecoder n α := fun t =>
  ((parse t).map fun p => ⟨p.val.strong,p.property⟩).orElse fun _ => Coeffective.select t

def lower : ProbeContext.LowerDecoder n α := ProbeContext.lower select ProbeContext.fallbackLower

def upper : ProbeContext.UpperDecoder n α := ProbeContext.upper lower fun t =>
  ((parse t).map fun p => ⟨p.val.upper,p.property⟩).orElse fun _ => ProbeContext.fallbackUpper t

end Yulang.I143.C685.SelfPiece
