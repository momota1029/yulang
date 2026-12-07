import Yulang.I143StrongMeet685

namespace Yulang.I143.C685.StrongPiece
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
open Yulang.I143.C684

variable {n : Nat} {α : Type}
structure Ready (i : Fin n) (α : Type) where
  b : MeetPiece.Independent i α
  reaches : ∀ e, (b.p.den e).value (fun _ => .top) = (b.p.den e).bound

def ready (i : Fin n) (t : TyTerm (α ⊕ Fin n)) :
    Option {x : Ready i α // x.b.p.term = t} :=
  match t with
  | .var (.inr j) =>
    if h : j ≠ i then some ⟨⟨MeetPiece.separate i j h,fun _ => rfl⟩,rfl⟩ else none
  | t => match h : CaptureRestore.ty t with
    | some q => some ⟨⟨MeetPiece.captured i q,fun _ => rfl⟩,CaptureRestore.ty_exact t q h⟩
    | none => none

def piece (reverse : Bool) (i : Fin n) (x : Ready i α) (ri ro : RowTerm α) :
    DirectionalPiece.SelectPiece n α where
  term := (MeetPiece.intersection reverse i x.b ri ro).term
  pole := (MeetPiece.intersection reverse i x.b ri ro).pole
  den e :=
    if reverse then StrongMeet.flipped i (x.b.p.den e) (x.b.steady e) (fun _ => .top)
      (x.reaches e) (ri.eval Common.model e) (ro.eval Common.model e)
    else StrongMeet.selector i (x.b.p.den e) (x.b.steady e) (fun _ => .top)
      (x.reaches e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    cases reverse
    · exact (MeetPiece.intersection false i x.b ri ro).interp e ls
    · exact (MeetPiece.intersection true i x.b ri ro).interp e ls
  hi e := by
    cases reverse
    · exact (MeetPiece.intersection false i x.b ri ro).hi e
    · exact (MeetPiece.intersection true i x.b ri ro).hi e

def build (reverse : Bool) (i j : Fin n) (ri : RowTerm (α ⊕ Fin n))
    (b : TyTerm (α ⊕ Fin n)) (ro : RowTerm (α ⊕ Fin n)) :
    Option {p : DirectionalPiece.SelectPiece n α //
      p.term = (if reverse then .inter (.arrow (MeetPiece.bare j) ri b ro) (MeetPiece.bare i)
        else .inter (MeetPiece.bare i) (.arrow (MeetPiece.bare j) ri b ro))} := do
  if eq : j = i then
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some r, some s =>
      let q ← ready i b
      some ⟨piece reverse i q.val r s, by
        subst j
        cases reverse <;>
          simp only [piece,MeetPiece.intersection,Bool.false_eq_true,↓reduceIte,q.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩
    | _,_ => none
  else none

def parse : (t : TyTerm (α ⊕ Fin n)) →
    Option {p : DirectionalPiece.SelectPiece n α // p.term = t}
  | .inter (.var (.inr i)) (.arrow (.var (.inr j)) ri b ro) => build false i j ri b ro
  | .inter (.arrow (.var (.inr j)) ri b ro) (.var (.inr i)) => build true i j ri b ro
  | _ => none

end Yulang.I143.C685.StrongPiece
