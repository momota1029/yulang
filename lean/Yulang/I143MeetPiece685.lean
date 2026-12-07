import Yulang.I143DualMeet685

namespace Yulang.I143.C685.MeetPiece
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
open Yulang.I143.C684
open DualMeet (put at_other)

variable {n : Nat} {α : Type}

/-- The original result is kept as syntax; its denotation does not change
when the repeated argument slot alone is replaced. -/
structure Independent (i : Fin n) (α : Type) where
  p : UpperContext.Piece n α
  steady : ∀ e ls t, (p.den e).value (put i ls t) = (p.den e).value ls

def commonConst {ι : Type} (c : Ty) : UpperContext.Upper ι where
  value := fun _ => c
  bound := c
  bracket _ := Common.subtype_refl _
  transfer _ _ _ all := all (fun _ => .top)

def captured (i : Fin n) (t : TyTerm α) : Independent i α where
  p := {
    term := t.rename Sum.inl
    pole := t
    den := fun e => commonConst (t.eval Common.model e)
    interp := by
      intro e ls
      rw [TyTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
      rfl
    hi := fun _ => rfl }
  steady _ _ _ := rfl

def bare (i : Fin n) : TyTerm (α ⊕ Fin n) := .var (.inr i)

def slotUpper (j : Fin n) : UpperContext.Upper (Fin n) where
  value ls := ls j
  bound := .top
  bracket ls := CommonEffectTypeNormalisation.subtype_top (ls j)
  transfer _ _ _ all := all (fun _ => .top)

def separate (i j : Fin n) (fresh : j ≠ i) : Independent i α where
  p := {
    term := bare j
    pole := .top
    den := fun _ => slotUpper j
    interp := fun _ _ => rfl
    hi := fun _ => rfl }
  steady _ ls t := at_other i j fresh ls t

def independent (i : Fin n) (t : TyTerm (α ⊕ Fin n)) :
    Option {p : Independent i α // p.p.term = t} :=
  match t with
  | .var (.inr j) => if h : j ≠ i then some ⟨separate i j h,rfl⟩ else none
  | t => match h : CaptureRestore.ty t with
      | some q => some ⟨captured i q,CaptureRestore.ty_exact t q h⟩
      | none => none

def intersection (reverse : Bool) (i : Fin n) (b : Independent i α) (ri ro : RowTerm α) :
    UpperContext.Piece n α where
  term :=
    let a := bare i
    let fn := .arrow a (ri.rename Sum.inl) b.p.term (ro.rename Sum.inl)
    if reverse then .inter fn a else .inter a fn
  pole := .arrow .bottom ri b.p.pole ro
  den e :=
    if reverse then DualMeet.flip i (b.p.den e) (b.steady e)
        (ri.eval Common.model e) (ro.eval Common.model e)
    else DualMeet.argUpper i (b.p.den e) (b.steady e)
        (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    cases reverse <;>
      simp only [Bool.false_eq_true,↓reduceIte,TyTerm.eval,RowTerm.eval_rename,b.p.interp,
        CommonEffectRequestGeneration.localEnv_comp_inl,DualMeet.argUpper,DualMeet.flip,
        DualMeet.family,DualMeet.familyFlip] <;> rfl
  hi e := by
    cases reverse <;> simp only [Bool.false_eq_true,↓reduceIte,TyTerm.eval,b.p.hi,DualMeet.argUpper,
      DualMeet.flip] <;> rfl

def build (reverse : Bool) (i j : Fin n) (ri : RowTerm (α ⊕ Fin n))
    (b : TyTerm (α ⊕ Fin n)) (ro : RowTerm (α ⊕ Fin n)) :
    Option {p : UpperContext.Piece n α //
      p.term = (if reverse then .inter (.arrow (bare j) ri b ro) (bare i)
        else .inter (bare i) (.arrow (bare j) ri b ro))} := do
  if eq : j = i then
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some r, some s =>
      let q ← independent i b
      some ⟨intersection reverse i q.val r s, by
        subst j
        cases reverse <;>
          simp only [intersection,Bool.false_eq_true,↓reduceIte,q.property,
            CaptureRestore.row_exact _ _ hi,CaptureRestore.row_exact _ _ ho]⟩
    | _,_ => none
  else none

def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : UpperContext.Piece n α // p.term = t}
  | .inter (.var (.inr i)) (.arrow (.var (.inr j)) ri b ro) => build false i j ri b ro
  | .inter (.arrow (.var (.inr j)) ri b ro) (.var (.inr i)) => build true i j ri b ro
  | _ => none

end Yulang.I143.C685.MeetPiece
