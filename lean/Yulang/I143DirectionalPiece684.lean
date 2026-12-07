import Yulang.I143Directional684

namespace Yulang.I143.C684.DirectionalPiece
open C683 Directional
open Common (Ty Subtype)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682
variable {n : Nat} {α : Type}

structure SelectPiece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pole : TyTerm α
  den : (α → Computation) → Selector (Fin n)
  interp : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  hi : ∀ e, pole.eval Common.model e = (den e).bound

structure LowerPiece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pole : TyTerm α
  den : (α → Computation) → Lower (Fin n)
  interp : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  low : ∀ e, pole.eval Common.model e = (den e).bound

def selectTag (p : SpinePiece.Piece n α) : SelectPiece n α where
  term := p.term
  pole := p.pol true
  den e := Selector.fromTag (p.den e)
  interp := p.interp
  hi := p.hi

def lowerBound (p : UniversalPiece.Piece n α) : LowerPiece n α where
  term := p.term
  pole := p.pol false
  den e := Lower.fromBound (p.den e)
  interp := p.interp
  low := p.low

private def bare (i : Fin n) : TyTerm (α ⊕ Fin n) := .var (.inr i)

def unionAbsorb (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) : TyTerm (α ⊕ Fin n) :=
  if side then .union p (bare i) else .union (bare i) p

def interAbsorb (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) : TyTerm (α ⊕ Fin n) :=
  if side then .inter p (bare i) else .inter (bare i) p

theorem union_attained (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) (e : α → Computation) :
    Subtype .top ((unionAbsorb side i p).eval Common.model (localEnv e (fun (_ : Fin n) => .top))) := by
  cases side
  · change Subtype .top (.union .top (p.eval Common.model (localEnv e (fun _ => .top))))
    exact ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).1
  · change Subtype .top (.union (p.eval Common.model (localEnv e (fun _ => .top))) .top)
    exact ((Common.common_union_is_join _ _ _).mp (Common.subtype_refl _)).2

theorem inter_attained (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) (e : α → Computation) :
    Subtype ((interAbsorb side i p).eval Common.model (localEnv e (fun (_ : Fin n) => .bottom))) .bottom := by
  cases side
  · change Subtype (.inter .bottom (p.eval Common.model (localEnv e (fun _ => .bottom)))) .bottom
    exact ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).1
  · change Subtype (.inter (p.eval Common.model (localEnv e (fun _ => .bottom))) .bottom) .bottom
    exact ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2

def absorbUpper (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) : SelectPiece n α where
  term := unionAbsorb side i p
  pole := .top
  den e := Selector.achieved
    (fun ls => (unionAbsorb side i p).eval Common.model (localEnv e ls)) .top (fun _ => .top)
    (fun _ => CommonEffectTypeNormalisation.subtype_top _) (union_attained side i p e)
  interp _ _ := rfl
  hi _ := rfl

def absorbLower (side : Bool) (i : Fin n) (p : TyTerm (α ⊕ Fin n)) : LowerPiece n α where
  term := interAbsorb side i p
  pole := .bottom
  den e := Lower.achieved
    (fun ls => (interAbsorb side i p).eval Common.model (localEnv e ls)) .bottom (fun _ => .bottom)
    (fun _ => CommonEffectTypeNormalisation.bottom_subtype _) (inter_attained side i p e)
  interp _ _ := rfl
  low _ := rfl

def lowerFn (a : SelectPiece n α) (b : LowerPiece n α) (ri ro : RowTerm α) : LowerPiece n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  pole := .arrow a.pole ri b.pole ro
  den e := arrowLower (a.den e) (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,a.interp,b.interp,RowTerm.eval_rename,arrowLower,
      CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl
  low e := by simp only [TyTerm.eval,arrowLower,a.hi,b.low]; rfl

def upperFn (a : LowerPiece n α) (b : UpperContext.Piece n α)
    (ri ro : RowTerm α) : UpperContext.Piece n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  pole := .arrow a.pole ri b.pole ro
  den e := arrowUpper (a.den e) (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,a.interp,b.interp,RowTerm.eval_rename,arrowUpper,
      CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl
  hi e := by simp only [TyTerm.eval,arrowUpper,a.low,b.hi]; rfl

def select : (t : TyTerm (α ⊕ Fin n)) → Option {p : SelectPiece n α // p.term = t}
  | .union (.var (.inr i)) a => some ⟨absorbUpper false i a,rfl⟩
  | .union a (.var (.inr i)) => some ⟨absorbUpper true i a,rfl⟩
  | t => (OptionalParser.parse t).map fun p => ⟨selectTag p.val,p.property⟩

private def baseLower (t : TyTerm (α ⊕ Fin n)) : Option {p : LowerPiece n α // p.term = t} :=
  (UniversalParser.parse t).map fun p => ⟨lowerBound p.val,p.property⟩

def parseLower : (t : TyTerm (α ⊕ Fin n)) → Option {p : LowerPiece n α // p.term = t}
  | .inter (.var (.inr i)) a => some ⟨absorbLower false i a,rfl⟩
  | .inter a (.var (.inr i)) => some ⟨absorbLower true i a,rfl⟩
  | .arrow a ri b ro => (do
    let a' ← select a
    let b' ← parseLower b
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some ri', some ro' =>
      some (⟨lowerFn a'.val b'.val ri' ro',
        by simp only [lowerFn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩ :
          {p : LowerPiece n α // p.term = TyTerm.arrow a ri b ro})
    | _,_ => none).orElse fun _ => baseLower (.arrow a ri b ro)
  | t => baseLower t
termination_by structural t => t

def parseUpper : (t : TyTerm (α ⊕ Fin n)) → Option {p : UpperContext.Piece n α // p.term = t}
  | .arrow a ri b ro => (do
    let a' ← parseLower a
    let b' ← parseUpper b
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some ri', some ro' =>
      some (⟨upperFn a'.val b'.val ri' ro',
        by simp only [upperFn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩ :
          {p : UpperContext.Piece n α // p.term = TyTerm.arrow a ri b ro})
    | _,_ => none).orElse fun _ => OpenParser.parseUpper (.arrow a ri b ro)
  | t => OpenParser.parseUpper t
termination_by structural t => t

end Yulang.I143.C684.DirectionalPiece
