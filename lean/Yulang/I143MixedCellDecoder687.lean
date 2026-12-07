import Yulang.I143IndependentResult687

/-! Exact executable matcher for the correlated authored shape.
It never invents a missing variable or supplies a future solver choice. -/
namespace Yulang.I143.C687.MixedCellDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C679.DenseClauses (tyNames ty_congr)
open C684.UniversalPiece (Piece)
open C682.CaptureRestore (row row_exact)
open IndependentResult (bound unused write write_away)
open FreshVariantBound (cell upper)

variable {n : Nat} {α : Type}

def apart (j : Fin n) : α ⊕ Fin n → Bool
  | .inl _ => true
  | .inr k => decide (k ≠ j)

theorem stable (j : Fin n) (t : TyTerm (α ⊕ Fin n))
    (no : (tyNames t).all (apart j) = true) (e : α → Computation) (ls : Fin n → Ty) (a : Ty) :
    t.eval Common.model (localEnv e (write ls j a)) = t.eval Common.model (localEnv e ls) := by
  apply ty_congr
  intro z m
  have ok := List.all_eq_true.mp no z m
  cases z with
  | inl k => rfl
  | inr k =>
    have h : k ≠ j := of_decide_eq_true ok
    change (write ls j a k,Common.rowEmpty) = (ls k,Common.rowEmpty)
    rw [write_away ls j k h a]

theorem result_unused (j : Fin n) (B : Piece n α) (separate : (tyNames B.term).all (apart j) = true)
    (e : α → Computation) : unused j (B.den e) := by
  intro ls a
  rw [← B.interp,← B.interp]
  exact stable j B.term separate e ls a

def piece (j : Fin n) (B : Piece n α) (separate : (tyNames B.term).all (apart j) = true)
    (ri ro : RowTerm α) : Piece n α where
  term := .inter (.var (.inr j)) (.arrow (.var (.inr j)) (ri.rename Sum.inl) B.term (ro.rename Sum.inl))
  pol b := if b then .arrow .bottom ri (B.pol true) ro else .bottom
  den e := bound j (B.den e) (result_unused j B separate e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl,B.interp]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,TyTerm.eval,B.hi]; rfl

def direct (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.var (.inr k)) ri b ro) =>
    if same : k = j then do
      let B ← C684.UniversalPiece.endpoint b
      if absent : (tyNames B.val.term).all (apart j) = true then
        match hi : row ri, ho : row ro with
        | some ri', some ro' =>
          some ⟨piece j B.val absent ri' ro',by
            simp only [piece,same,B.property,row_exact ri ri' hi,row_exact ro ro' ho]⟩
        | _,_ => none
      else none
    else none
  | _ => none

private theorem comm (A B : Ty) : Common.Equivalent (.inter A B) (.inter B A) := by
  have a := (Common.common_inter_is_meet A B (.inter A B)).mp (Common.subtype_refl _)
  have b := (Common.common_inter_is_meet B A (.inter B A)).mp (Common.subtype_refl _)
  exact ⟨(Common.common_inter_is_meet B A _).mpr ⟨a.2,a.1⟩,
    (Common.common_inter_is_meet A B _).mpr ⟨b.2,b.1⟩⟩

def reversed (a b : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = .inter a b} := do
  let s ← direct (.inter b a)
  let p : Piece n α := {
    term := .inter a b
    pol := s.val.pol
    den e := C684.UniversalEnvelope.transport (s.val.den e)
      (fun ls => (TyTerm.inter a b).eval Common.model (localEnv e ls)) (fun ls => by
        rw [← s.val.interp,s.property]
        exact comm _ _)
    interp _ _ := rfl
    low := s.val.low
    hi := s.val.hi }
  pure ⟨p,rfl⟩

def decode (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (C684.UniversalPiece.endpoint t).orElse fun _ => (direct t).orElse fun _ =>
    match t with
    | .inter a b => reversed a b
    | _ => none

end Yulang.I143.C687.MixedCellDecoder
