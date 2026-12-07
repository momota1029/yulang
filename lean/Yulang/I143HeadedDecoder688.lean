import Yulang.I143HeadedLattice688

/-! The decoder tracks structural head evidence through authored syntax.
Only two differing certified heads allow a join/meet in the polarity
where plain one-sided decomposition cannot justify it. -/
namespace Yulang.I143.C688.HeadedDecoder
open Yulang.I143.C687
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C682.CaptureRestore (row row_exact)
open C684.UniversalEnvelope (Bound)
open ProducerContextual (Head)
open HeadedLattice (Heads)
open PolarMeet (Piece)

variable {n : Nat} {α : Type}
abbrev Term := TyTerm (α ⊕ Fin n)

structure View (p : Bool) (t : Term (n := n) (α := α)) where
  piece : Piece p n α
  source : piece.term = t
  head : Option {h : Head // ∀ e, Heads (piece.den e) h}

def asPolar {p : Bool} {t : Term (n := n) (α := α)} (v : View p t) :
    {p' : Piece p n α // p'.term = t} := ⟨v.piece,v.source⟩

def headMeet (a b : Piece true n α) (h j : Head) (diff : h ≠ j)
    (l : ∀ e, Heads (a.den e) h) (r : ∀ e, Heads (b.den e) j) : Piece true n α where
  term := .inter a.term b.term
  cut := .inter a.cut b.cut
  den e := HeadedLattice.meetUpper (a.den e) (b.den e) (l e) (r e) diff
  read e ls := by simp only [TyTerm.eval,a.read,b.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def headUnion (a b : Piece false n α) (h j : Head) (diff : h ≠ j)
    (l : ∀ e, Heads (a.den e) h) (r : ∀ e, Heads (b.den e) j) : Piece false n α where
  term := .union a.term b.term
  cut := .union a.cut b.cut
  den e := HeadedLattice.unionLower (a.den e) (b.den e) (l e) (r e) diff
  read e ls := by simp only [TyTerm.eval,a.read,b.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def combineMeet {l r : Term (n := n) (α := α)} (a : View true l) (b : View true r) :
    Option (View true (.inter l r)) := do
  let aa ← a.head
  let bb ← b.head
  if h : aa.1 ≠ bb.1 then
    pure ⟨headMeet a.piece b.piece aa.1 bb.1 h aa.2 bb.2,by simp only [headMeet,a.source,b.source],none⟩
  else none

def combineUnion {l r : Term (n := n) (α := α)} (a : View false l) (b : View false r) :
    Option (View false (.union l r)) := do
  let aa ← a.head
  let bb ← b.head
  if h : aa.1 ≠ bb.1 then
    pure ⟨headUnion a.piece b.piece aa.1 bb.1 h aa.2 bb.2,by simp only [headUnion,a.source,b.source],none⟩
  else none

def parse : (p : Bool) → (t : Term (n := n) (α := α)) → Option (View p t)
  | p, .arrow l ri r ro => do
    let a ← parse (!p) l
    let b ← parse p r
    match riEq : row ri, roEq : row ro with
    | some ri', some ro' =>
      pure ⟨PolarMeet.arrow a.piece b.piece ri' ro',
        by simp only [PolarMeet.arrow,a.source,b.source,row_exact ri ri' riEq,row_exact ro ro' roEq],
        some ⟨Head.arrow,fun e => HeadedLattice.arrow_heads (a.piece.den e) (b.piece.den e) _ _⟩⟩
    | _,_ => none
  | p, .variant k t => do
    let a ← parse p t
    pure ⟨PolarMeet.variant k a.piece,by simp only [PolarMeet.variant,a.source],
      some ⟨Head.variant k,fun e => HeadedLattice.variant_heads (a.piece.den e) k⟩⟩
  | p, .pair l r => do
    let a ← parse p l
    let b ← parse p r
    pure ⟨PolarMeet.pair a.piece b.piece,by simp only [PolarMeet.pair,a.source,b.source],none⟩
  | p, .inter l r =>
    match p with
    | false => do
      let a ← parse false l
      let b ← parse false r
      pure ⟨PolarMeet.inter a.piece b.piece,by simp only [PolarMeet.inter,a.source,b.source],none⟩
    | true => do combineMeet (← parse true l) (← parse true r)
  | p, .union l r =>
    match p with
    | true => do
      let a ← parse true l
      let b ← parse true r
      pure ⟨PolarMeet.union a.piece b.piece,by simp only [PolarMeet.union,a.source,b.source],none⟩
    | false => do combineUnion (← parse false l) (← parse false r)
  | p, t => (PolarMeet.fallback p t).map (fun a => ⟨a.val,a.property,none⟩)
termination_by structural _ t => t

def bound (t : Term (n := n) (α := α)) (lo : View false t) (hi : View true t)
    (e : α → Computation) : Bound (Fin n) where
  value ls := t.eval Common.model (localEnv e ls)
  lower := (lo.piece.den e).bound
  upper := (hi.piece.den e).bound
  brackets ls := by
    have hl := lo.piece.read e ls
    have hr := hi.piece.read e ls
    rw [lo.source] at hl
    rw [hi.source] at hr
    exact ⟨hl.symm ▸ (lo.piece.den e).ordered ls,hr.symm ▸ (hi.piece.den e).ordered ls⟩
  transfer d r Q := by
    constructor
    · intro all
      let tag := C681.AdaptiveTags.next (C681.AdaptiveTags.tags Q)
      let use : Fin n → Ty := fun _ => C679.NoFiniteProbes.tagged tag
      apply (lo.piece.den e).transfer d r Q tag (C681.AdaptiveTags.next_fresh _)
      have eq := lo.piece.read e use
      rw [lo.source] at eq
      change CommonFinite.ProducerLeAt Common.rowLe r Q
        (Common.observeTy d ((lo.piece.den e).value use))
      rw [← eq]
      exact all use
    · intro all
      let tag := C681.AdaptiveTags.next (C681.AdaptiveTags.tags Q)
      let use : Fin n → Ty := fun _ => C679.NoFiniteProbes.tagged tag
      apply (hi.piece.den e).transfer d r Q tag (C681.AdaptiveTags.next_fresh _)
      have eq := hi.piece.read e use
      rw [hi.source] at eq
      change CommonFinite.ProducerLeAt Common.rowLe r
        (Common.observeTy d ((hi.piece.den e).value use)) Q
      rw [← eq]
      exact all use

def closedPiece (t : Term (n := n) (α := α)) (lo : View false t) (hi : View true t) :
    C684.UniversalPiece.Piece n α where
  term := t
  pol b := if b then hi.piece.cut else lo.piece.cut
  den e := bound t lo hi e
  interp _ _ := rfl
  low e := by simp only [Bool.false_eq_true,ite_false]; exact lo.piece.cut_eq e
  hi e := by simp only [ite_true]; exact hi.piece.cut_eq e

def direct (t : Term (n := n) (α := α)) : Option {x : C684.UniversalPiece.Piece n α // x.term = t} := do
  let a ← parse false t
  let b ← parse true t
  pure ⟨closedPiece t a b,rfl⟩

def singleMeet (t : Term (n := n) (α := α)) : Option {x : C684.UniversalPiece.Piece n α // x.term = t} :=
  match t with
  | .inter (.var (.inr j)) rest => do
    let h ← parse true rest
    pure ⟨PolarMeet.meet j h.piece,by simp only [PolarMeet.meet,h.source]⟩
  | _ => none

def decode (t : Term (n := n) (α := α)) : Option {x : C684.UniversalPiece.Piece n α // x.term = t} :=
  (PolarMeet.decode t).orElse fun _ =>
    (singleMeet t).orElse fun _ =>
      (direct t).orElse fun _ => match t with
        | .inter a b => TopCellDecoder.reverseWith singleMeet a b
        | _ => none

def entry : C683.Pipeline.Entry := CertifiedCellResume.entry PolarMeet.entry decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check PolarMeet.entry decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback PolarMeet.entry decode s

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true)
    (out : CommonEffectRequestGeneration.Computation) : Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩
end Yulang.I143.C688.HeadedDecoder
