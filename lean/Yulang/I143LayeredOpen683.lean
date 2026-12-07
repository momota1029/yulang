import Yulang.I143SpinePiece683

/-! Stacked defaults are reduced compositionally only when their source
is witnessed to be an explicit open-width record. -/
namespace Yulang.I143.C683.LayeredOpen

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open ModularEnvelope (Envelope)
open SpinePiece (Piece Spine)

variable {n : Nat} {α : Type}

inductive Source (n : Nat) (α : Type) where
  | nil
  | last (l : Nat) (a : Piece n α)
  | link (l : Nat) (a : Piece n α) (rest : Source n α)
  | put (l : Nat) (source : Source n α) (fallback : TyTerm (α ⊕ Fin n))

def Source.code : Source n α → TyTerm (α ⊕ Fin n)
  | .nil => .emptyRecord
  | .last l a => .required l a.term
  | .link l a t => .record l a.term t.code
  | .put l s f => .recordDefault l s.code f

def topPiece : Piece n α := SpinePiece.reuse (.basic (.fixed .top))

def Source.normal : Source n α → Spine n α
  | .nil => .nil
  | .last l a => .last l a
  | .link l a t => .link l a t.normal
  | .put l t _ =>
    let s := t.normal
    if l ∈ s.labels then s else .link l topPiece s

theorem top_interp (e : α → Computation) (ls : Fin n → Ty) :
    (topPiece : Piece n α).term.eval Common.model (localEnv e ls) = .top := rfl

theorem Source.exact (s : Source n α) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent (s.code.eval Common.model (localEnv e ls)) (s.normal.term.eval Common.model (localEnv e ls)) := by
  induction s with
  | nil | last => exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  | link l a s ih =>
    exact ⟨Common.common_record_mono _ (Common.subtype_refl _) ih.1,
      Common.common_record_mono _ (Common.subtype_refl _) ih.2⟩
  | put l s f ih =>
    let fallback := f.eval Common.model (localEnv e ls)
    let src := s.normal.term.eval Common.model (localEnv e ls)
    have eq : src = RawFlat.concrete (FlatEnvelope.payload (s.normal.fields e) ls) := s.normal.interp e ls
    have conv := Common.common_default_congr l ih ⟨Common.subtype_refl fallback,Common.subtype_refl fallback⟩
    by_cases inLabels : l ∈ s.normal.labels
    · have has : l ∈ RawFlat.labels (FlatEnvelope.payload (s.normal.fields e) ls) := by
        rw [FlatEnvelope.labels_payload,s.normal.labels_eq]; exact inLabels
      have obs : Common.Equivalent (Common.recordDefault l src fallback) src := by
        rw [eq]; exact OpenWidthDefault.raw_present l _ has fallback
      have combined : Common.Equivalent ((Source.put l s f).code.eval Common.model (localEnv e ls)) src :=
        ⟨Common.subtype_trans conv.1 obs.1,Common.subtype_trans obs.2 conv.2⟩
      simpa only [Source.normal,ite_eq_left inLabels,src] using combined
    · have abs : l ∉ RawFlat.labels (FlatEnvelope.payload (s.normal.fields e) ls) := by
        rw [FlatEnvelope.labels_payload,s.normal.labels_eq]; exact inLabels
      have obs : Common.Equivalent (Common.recordDefault l src fallback) (Common.record l .top src) := by
        rw [eq]; exact OpenWidthDefault.raw_absent l _ abs fallback
      have combined : Common.Equivalent ((Source.put l s f).code.eval Common.model (localEnv e ls))
          (Common.record l .top src) :=
        ⟨Common.subtype_trans conv.1 obs.1,Common.subtype_trans obs.2 conv.2⟩
      rw [Source.normal,ite_eq_right inLabels]
      change Common.Equivalent _ (Common.record l .top src)
      exact combined

def Source.asPiece (s : Source n α) : Piece n α where
  term := s.code
  pol := s.normal.pol
  den e := FlatEnvelope.transport (FlatEnvelope.raw (s.normal.fields e))
    (fun ls => s.code.eval Common.model (localEnv e ls))
    (FlatEnvelope.raw (s.normal.fields e)).lower (FlatEnvelope.raw (s.normal.fields e)).upper
    (fun ls => by
      have h := s.exact e ls
      rw [s.normal.interp e ls] at h
      exact h)
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩
    ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  learned := true
  interp _ _ := rfl
  low := s.normal.low
  hi := s.normal.hi

private def older (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  SpinePiece.parse t

mutual
  def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}
    | .arrow a ri b ro => do
      let a' ← parse a
      let b' ← parse b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some ⟨SpinePiece.fn a'.val b'.val ri' ro',
          by simp only [SpinePiece.fn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
      | _,_ => none
    | .pair a b => do
      let a' ← parse a
      let b' ← parse b
      some ⟨SpinePiece.pair a'.val b'.val,by simp only [SpinePiece.pair,a'.property,b'.property]⟩
    | .variant l a => do
      let a' ← parse a
      some ⟨SpinePiece.variant l a'.val,by simp only [SpinePiece.variant,a'.property]⟩
    | .recordDefault l .exactEmpty f => do
      let f' ← parse f
      some ⟨SpinePiece.closed l f'.val,by simp only [SpinePiece.closed,f'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      some ⟨(Source.put l a'.val f).asPiece,by simp only [Source.asPiece,Source.code,a'.property]⟩
    | .record l a rest => do
      let a' ← parse a
      let rest' ← scan rest
      some ⟨(Source.link l a'.val rest'.val).asPiece,by simp only [Source.asPiece,Source.code,a'.property,rest'.property]⟩
    | .required l p => do
      let p' ← parse p
      some ⟨(Source.last l p'.val).asPiece,by simp only [Source.asPiece,Source.code,p'.property]⟩
    | t => older t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {p : Source n α // p.code = t}
    | .emptyRecord => some ⟨.nil,rfl⟩
    | .required l p => do
      let p' ← parse p
      some ⟨.last l p'.val,by simp only [Source.code,p'.property]⟩
    | .record l a tail => do
      let a' ← parse a
      let t' ← scan tail
      some ⟨.link l a'.val t'.val,by simp only [Source.code,a'.property,t'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      some ⟨.put l a'.val f,by simp only [Source.code,a'.property]⟩
    | _ => none
  termination_by structural t => t
end

end Yulang.I143.C683.LayeredOpen
