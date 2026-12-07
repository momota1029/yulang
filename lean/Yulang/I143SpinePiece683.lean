import Yulang.I143ClosedRewrite683
import Yulang.I143FlatEnvelope683

/-! Compositional, proof-carrying recognition. The source syntax, including
the spelling of a required field and the unused fallback, is reconstructed. -/
namespace Yulang.I143.C683.SpinePiece

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open ModularEnvelope (Envelope)

variable {n : Nat} {α : Type}

structure Piece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pol : Bool → TyTerm α
  den : (α → Computation) → Envelope (Fin n)
  learned : Bool
  interp : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  low : ∀ e, (pol false).eval Common.model e = (den e).lower
  hi : ∀ e, (pol true).eval Common.model e = (den e).upper

def reuse (s : ClosedRewrite.Shape n α) : Piece n α where
  term := s.encode
  pol := s.extreme
  den := fun e => s.denote e
  learned := false
  interp := s.encode_exact
  low e := s.extreme_exact e false
  hi e := s.extreme_exact e true

def fn (a b : Piece n α) (ri ro : RowTerm α) : Piece n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  pol k := .arrow (a.pol (!k)) ri (b.pol k) ro
  den e := (a.den e).fn (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  learned := a.learned || b.learned
  interp e ls := by
    simp only [TyTerm.eval,a.interp,b.interp,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl,Envelope.fn]
    rfl
  low e := by simp only [Bool.not_false,TyTerm.eval,Envelope.fn,a.hi,b.low]; rfl
  hi e := by simp only [Bool.not_true,TyTerm.eval,Envelope.fn,a.low,b.hi]; rfl

def pair (a b : Piece n α) : Piece n α where
  term := .pair a.term b.term
  pol k := .pair (a.pol k) (b.pol k)
  den e := (a.den e).pair (b.den e)
  learned := a.learned || b.learned
  interp e ls := by simp only [TyTerm.eval,a.interp,b.interp,Envelope.pair]; rfl
  low e := by simp only [TyTerm.eval,Envelope.pair,a.low,b.low]; rfl
  hi e := by simp only [TyTerm.eval,Envelope.pair,a.hi,b.hi]; rfl

def variant (l : Nat) (a : Piece n α) : Piece n α where
  term := .variant l a.term
  pol k := .variant l (a.pol k)
  den e := (a.den e).variant l
  learned := a.learned
  interp e ls := by simp only [TyTerm.eval,a.interp,Envelope.variant]; rfl
  low e := by simp only [TyTerm.eval,Envelope.variant,a.low]; rfl
  hi e := by simp only [TyTerm.eval,Envelope.variant,a.hi]; rfl

def closed (l : Nat) (p : Piece n α) : Piece n α where
  term := .recordDefault l .exactEmpty p.term
  pol k := .recordDefault l .exactEmpty (p.pol k)
  den e := (p.den e).defaultClosed l
  learned := p.learned
  interp e ls := by simp only [TyTerm.eval,p.interp,Envelope.defaultClosed]; rfl
  low e := by simp only [TyTerm.eval,Envelope.defaultClosed,p.low]; rfl
  hi e := by simp only [TyTerm.eval,Envelope.defaultClosed,p.hi]; rfl

inductive Spine (n : Nat) (α : Type) where
  | nil
  | last : Nat → Piece n α → Spine n α
  | link : Nat → Piece n α → Spine n α → Spine n α

def Spine.term : Spine n α → TyTerm (α ⊕ Fin n)
  | .nil => .emptyRecord
  | .last l p => .required l p.term
  | .link l p tail => .record l p.term tail.term

def Spine.pol (k : Bool) : Spine n α → TyTerm α
  | .nil => .emptyRecord
  | .last l p => .required l (p.pol k)
  | .link l p tail => .record l (p.pol k) (tail.pol k)

def Spine.fields (e : α → Computation) : Spine n α → List (Nat × Envelope (Fin n))
  | .nil => []
  | .last l p => [(l,p.den e)]
  | .link l p tail => (l,p.den e)::tail.fields e

def Spine.labels : Spine n α → List Nat
  | .nil => []
  | .last l _ => [l]
  | .link l _ tail => l :: tail.labels

theorem Spine.labels_eq (s : Spine n α) (e : α → Computation) :
    RawFlat.labels (s.fields e) = s.labels := by
  induction s with
  | nil | last => rfl
  | link l _ _ ih => exact congrArg (List.cons l) ih

theorem Spine.interp (s : Spine n α) (e : α → Computation) (ls : Fin n → Ty) :
    s.term.eval Common.model (localEnv e ls) = (FlatEnvelope.raw (s.fields e)).value ls := by
  rw [FlatEnvelope.raw_value]
  induction s with
  | nil => rfl
  | last l p => simp only [Spine.term,Spine.fields,TyTerm.eval,List.map_cons,List.map_nil,RawFlat.concrete,p.interp]; rfl
  | link l p s ih =>
    simp only [Spine.term,Spine.fields,TyTerm.eval,List.map_cons,RawFlat.concrete,p.interp,ih]
    rfl

theorem Spine.low (s : Spine n α) (e : α → Computation) :
    (s.pol false).eval Common.model e = (FlatEnvelope.raw (s.fields e)).lower := by
  rw [FlatEnvelope.raw_lower]
  induction s with
  | nil => rfl
  | last l p => simp only [Spine.pol,Spine.fields,TyTerm.eval,List.map_cons,List.map_nil,RawFlat.concrete,p.low]; rfl
  | link l p s ih => simp only [Spine.pol,Spine.fields,TyTerm.eval,List.map_cons,RawFlat.concrete,p.low,ih]; rfl

theorem Spine.hi (s : Spine n α) (e : α → Computation) :
    (s.pol true).eval Common.model e = (FlatEnvelope.raw (s.fields e)).upper := by
  rw [FlatEnvelope.raw_upper]
  induction s with
  | nil => rfl
  | last l p => simp only [Spine.pol,Spine.fields,TyTerm.eval,List.map_cons,List.map_nil,RawFlat.concrete,p.hi]; rfl
  | link l p s ih => simp only [Spine.pol,Spine.fields,TyTerm.eval,List.map_cons,RawFlat.concrete,p.hi,ih]; rfl

def spine (s : Spine n α) : Piece n α where
  term := s.term
  pol := s.pol
  den e := FlatEnvelope.raw (s.fields e)
  learned := true
  interp := s.interp
  low := s.low
  hi := s.hi

def present (l : Nat) (s : Spine n α) (found : l ∈ s.labels) (f : TyTerm (α ⊕ Fin n)) : Piece n α where
  term := .recordDefault l s.term f
  pol := s.pol
  den e := FlatEnvelope.defaultPresent l (s.fields e) (by rw [s.labels_eq]; exact found)
    (fun ls => f.eval Common.model (localEnv e ls))
  learned := true
  interp e ls := by simp only [TyTerm.eval,s.interp,FlatEnvelope.defaultPresent,FlatEnvelope.transport]; rfl
  low := s.low
  hi := s.hi

def missing (l : Nat) (s : Spine n α) (absent : l ∉ s.labels) (f : TyTerm (α ⊕ Fin n)) : Piece n α where
  term := .recordDefault l s.term f
  pol k := .record l .top (s.pol k)
  den e := FlatEnvelope.defaultMissing l (s.fields e) (by rw [s.labels_eq]; exact absent)
    (fun ls => f.eval Common.model (localEnv e ls))
  learned := true
  interp e ls := by simp only [TyTerm.eval,s.interp,FlatEnvelope.defaultMissing,FlatEnvelope.transport]; rfl
  low e := by simp only [TyTerm.eval,s.low,FlatEnvelope.defaultMissing,FlatEnvelope.transport]; rfl
  hi e := by simp only [TyTerm.eval,s.hi,FlatEnvelope.defaultMissing,FlatEnvelope.transport]; rfl

private def old (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  (ClosedRewrite.Shape.parse t).map (fun old => ⟨reuse old.val,old.property⟩)

mutual
  def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}
    | .arrow a ri b ro => do
      let a' ← parse a
      let b' ← parse b
      match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
      | some ri', some ro' =>
        some ⟨fn a'.val b'.val ri' ro',
          by simp only [fn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
      | _,_ => none
    | .pair a b => do
      let a' ← parse a
      let b' ← parse b
      some ⟨pair a'.val b'.val,by simp only [pair,a'.property,b'.property]⟩
    | .variant l a => do
      let a' ← parse a
      some ⟨variant l a'.val,by simp only [variant,a'.property]⟩
    | .recordDefault l .exactEmpty f => do
      let f' ← parse f
      some ⟨closed l f'.val,by simp only [closed,f'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      if h : l ∈ a'.val.labels then some ⟨present l a'.val h f,by simp only [present,a'.property]⟩
      else some ⟨missing l a'.val h f,by simp only [missing,a'.property]⟩
    | .record l a rest => do
      let a' ← parse a
      let rest' ← scan rest
      some ⟨spine (.link l a'.val rest'.val),by simp only [spine,Spine.term,a'.property,rest'.property]⟩
    | .required l p => do
      let p' ← parse p
      some ⟨spine (.last l p'.val),by simp only [spine,Spine.term,p'.property]⟩
    | t => old t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {p : Spine n α // p.term = t}
    | .emptyRecord => some ⟨.nil,rfl⟩
    | .required l p => do
      let p' ← parse p
      some ⟨.last l p'.val,by simp only [Spine.term,p'.property]⟩
    | .record l a tail => do
      let a' ← parse a
      let t' ← scan tail
      some ⟨.link l a'.val t'.val,by simp only [Spine.term,a'.property,t'.property]⟩
    | _ => none
  termination_by structural t => t
end

end Yulang.I143.C683.SpinePiece
