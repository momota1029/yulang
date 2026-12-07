import Yulang.I143WidthEnvelope683
import Yulang.I143LayeredOpen683

/-! A normalized explicit record layout retains a literal open/closed
tail. When a missing field is known absent, unlike open width, its
fallback is parsed and carried in the chosen concrete bounds. -/
namespace Yulang.I143.C683.WidthPiece

open Yulang.I143.C682
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm)
open ModularEnvelope (Envelope)
open SpinePiece (Piece)

variable {n : Nat} {α : Type}

def makeRaw (closed : Bool) : List (Nat × TyTerm α) → TyTerm α
  | [] => if closed then .exactEmpty else .emptyRecord
  | (l,p)::xs => .record l p (makeRaw closed xs)

theorem raw_interp (closed : Bool) (e : α → Computation) (xs : List (Nat × TyTerm α)) :
    (makeRaw closed xs).eval Common.model e =
      WidthRaw.concrete closed (xs.map fun (l,p) => (l,p.eval Common.model e)) := by
  induction xs with
  | nil => cases closed <;> rfl
  | cons row xs ih =>
    cases row
    simp only [makeRaw,TyTerm.eval,List.map_cons,WidthRaw.concrete,ih]
    rfl

structure Layout (n : Nat) (α : Type) where
  closed : Bool
  rows : List (Nat × Piece n α)

def Layout.labels (p : Layout n α) := RawFlat.labels p.rows
def Layout.cells (p : Layout n α) (e : α → Computation) : List (Nat × Envelope (Fin n)) :=
  p.rows.map fun (l,a) => (l,a.den e)
def Layout.push (p : Layout n α) (l : Nat) (a : Piece n α) : Layout n α :=
  ⟨p.closed,(l,a)::p.rows⟩
def Layout.den (p : Layout n α) (e : α → Computation) : Envelope (Fin n) :=
  WidthEnvelope.raw p.closed (p.cells e)

def Layout.pol (p : Layout n α) (k : Bool) : TyTerm α :=
  makeRaw p.closed (p.rows.map fun (l,a) => (l,a.pol k))

theorem Layout.low (p : Layout n α) (e : α → Computation) :
    (p.pol false).eval Common.model e = (p.den e).lower := by
  unfold Layout.pol Layout.den Layout.cells
  rw [raw_interp,WidthEnvelope.raw_lower]
  congr 1
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨l,a⟩ _
  exact congrArg (Prod.mk l) (a.low e)

theorem Layout.hi (p : Layout n α) (e : α → Computation) :
    (p.pol true).eval Common.model e = (p.den e).upper := by
  unfold Layout.pol Layout.den Layout.cells
  rw [raw_interp,WidthEnvelope.raw_upper]
  congr 1
  rw [List.map_map,List.map_map]
  apply List.map_congr_left
  rintro ⟨l,a⟩ _
  exact congrArg (Prod.mk l) (a.hi e)

def Layout.payload (p : Layout n α) (e : α → Computation) (ls : Fin n → Ty) : List (Nat × Ty) :=
  p.rows.map fun (l,a) => (l,(a.den e).value ls)

theorem Layout.value (p : Layout n α) (e : α → Computation) (ls : Fin n → Ty) :
    (p.den e).value ls = WidthRaw.concrete p.closed (p.payload e ls) := by
  unfold Layout.den Layout.cells Layout.payload
  rw [WidthEnvelope.raw_value,List.map_map]
  rfl

theorem Layout.labels_payload (p : Layout n α) (e : α → Computation) (ls : Fin n → Ty) :
    RawFlat.labels (p.payload e ls) = p.labels := RawFlat.labels_map (fun a : Piece n α => (a.den e).value ls) p.rows

structure Source (n : Nat) (α : Type) where
  code : TyTerm (α ⊕ Fin n)
  normal : Layout n α
  view : ∀ e ls, Common.Equivalent (code.eval Common.model (localEnv e ls)) ((normal.den e).value ls)

def nil (closed : Bool) : Source n α where
  code := if closed then .exactEmpty else .emptyRecord
  normal := ⟨closed,[]⟩
  view _ _ := by cases closed <;> exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def last (l : Nat) (a : Piece n α) : Source n α where
  code := .required l a.term
  normal := ⟨false,[(l,a)]⟩
  view e ls := by
    have h := a.interp e ls
    change Common.Equivalent (Common.required l (a.term.eval Common.model (localEnv e ls)))
      (Common.required l ((a.den e).value ls))
    rw [h]; exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def link (l : Nat) (a : Piece n α) (s : Source n α) : Source n α where
  code := .record l a.term s.code
  normal := s.normal.push l a
  view e ls := by
    have h := a.interp e ls
    have v := s.view e ls
    change Common.Equivalent (Common.record l (a.term.eval Common.model (localEnv e ls)) (s.code.eval Common.model (localEnv e ls)))
      (Common.record l ((a.den e).value ls) ((s.normal.den e).value ls))
    rw [h]
    exact ⟨Common.common_record_mono l (Common.subtype_refl _) v.1,
      Common.common_record_mono l (Common.subtype_refl _) v.2⟩

private theorem move (s : Source n α) (l : Nat) (f : TyTerm (α ⊕ Fin n)) (e : α → Computation) (ls : Fin n → Ty) :
    Common.Equivalent ((TyTerm.recordDefault l s.code f).eval Common.model (localEnv e ls))
      (Common.recordDefault l ((s.normal.den e).value ls) (f.eval Common.model (localEnv e ls))) :=
  Common.common_default_congr l (s.view e ls) ⟨Common.subtype_refl _,Common.subtype_refl _⟩

def present (l : Nat) (s : Source n α) (f : TyTerm (α ⊕ Fin n)) (seen : l ∈ s.normal.labels) : Source n α where
  code := .recordDefault l s.code f
  normal := s.normal
  view e ls := by
    have step := move s l f e ls
    have mem : l ∈ RawFlat.labels (s.normal.payload e ls) := by rw [s.normal.labels_payload]; exact seen
    have next := WidthDefault.raw_present s.normal.closed l (s.normal.payload e ls) mem
      (f.eval Common.model (localEnv e ls))
    rw [s.normal.value e ls] at step ⊢
    exact ⟨Common.subtype_trans step.1 next.1,Common.subtype_trans next.2 step.2⟩

def missingOpen (l : Nat) (s : Source n α) (f : TyTerm (α ⊕ Fin n)) (abs : l ∉ s.normal.labels)
    (mode : s.normal.closed = false) : Source n α where
  code := .recordDefault l s.code f
  normal := s.normal.push l LayeredOpen.topPiece
  view e ls := by
    have step := move s l f e ls
    have missing : l ∉ RawFlat.labels (s.normal.payload e ls) := by rw [s.normal.labels_payload]; exact abs
    have next := WidthDefault.raw_missing_open l (s.normal.payload e ls) missing (f.eval Common.model (localEnv e ls))
    change Common.Equivalent _ (Common.record l .top ((s.normal.den e).value ls))
    rw [s.normal.value e ls,mode] at step ⊢
    exact ⟨Common.subtype_trans step.1 next.1,Common.subtype_trans next.2 step.2⟩

def missingClosed (l : Nat) (s : Source n α) (f : Piece n α) (abs : l ∉ s.normal.labels)
    (mode : s.normal.closed = true) : Source n α where
  code := .recordDefault l s.code f.term
  normal := s.normal.push l f
  view e ls := by
    have step := move s l f.term e ls
    have missing : l ∉ RawFlat.labels (s.normal.payload e ls) := by rw [s.normal.labels_payload]; exact abs
    have next := WidthDefault.raw_missing_closed l (s.normal.payload e ls) missing (f.term.eval Common.model (localEnv e ls))
    change Common.Equivalent _ (Common.record l ((f.den e).value ls) ((s.normal.den e).value ls))
    rw [s.normal.value e ls,mode] at step ⊢
    rw [f.interp e ls] at step next
    exact ⟨Common.subtype_trans step.1 next.1,Common.subtype_trans next.2 step.2⟩

def Source.asPiece (s : Source n α) : Piece n α where
  term := s.code
  pol := s.normal.pol
  den e := FlatEnvelope.transport (s.normal.den e)
    (fun ls => s.code.eval Common.model (localEnv e ls)) (s.normal.den e).lower (s.normal.den e).upper
    (s.view e) ⟨Common.subtype_refl _,Common.subtype_refl _⟩ ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  learned := true
  interp _ _ := rfl
  low := s.normal.low
  hi := s.normal.hi

private def older (t : TyTerm (α ⊕ Fin n)) : Option {p : Piece n α // p.term = t} :=
  LayeredOpen.parse t

private theorem not_true {b : Bool} : b ≠ true → b = false := by cases b <;> simp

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
    | .recordDefault l a f => do
      let a' ← scan a
      if has : l ∈ a'.val.normal.labels then
        some ⟨(present l a'.val f has).asPiece,by simp only [Source.asPiece,present,a'.property]⟩
      else if mode : a'.val.normal.closed = true then do
        let f' ← parse f
        some ⟨(missingClosed l a'.val f'.val has mode).asPiece,
          by simp only [Source.asPiece,missingClosed,a'.property,f'.property]⟩
      else some ⟨(missingOpen l a'.val f has (not_true mode)).asPiece,
        by simp only [Source.asPiece,missingOpen,a'.property]⟩
    | .record l a rest => do
      let a' ← parse a
      let rest' ← scan rest
      some ⟨(link l a'.val rest'.val).asPiece,by simp only [Source.asPiece,link,a'.property,rest'.property]⟩
    | .required l p => do
      let p' ← parse p
      some ⟨(last l p'.val).asPiece,by simp only [Source.asPiece,last,p'.property]⟩
    | t => older t
  termination_by structural t => t

  def scan : (t : TyTerm (α ⊕ Fin n)) → Option {p : Source n α // p.code = t}
    | .emptyRecord => some ⟨nil false,rfl⟩
    | .exactEmpty => some ⟨nil true,rfl⟩
    | .required l p => do
      let p' ← parse p
      some ⟨last l p'.val,by simp only [last,p'.property]⟩
    | .record l a tail => do
      let a' ← parse a
      let t' ← scan tail
      some ⟨link l a'.val t'.val,by simp only [link,a'.property,t'.property]⟩
    | .recordDefault l a f => do
      let a' ← scan a
      if has : l ∈ a'.val.normal.labels then
        some ⟨present l a'.val f has,by simp only [present,a'.property]⟩
      else if mode : a'.val.normal.closed = true then do
        let f' ← parse f
        some ⟨missingClosed l a'.val f'.val has mode,by simp only [missingClosed,a'.property,f'.property]⟩
      else some ⟨missingOpen l a'.val f has (not_true mode),
        by simp only [missingOpen,a'.property]⟩
    | _ => none
  termination_by structural t => t
end

end Yulang.I143.C683.WidthPiece
