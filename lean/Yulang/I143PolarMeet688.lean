import Yulang.I143PolarEnvelope688

namespace Yulang.I143.C688.PolarMeet
open Yulang.I143.C687
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.AdaptiveTags (next next_fresh tags)
open C679.NoFiniteProbes (tagged)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C682.CaptureRestore (row row_exact)
open C684.UniversalEnvelope (Bound)
open PolarEnvelope (Cert)

variable {α : Type} {n : Nat}
abbrev Term := TyTerm (α ⊕ Fin n)

structure Piece (p : Bool) (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  cut : TyTerm α
  den : (α → Computation) → Cert (Fin n) p
  read : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  cut_eq : ∀ e, cut.eval Common.model e = (den e).bound

def basic (p : Bool) (v : C683.SpinePiece.Piece n α) : Piece p n α where
  term := v.term
  cut := v.pol p
  den e := PolarEnvelope.fromBoth (v.den e) p
  read e ls := by cases p <;> exact v.interp e ls
  cut_eq e := by cases p <;> first | exact v.low e | exact v.hi e

def arrow {p : Bool} (a : Piece (!p) n α) (b : Piece p n α) (ri ro : RowTerm α) : Piece p n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  cut := .arrow a.cut ri b.cut ro
  den e := PolarEnvelope.fn (a.den e) (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  read e ls := by
    simp only [TyTerm.eval,a.read,b.read,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def union (a b : Piece true n α) : Piece true n α where
  term := .union a.term b.term
  cut := .union a.cut b.cut
  den e := PolarEnvelope.union (a.den e) (b.den e)
  read e ls := by simp only [TyTerm.eval,a.read,b.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def inter (a b : Piece false n α) : Piece false n α where
  term := .inter a.term b.term
  cut := .inter a.cut b.cut
  den e := PolarEnvelope.inter (a.den e) (b.den e)
  read e ls := by simp only [TyTerm.eval,a.read,b.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def pair {p : Bool} (a b : Piece p n α) : Piece p n α where
  term := .pair a.term b.term
  cut := .pair a.cut b.cut
  den e := PolarEnvelope.pair (a.den e) (b.den e)
  read e ls := by simp only [TyTerm.eval,a.read,b.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq,b.cut_eq]; rfl

def variant {p : Bool} (k : Nat) (a : Piece p n α) : Piece p n α where
  term := .variant k a.term
  cut := .variant k a.cut
  den e := PolarEnvelope.variant k (a.den e)
  read e ls := by simp only [TyTerm.eval,a.read]; rfl
  cut_eq e := by simp only [TyTerm.eval,a.cut_eq]; rfl

def fallback (p : Bool) (t : Term (n := n) (α := α)) : Option {x : Piece p n α // x.term = t} :=
  (C683.SpinePiece.parse t).map (fun a => ⟨basic p a.val,a.property⟩)

def parse : (p : Bool) → (t : Term (n := n) (α := α)) → Option {x : Piece p n α // x.term = t}
  | p, .arrow l ri r ro => do
    let a ← parse (!p) l
    let b ← parse p r
    match inEq : row ri, outEq : row ro with
    | some ri', some ro' =>
      pure ⟨arrow a.val b.val ri' ro',by simp only [arrow,a.property,b.property,row_exact ri ri' inEq,row_exact ro ro' outEq]⟩
    | _,_ => none
  | p, .pair l r => do
    let a ← parse p l
    let b ← parse p r
    pure ⟨pair a.val b.val,by simp only [pair,a.property,b.property]⟩
  | p, .variant k l => do
    let a ← parse p l
    pure ⟨variant k a.val,by simp only [variant,a.property]⟩
  | true, .union l r => do
    let a ← parse true l
    let b ← parse true r
    pure ⟨union a.val b.val,by simp only [union,a.property,b.property]⟩
  | false, .inter l r => do
    let a ← parse false l
    let b ← parse false r
    pure ⟨inter a.val b.val,by simp only [inter,a.property,b.property]⟩
  | p, t => fallback p t
termination_by structural _ t => t

def rootBound (j : Fin n) (F : Cert (Fin n) true) : Bound (Fin n) where
  value e := .inter (e j) (F.value e)
  lower := .bottom
  upper := F.bound
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    have pr := ((Common.common_inter_is_meet (e j) (F.value e) (.inter (e j) (F.value e))).mp
      (Common.subtype_refl _)).2
    exact Common.subtype_trans pr (F.ordered e)
  transfer d r Q := by
    constructor
    · intro all
      let bottom : Fin n → Ty := fun _ => .bottom
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro e o _
      exact (producerLeAt_iff_probe _ _ _).mp (all bottom) e o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl (CommonFinite.probeAt_bottom _ _)))
    · intro all
      let fresh := next (tags Q)
      let test : Fin n → Ty := fun _ => tagged fresh
      have check := next_fresh (tags Q)
      exact F.transfer d r Q fresh check (FreshRootRemoval.drop Q _ d r fresh check (all test))

def meet (j : Fin n) (P : Piece true n α) : C684.UniversalPiece.Piece n α where
  term := .inter (.var (.inr j)) P.term
  pol b := if b then P.cut else .bottom
  den e := rootBound j (P.den e)
  interp e ls := by simp only [TyTerm.eval,P.read]; rfl
  low _ := rfl
  hi e := by simp only [ite_true,P.cut_eq]; rfl

def direct (t : Term (n := n) (α := α)) : Option {x : C684.UniversalPiece.Piece n α // x.term = t} :=
  match t with
  | .inter (.var (.inr j)) rest => do
    let P ← parse true rest
    pure ⟨meet j P.val,by simp only [meet,P.property]⟩
  | _ => none

def decode (t : Term (n := n) (α := α)) : Option {x : C684.UniversalPiece.Piece n α // x.term = t} :=
  (AdaptiveMeet.decode t).orElse fun _ =>
    (direct t).orElse fun _ => match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

def entry : C683.Pipeline.Entry := CertifiedCellResume.entry AdaptiveMeet.entry decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check AdaptiveMeet.entry decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback AdaptiveMeet.entry decode s

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true)
    (out : CommonEffectRequestGeneration.Computation) :
    Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩

end Yulang.I143.C688.PolarMeet
