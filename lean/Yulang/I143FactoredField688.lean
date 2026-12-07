import Yulang.I143SelectedPolar688
import Yulang.I143SameHeadFactor688

/-! Normalize only the comparison view, then build a signed certificate.
The piece's term is still the fully authored type; neither semantic
equivalence nor normalization changes source identity. -/
namespace Yulang.I143.C688.FactoredField
open Yulang.I143.C687
open Common (Ty Equivalent rowLe)
open CommonFinite (producerLeAt_iff_probe)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C682.CaptureRestore (row row_exact)
open ProducerContextual (Head)
open PolarEnvelope (Cert)
open HeadedDecoder (View combineMeet combineUnion)
open C683.WidthPiece (Source nil last link)

variable {ι : Type} {n : Nat} {α : Type}
abbrev Term := TyTerm (α ⊕ Fin n)

def transported {pol : Bool} (P : Cert ι pol) (actual : (ι → Ty) → Ty)
    (same : ∀ e, Equivalent (actual e) (P.value e)) : Cert ι pol where
  value := actual
  bound := P.bound
  ordered e := by
    cases pol
    · exact Common.subtype_trans (P.ordered e) (same e).2
    · exact Common.subtype_trans (same e).1 (P.ordered e)
  transfer d r Q i abs yes := by
    let args : ι → Ty := fun _ => C679.NoFiniteProbes.tagged i
    apply P.transfer d r Q i abs
    cases pol
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro env o h
      exact (producerLeAt_iff_probe _ _ _).mp yes env o
        ((producerLeAt_iff_probe _ _ _).mp ((same args).1 d r) env o h)
    · apply (producerLeAt_iff_probe _ _ _).mpr
      intro env o h
      exact (producerLeAt_iff_probe _ _ _).mp ((same args).2 d r) env o
        ((producerLeAt_iff_probe _ _ _).mp yes env o h)

def flipMeet (j : Fin n) (v : PolarMeet.Piece true n α) (p : Bool) : PolarMeet.Piece p n α where
  term := .inter v.term (.var (.inr j))
  cut := (SelectedPolar.piece j v p).cut
  den e := transported ((SelectedPolar.piece j v p).den e)
    (fun ls => (TyTerm.inter v.term (.var (.inr j))).eval Common.model (localEnv e ls))
    (fun ls => by
      rw [← (SelectedPolar.piece j v p).read]
      change Equivalent (.inter (v.term.eval Common.model (localEnv e ls)) (ls j))
        (.inter (ls j) (v.term.eval Common.model (localEnv e ls)))
      have f := (Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl
        (.inter (v.term.eval Common.model (localEnv e ls)) (ls j)))
      have g := (Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl
        (.inter (ls j) (v.term.eval Common.model (localEnv e ls))))
      exact ⟨(Common.common_inter_is_meet _ _ _).mpr ⟨f.2,f.1⟩,
        (Common.common_inter_is_meet _ _ _).mpr ⟨g.2,g.1⟩⟩)
  read _ _ := rfl
  cut_eq e := (SelectedPolar.piece j v p).cut_eq e

def unionSlots (j k : Fin n) : PolarMeet.Piece false n α where
  term := .union (.var (.inr j)) (.var (.inr k))
  cut := .bottom
  den _ :=
    { value e := .union (e j) (e k)
      bound := .bottom
      ordered _ := CommonEffectTypeNormalisation.bottom_subtype _
      transfer d r Q tag abs h := by
        have visible : CommonFinite.ProducerLeAt Common.rowLe r Q
            (Common.observeTy d (C679.NoFiniteProbes.tagged tag)) := by
          apply (producerLeAt_iff_probe _ _ _).mpr
          intro e o q
          exact (producerLeAt_iff_probe _ _ _).mp h e o
            ((CommonFinite.probeAt_union _ _ _ _).mpr ⟨q,q⟩)
        rw [C681.CandidateCheck.chosen_tag] at visible
        exact C681.FreshUniversal.lower_from_fresh _ _ _ _ _ abs visible }
  read _ _ := rfl
  cut_eq _ := rfl

def parseMix : (p : Bool) → (t : Term (n := n) (α := α)) → Option (View p t)
  | p, .arrow l ri r ro => do
    let a ← parseMix (!p) l
    let b ← parseMix p r
    match riEq : row ri, roEq : row ro with
    | some ri', some ro' =>
      pure ⟨PolarMeet.arrow a.piece b.piece ri' ro',
        by simp only [PolarMeet.arrow,a.source,b.source,row_exact ri ri' riEq,row_exact ro ro' roEq],
        some ⟨Head.arrow,fun e => HeadedLattice.arrow_heads (a.piece.den e) (b.piece.den e) _ _⟩⟩
    | _,_ => none
  | p, .variant k t => do
    let a ← parseMix p t
    pure ⟨PolarMeet.variant k a.piece,by simp only [PolarMeet.variant,a.source],
      some ⟨Head.variant k,fun e => HeadedLattice.variant_heads (a.piece.den e) k⟩⟩
  | p, .pair l r => do
    let a ← parseMix p l
    let b ← parseMix p r
    pure ⟨PolarMeet.pair a.piece b.piece,by simp only [PolarMeet.pair,a.source,b.source],none⟩
  | p, .inter (.var (.inr j)) r => do
    let h ← parseMix true r
    pure ⟨SelectedPolar.piece j h.piece p,by simp only [SelectedPolar.piece,h.source],none⟩
  | p, .inter l (.var (.inr j)) => do
    let h ← parseMix true l
    pure ⟨flipMeet j h.piece p,by simp only [flipMeet,h.source],none⟩
  | p, .inter l r =>
    match p with
    | false => do
      let a ← parseMix false l
      let b ← parseMix false r
      pure ⟨PolarMeet.inter a.piece b.piece,by simp only [PolarMeet.inter,a.source,b.source],none⟩
    | true => do combineMeet (← parseMix true l) (← parseMix true r)
  | false, .union (.var (.inr j)) (.var (.inr k)) => some ⟨unionSlots j k,rfl,none⟩
  | p, .union l r =>
    match p with
    | true => do
      let a ← parseMix true l
      let b ← parseMix true r
      pure ⟨PolarMeet.union a.piece b.piece,by simp only [PolarMeet.union,a.source,b.source],none⟩
    | false => do combineUnion (← parseMix false l) (← parseMix false r)
  | p, t => (PolarMeet.fallback p t).map (fun a => ⟨a.val,a.property,none⟩)
termination_by structural _ t => t


def transferPiece (pol : Bool) (t : Term (n := n) (α := α))
    (v : View pol (SameHeadFactor.normalize t)) : PolarMeet.Piece pol n α where
  term := t
  cut := v.piece.cut
  den e := transported (v.piece.den e) (fun ls => t.eval Common.model (localEnv e ls)) (fun ls => by
    have eq := v.piece.read e ls
    rw [v.source] at eq
    rw [← eq]
    exact SameHeadFactor.normalize_exact _ _)
  read _ _ := rfl
  cut_eq e := v.piece.cut_eq e

def closed (t : Term (n := n) (α := α)) : Option {p : C683.SpinePiece.Piece n α // p.term = t} := do
  let lo ← parseMix false (SameHeadFactor.normalize t)
  let hi ← parseMix true (SameHeadFactor.normalize t)
  let a : View false t := ⟨transferPiece false t lo,rfl,none⟩
  let b : View true t := ⟨transferPiece true t hi,rfl,none⟩
  pure ⟨StrongFieldJoin.piece t a b,rfl⟩

def width : (t : Term (n := n) (α := α)) → Option {s : Source n α // s.code = t}
  | .emptyRecord => some ⟨nil false,rfl⟩
  | .exactEmpty => some ⟨nil true,rfl⟩
  | .required l t => do
    let p ← closed t
    pure ⟨last l p.val,by simp only [last,p.property]⟩
  | .record k t tail => do
    let p ← closed t
    let s ← width tail
    pure ⟨link k p.val s.val,by simp only [link,p.property,s.property]⟩
  | t => StrongFieldJoin.width t
termination_by structural t => t

def mixedJoin (a b : Term (n := n) (α := α)) :
    Option {s : C686.SplitOpenPiece.Source n α // s.code = .union a b} := do
  let L ← width a
  let R ← width b
  let result ← C684.OpenPiece.either L.val R.val
  pure ⟨C686.SplitAlgebraPiece.tie result.val,by
    change result.val.code = _
    rw [result.property,L.property,R.property]⟩

def decode (t : Term (n := n) (α := α)) : Option {p : C684.UniversalPiece.Piece n α // p.term = t} :=
  (HeadedDecoder.decode t).orElse (fun _ => (closed t).map fun v => ⟨C684.UniversalPiece.fromTag v.val,v.property⟩)

end Yulang.I143.C688.FactoredField
