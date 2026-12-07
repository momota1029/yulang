import Yulang.I143DiagonalMeet688

/-! Normalize only the comparison view, then build a signed certificate.
The piece's term is still the fully authored type; neither semantic
equivalence nor normalization changes source identity. -/
namespace Yulang.I143.C688.DiagonalField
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
  | p, .inter (.arrow (.var (.inr j)) .empty (.var (.inr jp)) .empty)
      (.arrow (.var (.inr k)) .empty (.var (.inr kp)) .empty) =>
    if same : jp = j ∧ kp = k then
      some ⟨DiagonalMeet.source p j k,by simp only [DiagonalMeet.source,DiagonalMeet.diagonal,
        C683.SpinePiece.fn,C683.SpinePiece.reuse,C683.ClosedRewrite.Shape.encode,
        C682.NestedRewrite.Shape.encode,RowTerm.rename,same.1,same.2],none⟩
    else FactoredField.parseMix p (.inter (.arrow (.var (.inr j)) .empty (.var (.inr jp)) .empty)
      (.arrow (.var (.inr k)) .empty (.var (.inr kp)) .empty))
  | p, .inter (.var (.inr j)) r => do
    let h ← parseMix true r
    pure ⟨SelectedPolar.piece j h.piece p,by simp only [SelectedPolar.piece,h.source],none⟩
  | p, .inter l (.var (.inr j)) => do
    let h ← parseMix true l
    pure ⟨FactoredField.flipMeet j h.piece p,by simp only [FactoredField.flipMeet,h.source],none⟩
  | p, .inter l r =>
    match p with
    | false => do
      let a ← parseMix false l
      let b ← parseMix false r
      pure ⟨PolarMeet.inter a.piece b.piece,by simp only [PolarMeet.inter,a.source,b.source],none⟩
    | true => do combineMeet (← parseMix true l) (← parseMix true r)
  | false, .union (.var (.inr j)) (.var (.inr k)) => some ⟨FactoredField.unionSlots j k,rfl,none⟩
  | p, .union l r =>
    match p with
    | true => do
      let a ← parseMix true l
      let b ← parseMix true r
      pure ⟨PolarMeet.union a.piece b.piece,by simp only [PolarMeet.union,a.source,b.source],none⟩
    | false => do combineUnion (← parseMix false l) (← parseMix false r)
  | p, t => (PolarMeet.fallback p t).map (fun a => ⟨a.val,a.property,none⟩)
termination_by structural _ t => t


def closed (t : Term (n := n) (α := α)) : Option {p : C683.SpinePiece.Piece n α // p.term = t} := do
  let lo ← parseMix false (SameHeadFactor.normalize t)
  let hi ← parseMix true (SameHeadFactor.normalize t)
  let a : View false t := ⟨FactoredField.transferPiece false t lo,rfl,none⟩
  let b : View true t := ⟨FactoredField.transferPiece true t hi,rfl,none⟩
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
  (FactoredField.decode t).orElse (fun _ => (closed t).map fun v => ⟨C684.UniversalPiece.fromTag v.val,v.property⟩)

end Yulang.I143.C688.DiagonalField
