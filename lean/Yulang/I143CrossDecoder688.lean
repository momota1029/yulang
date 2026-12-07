import Yulang.I143CrossUpper688

namespace Yulang.I143.C688.CrossDecoder
open Yulang.I143.C687
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C684.UniversalPiece (Piece endpoint)
open C682.CaptureRestore (row row_exact)
open C683.EndpointBounds (Expr)
open VariantPathDecoder (View scan)

variable {n : Nat} {α : Type}
abbrev T := TyTerm (α ⊕ Fin n)

def piece (j : Fin n) (axis : Fin n → Bool) (B : T (n := n) (α := α)) (D : View j B)
    (C : Expr axis α true) (positive : axis j = true)
    (ri ro : RowTerm α) (L R : Piece n α)
    (left : L.term = B.subst (NegativeDecoder.substitute j))
    (right : R.term = C.code.subst (VariantPathDecoder.substitute j)) : Piece n α where
  term := ProductDecoder.shape j B C.code ri ro
  pol b := if b then .arrow (L.pol false) ri (R.pol true) ro else .bottom
  den e := CrossUpper.outer j (D.shape e) (C.value e) (D.stable e)
    (TopCellDecoder.dominates j positive C e) (ri.eval Common.model e) (ro.eval Common.model e)
    (CrossUpper.splitArrow (L.den e) (R.den e) (ri.eval Common.model e) (ro.eval Common.model e))
    (fun ls => by
      change Common.arrow ((L.den e).value ls) _ ((R.den e).value ls) _ = _
      rw [← L.interp,← R.interp,left,right,NegativeDecoder.replaced,VariantPathDecoder.replaced,D.reads]
      rfl)
  interp e ls := by
    simp only [ProductDecoder.shape,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    have h := D.reads e ls (ls j)
    rw [NegativeTransfer.write_current] at h
    rw [h]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,TyTerm.eval,L.low,R.hi]; rfl

def direct (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.pair L R) ri C ro) =>
    let B := TyTerm.pair L R
    let axes := fun k => if k = j then true else C683.EndpointDecoder.orientation C k
    if positive : axes j = true then do
      let d ← scan j B
      let c ← C683.EndpointDecoder.parse axes true C
      match hi : row ri, ho : row ro with
      | some ri', some ro' =>
        let left ← endpoint (B.subst (NegativeDecoder.substitute j))
        let right ← endpoint (c.val.code.subst (VariantPathDecoder.substitute j))
        some ⟨piece j axes B d c.val positive ri' ro' left.val right.val left.property right.property,by
          simp only [piece,ProductDecoder.shape,B,c.property,row_exact ri ri' hi,row_exact ro ro' ho]⟩
      | _,_ => none
    else none
  | _ => none

def decode (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  (VariantPathDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ =>
      match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

def entry : C683.Pipeline.Entry := CertifiedCellResume.entry VariantPathResume.entry decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check VariantPathResume.entry decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback VariantPathResume.entry decode s

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true) (out : Computation) :
    Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩

end Yulang.I143.C688.CrossDecoder

