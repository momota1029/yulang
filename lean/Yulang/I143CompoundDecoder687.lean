import Yulang.I143CompoundDomain687

namespace Yulang.I143.C687.CompoundDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C679.DenseClauses (tyNames)
open C684.UniversalPiece (Piece endpoint)
open C682.CaptureRestore (row row_exact)
open MixedCellDecoder (stable apart)

variable {n : Nat} {α : Type}

abbrev T := TyTerm (α ⊕ Fin n)
def shape (j : Fin n) (B C : T (n := n) (α := α)) (ri ro : RowTerm α) : T (n := n) (α := α) :=
  .inter (.var (.inr j)) (.arrow (.pair (.var (.inr j)) B) (ri.rename Sum.inl) C (ro.rename Sum.inl))

def upper (B C : T (n := n) (α := α)) (ri ro : RowTerm α) : T (n := n) (α := α) :=
  .arrow (.pair .bottom B) (ri.rename Sum.inl) C (ro.rename Sum.inl)

def piece (j : Fin n) (B C : T (n := n) (α := α))
    (sepB : (tyNames B).all (apart j) = true) (sepC : (tyNames C).all (apart j) = true)
    (ri ro : RowTerm α) (U : Piece n α) (eq : U.term = upper B C ri ro) : Piece n α where
  term := shape j B C ri ro
  pol b := if b then U.pol true else .bottom
  den e := CompoundDomain.envelope j (fun ls => B.eval Common.model (localEnv e ls))
    (fun ls => C.eval Common.model (localEnv e ls))
    (stable j B sepB e) (stable j C sepC e) (ri.eval Common.model e) (ro.eval Common.model e)
    (U.den e) (fun ls => by
      rw [← U.interp,eq]
      simp only [upper,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
      rfl)
  interp e ls := by
    simp only [shape,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,U.hi]; rfl

def direct (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.pair (.var (.inr k)) B) ri C ro) =>
    if jk : k = j then
      if bb : (tyNames B).all (apart j) = true then
        if cc : (tyNames C).all (apart j) = true then do
          match hi : row ri, ho : row ro with
          | some ri', some ro' =>
            let U ← endpoint (upper B C ri' ro')
            some ⟨piece j B C bb cc ri' ro' U.val U.property,by
              simp only [piece,shape,jk,row_exact ri ri' hi,row_exact ro ro' ho]⟩
          | _,_ => none
        else none
      else none
    else none
  | _ => none

def decode (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  (NegativeDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ =>
      match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

end Yulang.I143.C687.CompoundDecoder

namespace Yulang.I143.C687.CompoundResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry NegativeResume.entry CompoundDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check NegativeResume.entry CompoundDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback NegativeResume.entry CompoundDecoder.decode s

theorem image_exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true)
    (out : CommonEffectRequestGeneration.Computation) :
    Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩
end Yulang.I143.C687.CompoundResume
