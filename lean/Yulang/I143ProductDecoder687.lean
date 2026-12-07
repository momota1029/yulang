import Yulang.I143ProductDomain687

namespace Yulang.I143.C687.ProductDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C679.DenseClauses (tyNames)
open C684.UniversalPiece (Piece endpoint)
open C682.CaptureRestore (row row_exact)
open MixedCellDecoder (stable apart)
open IndependentResult (write write_self)
open ProductDomain (Shape fill)

variable {n : Nat} {α : Type}
abbrev T := TyTerm (α ⊕ Fin n)

structure View (j : Fin n) (t : T (n := n) (α := α)) where
  shape : (α → Computation) → (Fin n → Ty) → Shape
  stable : ∀ e ls a, shape e (write ls j a) = shape e ls
  reads : ∀ e ls a, t.eval Common.model (localEnv e (write ls j a)) = fill a (shape e ls)

def leaf (j : Fin n) (t : T (n := n) (α := α)) : Option (View j t) :=
  if h : (tyNames t).all (apart j) = true then
    some ⟨fun e ls => .constant (t.eval Common.model (localEnv e ls)),
      fun e ls a => congrArg Shape.constant (stable j t h e ls a),stable j t h⟩
  else none

def scan (j : Fin n) : (t : T (n := n) (α := α)) → Option (View j t)
  | .pair B C => do
    let b ← scan j B
    let c ← scan j C
    some ⟨fun e ls => .pair (b.shape e ls) (c.shape e ls),
      fun e ls a => by rw [b.stable,c.stable],
      fun e ls a => by simp only [TyTerm.eval,b.reads,c.reads,fill]; rfl⟩
  | .var (.inr k) =>
    if h : k = j then some ⟨fun _ _ => .slot,fun _ _ _ => rfl,by
        intro e ls x; subst k; exact write_self ls j x⟩
    else leaf j (.var (.inr k))
  | t => leaf j t
termination_by structural t => t

def shape (j : Fin n) (B C : T (n := n) (α := α)) (ri ro : RowTerm α) : T (n := n) (α := α) :=
  .inter (.var (.inr j)) (.arrow B (ri.rename Sum.inl) C (ro.rename Sum.inl))

def upper (j : Fin n) (B C : T (n := n) (α := α)) (ri ro : RowTerm α) : T (n := n) (α := α) :=
  .arrow (B.subst (NegativeDecoder.substitute j)) (ri.rename Sum.inl) C (ro.rename Sum.inl)

def piece (j : Fin n) (B C : T (n := n) (α := α)) (D : View j B)
    (sepC : (tyNames C).all (apart j) = true)
    (ri ro : RowTerm α) (U : Piece n α) (eq : U.term = upper j B C ri ro) : Piece n α where
  term := shape j B C ri ro
  pol b := if b then U.pol true else .bottom
  den e := ProductDomain.envelope j (D.shape e) (fun ls => C.eval Common.model (localEnv e ls))
    (D.stable e) (stable j C sepC e) (ri.eval Common.model e) (ro.eval Common.model e)
    (U.den e) (fun ls => by
      rw [← U.interp,eq]
      simp only [upper,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl,
        NegativeDecoder.replaced,D.reads]
      rfl)
  interp e ls := by
    simp only [shape,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    have h := D.reads e ls (ls j)
    rw [NegativeTransfer.write_current] at h
    rw [h]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,U.hi]; rfl

def direct (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.pair L R) ri C ro) =>
    if cc : (tyNames C).all (apart j) = true then do
      let d ← scan j (.pair L R)
      match hi : row ri, ho : row ro with
      | some ri', some ro' =>
        let U ← endpoint (upper j (.pair L R) C ri' ro')
        some ⟨piece j (.pair L R) C d cc ri' ro' U.val U.property,by
          simp only [piece,shape,row_exact ri ri' hi,row_exact ro ro' ho]⟩
      | _,_ => none
    else none
  | _ => none

def decode (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  (CompoundDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ =>
      match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

end Yulang.I143.C687.ProductDecoder

namespace Yulang.I143.C687.ProductResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry CompoundResume.entry ProductDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check CompoundResume.entry ProductDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback CompoundResume.entry ProductDecoder.decode s

theorem exact (i : Yulang.I142.C677.Input s) (ad : i.Admissible) (cert : check i = true)
    (out : CommonEffectRequestGeneration.Computation) :
    Yulang.I142.C677.Declarative i out ↔ PipelineImage.Image (run i) out :=
  ⟨readback i cert out,PipelineImage.sound entry i ad out⟩
end Yulang.I143.C687.ProductResume
