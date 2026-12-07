import Yulang.I143ProductDependent687

namespace Yulang.I143.C687.ProductDependentDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open C684.UniversalPiece (Piece endpoint)
open C682.CaptureRestore (row row_exact)
open C683.EndpointBounds (Expr)
open IndependentResult (write)

variable {n : Nat} {α : Type}
abbrev T := TyTerm (α ⊕ Fin n)

def substitute (j : Fin n) : α ⊕ Fin n → CompTerm (α ⊕ Fin n)
  | .inl a => .var (.inl a)
  | .inr k => if k = j then .pure .top else .var (.inr k)

theorem substituting (j : Fin n) (e : α → Computation) (ls : Fin n → Ty) :
    (fun x => (substitute j x).eval Common.model (localEnv e ls)) = localEnv e (write ls j .top) := by
  funext k
  cases k with
  | inl a => rfl
  | inr k =>
    by_cases same : k = j
    · subst k
      simp [substitute,localEnv,write,CompTerm.eval,CompTerm.pure,TyTerm.eval,RowTerm.eval]
      rfl
    · simp [substitute,same,localEnv,write,CompTerm.eval,CompTerm.var,TyTerm.eval,RowTerm.eval]

theorem replaced (j : Fin n) (t : T (n := n) (α := α)) (e : α → Computation) (ls : Fin n → Ty) :
    (t.subst (substitute j)).eval Common.model (localEnv e ls) =
      t.eval Common.model (localEnv e (write ls j .top)) := by
  rw [TyTerm.eval_subst,substituting]

def upper (j : Fin n) (B C : T (n := n) (α := α)) (ri ro : RowTerm α) : T (n := n) (α := α) :=
  .arrow (B.subst (NegativeDecoder.substitute j)) (ri.rename Sum.inl) (C.subst (substitute j)) (ro.rename Sum.inl)

def piece (j : Fin n) (axis : Fin n → Bool) (B : T (n := n) (α := α)) (D : ProductDecoder.View j B)
    (C : Expr axis α true) (positive : axis j = true)
    (ri ro : RowTerm α) (U : Piece n α) (eq : U.term = upper j B C.code ri ro) : Piece n α where
  term := ProductDecoder.shape j B C.code ri ro
  pol b := if b then U.pol true else .bottom
  den e := ProductDependent.envelope j (D.shape e) (C.value e) (D.stable e)
    (TopCellDecoder.dominates j positive C e) (ri.eval Common.model e) (ro.eval Common.model e)
    (U.den e) (fun ls => by
      rw [← U.interp,eq]
      simp only [upper,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl,
        NegativeDecoder.replaced,D.reads,replaced]
      rfl)
  interp e ls := by
    simp only [ProductDecoder.shape,TyTerm.eval,RowTerm.eval_rename,CommonEffectRequestGeneration.localEnv_comp_inl]
    have h := D.reads e ls (ls j)
    rw [NegativeTransfer.write_current] at h
    rw [h]
    rfl
  low _ := rfl
  hi e := by simp only [ite_true,U.hi]; rfl

def direct (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  match t with
  | .inter (.var (.inr j)) (.arrow (.pair L R) ri C ro) =>
    let axes := C683.EndpointDecoder.orientation C
    if positive : axes j = true then do
      let d ← ProductDecoder.scan j (.pair L R)
      let c ← C683.EndpointDecoder.parse axes true C
      match hi : row ri, ho : row ro with
      | some ri', some ro' =>
        let U ← endpoint (upper j (.pair L R) c.val.code ri' ro')
        some ⟨piece j axes (.pair L R) d c.val positive ri' ro' U.val U.property,by
          simp only [piece,ProductDecoder.shape,c.property,row_exact ri ri' hi,row_exact ro ro' ho]⟩
      | _,_ => none
    else none
  | _ => none

def decode (t : T (n := n) (α := α)) : Option {p : Piece n α // p.term = t} :=
  (ProductDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ =>
      match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

end Yulang.I143.C687.ProductDependentDecoder

namespace Yulang.I143.C687.ProductDependentResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry ProductResume.entry ProductDependentDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check ProductResume.entry ProductDependentDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback ProductResume.entry ProductDependentDecoder.decode s
end Yulang.I143.C687.ProductDependentResume
