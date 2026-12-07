import Yulang.I143VariantDomain687

namespace Yulang.I143.C687.VariantPathDecoder
open Common (Ty)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C679.DenseClauses (tyNames)
open C684.UniversalPiece (Piece endpoint)
open C682.CaptureRestore (row row_exact)
open MixedCellDecoder (stable apart)
open IndependentResult (write write_self)
open VariantDomain (Shape fill)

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
  | .variant label source => do
    let view ← scan j source
    some ⟨fun e ls => .tagged label (view.shape e ls),
      fun e ls a => by rw [view.stable],
      fun e ls a => by simp only [TyTerm.eval,view.reads,fill]; rfl⟩
  | .var (.inr k) =>
    if h : k = j then some ⟨fun _ _ => .slot,fun _ _ _ => rfl,by
        intro e ls x; subst k; exact write_self ls j x⟩
    else leaf j (.var (.inr k))
  | t => leaf j t
termination_by structural t => t

open Core.PresenceGeneration (CompTerm)
open C683.EndpointBounds (Expr)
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

def piece (j : Fin n) (axis : Fin n → Bool) (B : T (n := n) (α := α)) (D : View j B)
    (C : Expr axis α true) (positive : axis j = true)
    (ri ro : RowTerm α) (U : Piece n α) (eq : U.term = upper j B C.code ri ro) : Piece n α where
  term := ProductDecoder.shape j B C.code ri ro
  pol b := if b then U.pol true else .bottom
  den e := VariantDomain.envelope j (D.shape e) (C.value e) (D.stable e)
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
    let axes := fun k => if k = j then true else C683.EndpointDecoder.orientation C k
    if positive : axes j = true then do
      let d ← scan j (.pair L R)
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
  (ProductDependentDecoder.decode t).orElse fun _ =>
    (direct t).orElse fun _ =>
      match t with
      | .inter a b => TopCellDecoder.reverseWith direct a b
      | _ => none

end Yulang.I143.C687.VariantPathDecoder

namespace Yulang.I143.C687.VariantPathResume
def entry : C683.Pipeline.Entry := CertifiedCellResume.entry ProductDependentResume.entry VariantPathDecoder.decode
abbrev run {s : Nat} := @C683.Pipeline.Entry.base entry s
abbrev check {s : Nat} := @CertifiedCellResume.check ProductDependentResume.entry VariantPathDecoder.decode s
abbrev readback {s : Nat} := @CertifiedCellResume.readback ProductDependentResume.entry VariantPathDecoder.decode s
end Yulang.I143.C687.VariantPathResume

namespace Yulang.I143.C687.VariantPathResume
open Yulang.I142.C677 (Input Declarative)
open CommonEffectRequestGeneration (Computation)
open PipelineImage (Image)

def final (i : Input s) : Yulang.I141.C675.Outcome s :=
  if CheckedImage.covered i then C678.resume i else run i

def covered (i : Input s) : Bool := FinalCheckedEntry.checked i || check i

theorem final_exact (i : Input s) (ad : i.Admissible) (cert : covered i = true) (out : Computation) :
    Declarative i out ↔ Image (final i) out := by
  cases fast : CheckedImage.covered i with
  | true =>
    simpa only [final,fast,ite_true,Image] using CheckedImage.exact i ad fast out
  | false =>
    simp only [final,fast,Bool.false_eq_true,ite_false]
    refine ⟨?_,PipelineImage.sound entry i ad out⟩
    intro typed
    rcases Bool.or_eq_true_iff.mp cert with prior | new
    · have late := FinalCheckedEntry.readback i ad prior out typed
      have m : Image (ProductDependentResume.run i) out := by
        simpa only [FinalCheckedEntry.run,fast,Bool.false_eq_true,ite_false] using late
      exact PipelineImage.lift out
        (CertifiedCellResume.settled ProductDependentResume.entry VariantPathDecoder.decode i) m
    · exact readback i new out typed

end Yulang.I143.C687.VariantPathResume
