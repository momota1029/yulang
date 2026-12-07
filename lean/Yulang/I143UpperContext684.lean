import Yulang.I143UniversalResume684

/-! The upper direction needs only source comparisons. In particular it
does not need a strong-domain certificate for the final arrow. -/
namespace Yulang.I143.C684.UpperContext
open Common (Ty Row Subtype rowLe arrow)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T)
open C681.ArgumentProjection (observeArrow)
open UniversalEnvelope (Bound)
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)
open Yulang.I143.C682

structure Upper (ι : Type) where
  value : (ι → Ty) → Ty
  bound : Ty
  bracket : ∀ e, Subtype (value e) bound
  transfer : ∀ d r (Q : T), (∀ e, ProducerLeAt rowLe r (Common.observeTy d (value e)) Q) →
      ProducerLeAt rowLe r (Common.observeTy d bound) Q

variable {ι : Type}

def Upper.ofBound (p : Bound ι) : Upper ι where
  value := p.value
  bound := p.upper
  bracket e := (p.brackets e).2
  transfer d r Q := (p.transfer d r Q).2

theorem Upper.exact (a : Upper ι) (q : Ty) :
    (∀ e, Subtype (a.value e) q) ↔ Subtype a.bound q := by
  constructor
  · intro all d
    apply (producerLe_iff_probe _ _).mpr
    intro r
    exact (producerLeAt_iff_probe _ _ _).mp (a.transfer d r (Common.observeTy d q)
      (fun e => (producerLeAt_iff_probe _ _ _).mpr ((producerLe_iff_probe _ _).mp (all e d) r)))
  · intro h e
    exact Common.subtype_trans (a.bracket e) h

def arrowUpper (a : Bound ι) (b : Upper ι) (ri ro : Row) : Upper ι where
  value ls := arrow (a.value ls) ri (b.value ls) ro
  bound := arrow a.lower ri b.bound ro
  bracket e := C679.ArrowJoin.arrow_mono _ _ (a.brackets e).1 (b.bracket e)
  transfer := by
    intro d r Q all
    let seed : ι → Ty := fun _ => .top
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [observeArrow] at *
      cases r with
      | zero =>
        have each ls := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp (all ls)
        exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
          ⟨(each seed).1,fun xs m => b.transfer d 0 _ (fun ls => (each ls).2 xs m)⟩
      | succ r =>
        have each ls := (C681.RankPackets.source_arrow r _ _ _ _ _).mp (all ls)
        exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr ⟨(each seed).1,
          fun xs m => (a.transfer d r _).1 (fun ls => (each ls).2.1 xs m),
          fun xs m => b.transfer d (r+1) _ (fun ls => (each ls).2.2 xs m)⟩

variable {n : Nat} {α : Type}

structure Piece (n : Nat) (α : Type) where
  term : TyTerm (α ⊕ Fin n)
  pole : TyTerm α
  den : (α → Computation) → Upper (Fin n)
  interp : ∀ e ls, term.eval Common.model (localEnv e ls) = (den e).value ls
  hi : ∀ e, pole.eval Common.model e = (den e).bound

def ofUniversal (a : UniversalPiece.Piece n α) : Piece n α where
  term := a.term
  pole := a.pol true
  den e := Upper.ofBound (a.den e)
  interp := a.interp
  hi := a.hi

def fromFn (a : UniversalPiece.Piece n α) (b : Piece n α) (ri ro : RowTerm α) : Piece n α where
  term := .arrow a.term (ri.rename Sum.inl) b.term (ro.rename Sum.inl)
  pole := .arrow (a.pol false) ri b.pole ro
  den e := arrowUpper (a.den e) (b.den e) (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,a.interp,b.interp,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl,arrowUpper]
    rfl
  hi e := by simp only [TyTerm.eval,arrowUpper,a.low,b.hi]; rfl

def parse : (t : TyTerm (α ⊕ Fin n)) → Option {p : Piece n α // p.term = t}
  | .arrow a ri b ro => do
    let a' ← UniversalParser.parse a
    let b' ← parse b
    match hi : CaptureRestore.row ri, ho : CaptureRestore.row ro with
    | some ri', some ro' =>
      some ⟨fromFn a'.val b'.val ri' ro',
        by simp only [fromFn,a'.property,b'.property,CaptureRestore.row_exact ri ri' hi,CaptureRestore.row_exact ro ro' ho]⟩
    | _,_ => none
  | t => (UniversalParser.parse t).map fun p => ⟨ofUniversal p.val,p.property⟩
termination_by structural t => t

end Yulang.I143.C684.UpperContext
