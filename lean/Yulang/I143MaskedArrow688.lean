import Yulang.I143MaskedUniversalPiece688

/-! An attained upper bound supplies one legitimate set of target-arrow
branches. The opposite direction uses universal finite tests, rather than
choosing a fresh valuation for a correlated domain. -/
namespace Yulang.I143.C688.MaskedArrow
open Common (Ty Row arrow rowLe Subtype)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.ArgumentProjection (observeArrow)
open C684
open UniversalEnvelope (Bound)
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm RowTerm)
open C682.CaptureRestore (row row_exact)

private theorem trans_at {X Y Z : T} {r : Nat}
    (p : ProducerLeAt rowLe r X Y) (q : ProducerLeAt rowLe r Y Z) : ProducerLeAt rowLe r X Z :=
  (producerLeAt_iff_probe _ _ _).mpr fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp p e o ((producerLeAt_iff_probe _ _ _).mp q e o h)

def withMax (a b : Bound ι) (v : ι → Ty) (max : Subtype a.upper (a.value v)) (ri ro : Row) :
    Bound ι where
  value e := arrow (a.value e) ri (b.value e) ro
  lower := arrow a.upper ri b.lower ro
  upper := arrow a.lower ri b.upper ro
  brackets e := ⟨C679.ArrowJoin.arrow_mono _ _ (a.brackets e).2 (b.brackets e).1,
    C679.ArrowJoin.arrow_mono _ _ (a.brackets e).1 (b.brackets e).2⟩
  transfer depth rank Q := by
    cases depth with
    | zero => exact ⟨fun h => h v,fun h => h v⟩
    | succ d =>
      simp only [observeArrow]
      cases rank with
      | zero =>
        constructor
        · intro h
          have each ls := (C682.NestedEnvelope.target_zero _ _ _ _ _).mp (h ls)
          exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr
            ⟨(each v).1,(b.transfer d 0 _).1 (fun ls => (each ls).2)⟩
        · intro h
          have each ls := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp (h ls)
          exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr
            ⟨(each v).1,fun xs m => (b.transfer d 0 _).2 (fun ls => (each ls).2 xs m)⟩
      | succ r =>
        constructor
        · intro h
          have each ls := (C681.ResultView.target_full _ _ _ _ _ _).mp (h ls)
          obtain ⟨fixed,⟨xs,found,uses⟩,_⟩ := each v
          exact (C681.ResultView.target_full _ _ _ _ _ _).mpr
            ⟨fixed,⟨xs,found,fun t mem => trans_at (max d r) (uses t mem)⟩,
              (b.transfer d (r+1) _).1 (fun ls => (each ls).2.2)⟩
        · intro h
          have each ls := (C681.RankPackets.source_arrow r _ _ _ _ _).mp (h ls)
          exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr
            ⟨(each v).1,
              fun xs m => (a.transfer d r _).1 (fun ls => (each ls).2.1 xs m),
              fun xs m => (b.transfer d (r+1) _).2 (fun ls => (each ls).2.2 xs m)⟩

variable {n : Nat} {α : Type}

structure MaxPiece (n : Nat) (α : Type) where
  piece : UniversalPiece.Piece n α
  attained : ∀ e, Subtype (piece.den e).upper ((piece.den e).value (fun _ => .top))

def fromField (k : Nat) (a b : Fin n) (sep : a ≠ b) : MaxPiece n α where
  piece := MaskedUniversalPiece.piece k a b sep
  attained _ := MaskedUniversalPiece.at_hi k

def make (d : MaxPiece n α) (c : UniversalPiece.Piece n α) (ri ro : RowTerm α) : UniversalPiece.Piece n α where
  term := .arrow d.piece.term (ri.rename Sum.inl) c.term (ro.rename Sum.inl)
  pol k := .arrow (d.piece.pol (!k)) ri (c.pol k) ro
  den e := withMax (d.piece.den e) (c.den e) (fun _ => .top) (d.attained e)
    (ri.eval Common.model e) (ro.eval Common.model e)
  interp e ls := by
    simp only [TyTerm.eval,d.piece.interp,c.interp,RowTerm.eval_rename,
      CommonEffectRequestGeneration.localEnv_comp_inl,withMax]
    rfl
  low e := by simp only [Bool.not_false,TyTerm.eval,withMax,d.piece.hi,c.low]; rfl
  hi e := by simp only [Bool.not_true,TyTerm.eval,withMax,d.piece.low,c.hi]; rfl

def maxField : (t : TyTerm (α ⊕ Fin n)) → Option {p : MaxPiece n α // p.piece.term = t}
  | .pair (.union (.variant l (.arrow (.var (.inr a)) .empty (.var (.inr aa)) .empty))
      (.variant k (.var (.inr b)))) (.var (.inr bb)) =>
    if h : l = k ∧ a = aa ∧ b = bb ∧ a ≠ b then
      some ⟨fromField l a b h.2.2.2,by simp [fromField,MaskedUniversalPiece.piece,
        MaskedUniversalPiece.body,← h.1,← h.2.1,← h.2.2.1]⟩
    else none
  | _ => none

def decode : (t : TyTerm (α ⊕ Fin n)) → Option {p : UniversalPiece.Piece n α // p.term = t}
  | .arrow l ri r ro => do
    let a ← maxField l
    let b ← C684.UniversalParser.parse r
    match hi : row ri, ho : row ro with
    | some ri', some ro' =>
      some ⟨make a.val b.val ri' ro',by simp only [make,a.property,b.property,row_exact _ _ hi,row_exact _ _ ho]⟩
    | _,_ => none
  | _ => none

end Yulang.I143.C688.MaskedArrow
