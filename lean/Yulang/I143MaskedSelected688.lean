import Yulang.I143MaskedArrow688

/-! Selected-local meet for the exact masked arrow. The dependent domain
uses the same guard atom; only the independent slot is set to bottom. -/
namespace Yulang.I143.C688.MaskedSelected
open Common (Ty Row arrow rowEmpty rowLe Subtype)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T branches)
open C681.AdaptiveTags (tags next next_fresh)
open C681.ArgumentProjection (observeArrow branchMeet)
open C681.StableTagSupport (branch_support meet_support)
open C679.NoFiniteProbes (tagged)
open C684
open UniversalEnvelope (Bound)
open Core.PresenceGeneration (TyTerm)
open MaskedUniversalPiece (pick)

private theorem trans_at {X Y Z : T} {r : Nat}
    (p : ProducerLeAt rowLe r X Y) (q : ProducerLeAt rowLe r Y Z) : ProducerLeAt rowLe r X Z :=
  (producerLeAt_iff_probe _ _ _).mpr fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp p e o ((producerLeAt_iff_probe _ _ _).mp q e o h)

def fn (k : Nat) (A B : Ty) : Ty :=
  arrow (MaskedRecordPayload.rawField k A B) rowEmpty .top rowEmpty
def endTy (k : Nat) : Ty :=
  arrow (MaskedUniversalPiece.lo k) rowEmpty .top rowEmpty

theorem field_sample (k d r j : Nat) (Q : T) (abs : j ∉ tags Q)
    (yes : ProducerLeAt rowLe r Q (Common.observeTy d (MaskedRecordPayload.rawField k (tagged j) .bottom))) :
    ProducerLeAt rowLe r Q (Common.observeTy d (MaskedUniversalPiece.lo k)) := by
  let p := MaskedRecordPayload.samplePair k
  have h := trans_at yes ((MaskedRecordPayload.equivalent_view k (tagged j) .bottom).1 d r)
  exact p.transfer d r Q j abs h

theorem arrow_sample (k d r j : Nat) (Q : T) (abs : j ∉ tags Q)
    (yes : ProducerLeAt rowLe r (Common.observeTy d (fn k (tagged j) .bottom)) Q) :
    ProducerLeAt rowLe r (Common.observeTy d (endTy k)) Q := by
  cases d with
  | zero => exact yes
  | succ d =>
    simp only [fn,endTy,observeArrow] at *
    cases r with
    | zero =>
      have keep := (C681.UnboundedBundles.source_zero _ _ _ _ _).mp yes
      exact (C681.UnboundedBundles.source_zero _ _ _ _ _).mpr keep
    | succ r =>
      have h := (C681.RankPackets.source_arrow r _ _ _ _ _).mp yes
      exact (C681.RankPackets.source_arrow r _ _ _ _ _).mpr ⟨h.1,
        fun xs m => field_sample k d r j _
          (fun z => abs (meet_support xs _ (fun t mt => branch_support Q xs m t mt) z))
          (h.2.1 xs m),h.2.2⟩

def bound (k : Nat) (a b : Fin n) (sep : a ≠ b) : Bound (Fin n) where
  value v := .inter (v a) (fn k (v a) (v b))
  lower := .bottom
  upper := endTy k
  brackets e := by
    refine ⟨CommonEffectTypeNormalisation.bottom_subtype _,?_⟩
    have ap : Subtype (fn k (e a) (e b)) (endTy k) :=
      C679.ArrowJoin.arrow_mono _ _ ((MaskedUniversalPiece.baseBound a b sep k).brackets e).1 (Common.subtype_refl _)
    exact Common.subtype_trans ((Common.common_inter_is_meet _ _ _).mp (Common.subtype_refl _)).2 ap
  transfer d r Q := by
    constructor
    · intro h
      have z := h (fun _ => .bottom)
      apply (producerLeAt_iff_probe _ _ _).mpr
      intro env o hbot
      exact (producerLeAt_iff_probe _ _ _).mp z env o
        ((CommonFinite.probeAt_inter _ _ _ _).mpr (Or.inl hbot))
    · intro h
      let j := next (tags Q)
      have abs : j ∉ tags Q := next_fresh _
      have z := h (pick a (tagged j) .bottom)
      have ne : b ≠ a := Ne.symm sep
      simp [pick,ne] at z
      exact arrow_sample k d r j Q abs (FreshRootRemoval.drop Q _ d r j abs z)

variable {n : Nat} {α : Type}
def piece (k : Nat) (a b : Fin n) (sep : a ≠ b) : UniversalPiece.Piece n α where
  term := .inter (.var (.inr a)) (.arrow (MaskedUniversalPiece.body k a b) .empty .top .empty)
  pol
    | false => .bottom
    | true => .arrow (.pair (.variant k (.arrow .top .empty .bottom .empty)) .bottom) .empty .top .empty
  den _ := bound k a b sep
  interp _ _ := rfl
  low _ := rfl
  hi _ := rfl

def decode : (t : TyTerm (α ⊕ Fin n)) → Option {p : UniversalPiece.Piece n α // p.term = t}
  | .inter (.var (.inr g)) (.arrow
      (.pair (.union (.variant l (.arrow (.var (.inr a)) .empty (.var (.inr aa)) .empty))
        (.variant k (.var (.inr b)))) (.var (.inr bb))) .empty .top .empty) =>
    if h : l = k ∧ a = aa ∧ b = bb ∧ g = a ∧ a ≠ b then
      some ⟨piece l a b h.2.2.2.2,by simp [piece,MaskedUniversalPiece.body,← h.1,← h.2.1,
        ← h.2.2.1,h.2.2.2.1]⟩
    else none
  | _ => none

end Yulang.I143.C688.MaskedSelected
