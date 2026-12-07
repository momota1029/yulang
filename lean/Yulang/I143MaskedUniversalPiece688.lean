import Yulang.I143MaskedRecordPayload688

/-! Bridge the masked comparison to the existing two-sided universal
interface for the original syntax, including the constant upper end.
The side condition is source slot distinctness, not an answer from the
solver. No record or residual is rewritten by this module. -/
namespace Yulang.I143.C688.MaskedUniversalPiece
open Common (Ty Subtype rowLe rowEmpty)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C681.AdaptiveTags (tags next next_fresh)
open Yulang.I143.C684
open CommonEffectRequestGeneration (Computation localEnv)
open Core.PresenceGeneration (TyTerm)
open MaskedRecordPayload (rawField samplePair equivalent_view)

def lo (k : Nat) := Common.pair (Common.variant k SplitSampling.lower) .bottom
def hi (k : Nat) := Common.pair (Common.variant k .top) .top

theorem hi_bracket (l : Nat) (A B : Ty) : Subtype (rawField l A B) (hi l) := by
  have v (x : Ty) : Subtype (Common.variant l x) (Common.variant l .top) :=
    (Common.common_variant_iff l _ _).mpr (CommonEffectTypeNormalisation.subtype_top _)
  exact (Common.common_pair_iff _ _ _ _).mpr
    ⟨(Common.common_union_is_join _ _ _).mpr ⟨v _,v _⟩,CommonEffectTypeNormalisation.subtype_top _⟩

theorem at_hi (l : Nat) : Subtype (hi l) (rawField l .top .top) := by
  have h := ((Common.common_union_is_join (Common.variant l (SplitSampling.f .top))
    (Common.variant l .top) _).mp (Common.subtype_refl _)).2
  exact (Common.common_pair_iff _ _ _ _).mpr ⟨h,Common.subtype_refl _⟩

private theorem trans_at {X Y Z : T} {r : Nat}
    (p : ProducerLeAt rowLe r X Y) (q : ProducerLeAt rowLe r Y Z) : ProducerLeAt rowLe r X Z :=
  (producerLeAt_iff_probe _ _ _).mpr fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp p e o ((producerLeAt_iff_probe _ _ _).mp q e o h)

def pick (a : Fin n) (A B : Ty) (i : Fin n) : Ty := if i = a then A else B

def baseBound (a b : Fin n) (ab : a ≠ b) (k : Nat) : UniversalEnvelope.Bound (Fin n) where
  value e := rawField k (e a) (e b)
  lower := lo k
  upper := hi k
  brackets e := ⟨((MaskedRecordPayload.exact_field k _).mpr (Common.subtype_refl _)) _ _,hi_bracket _ _ _⟩
  transfer d r Q := by
    constructor
    · intro all
      let cert := samplePair k
      let j := next (tags Q)
      have h := all (pick a (C679.NoFiniteProbes.tagged j) .bottom)
      have sep : b ≠ a := Ne.symm ab
      simp [pick,sep] at h
      have pairEq : cert.value (cert.sample j) =
          cert.value (Sum.elim (fun _ => C679.NoFiniteProbes.tagged j) (fun _ => .bottom)) := rfl
      have bridge := (equivalent_view k (C679.NoFiniteProbes.tagged j) .bottom).1 d r
      have fresh : j ∉ tags Q := next_fresh _
      apply cert.transfer d r Q j fresh
      rw [pairEq]
      exact trans_at h bridge
    · intro all
      exact trans_at (at_hi k d r) (all (fun _ => .top))

variable {n : Nat} {α : Type}
def body (l : Nat) (a b : Fin n) : TyTerm (α ⊕ Fin n) :=
  .pair (.union (.variant l (.arrow (.var (.inr a)) .empty (.var (.inr a)) .empty))
    (.variant l (.var (.inr b)))) (.var (.inr b))

def piece (l : Nat) (a b : Fin n) (different : a ≠ b) : UniversalPiece.Piece n α where
  term := body l a b
  pol
    | false => .pair (.variant l (.arrow .top .empty .bottom .empty)) .bottom
    | true => .pair (.variant l .top) .top
  den _ := baseBound a b different l
  interp _ _ := rfl
  low _ := rfl
  hi _ := rfl

def decode : (t : TyTerm (α ⊕ Fin n)) → Option {p : UniversalPiece.Piece n α // p.term = t}
  | .pair (.union (.variant l (.arrow (.var (.inr a)) .empty (.var (.inr aa)) .empty))
      (.variant k (.var (.inr b)))) (.var (.inr bb)) =>
    if h : l = k ∧ a = aa ∧ b = bb ∧ a ≠ b then
      some ⟨piece l a b h.2.2.2,by simp [piece,body,← h.1,← h.2.1,← h.2.2.1]⟩
    else none
  | _ => none

end Yulang.I143.C688.MaskedUniversalPiece
