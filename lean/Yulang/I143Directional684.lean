import Yulang.I143OpenResume684

/-! A comparison direction may have a certified attained endpoint even when
there is no suitable certificate for the other direction. -/
namespace Yulang.I143.C684.Directional
open Common (Ty Row Subtype rowLe arrow)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe producerLe_iff_probe)
open C681.Rectangles (T branches)
open C681.ArgumentProjection (observeArrow)
open C681.AdaptiveTags (tags next next_fresh)
open C681.StableTagSupport (branch_support)
open C679.NoFiniteProbes (tagged)
open C682.ModularEnvelope (Envelope)
open UpperContext (Upper)
open C683
open CommonEffectRequestGeneration (Computation localEnv)
open Yulang.Core.PresenceGeneration (TyTerm RowTerm)

variable {ι : Type}
private def seed : ι → Ty := fun _ => .top

private theorem trans_at {x y z : T} {r : Nat}
    (xy : ProducerLeAt rowLe r x y) (yz : ProducerLeAt rowLe r y z) :
    ProducerLeAt rowLe r x z :=
  (producerLeAt_iff_probe _ _ _).mpr (fun e o h =>
    (producerLeAt_iff_probe _ _ _).mp xy e o ((producerLeAt_iff_probe _ _ _).mp yz e o h))

structure Selector (ι : Type) where
  value : (ι → Ty) → Ty
  bound : Ty
  bracket : ∀ e, Subtype (value e) bound
  choose : ∀ d r (Q : T),
    (∀ e, ∃ xs ∈ branches Q, ∀ t ∈ xs, ProducerLeAt rowLe r (Common.observeTy d (value e)) t) →
      ∃ xs ∈ branches Q, ∀ t ∈ xs, ProducerLeAt rowLe r (Common.observeTy d bound) t

def Selector.fromTag (p : Envelope ι) : Selector ι where
  value := p.value
  bound := p.upper
  bracket e := (p.brackets e).2
  choose d r Q h := by
    let i := next (tags Q)
    have fresh : i ∉ tags Q := next_fresh _
    obtain ⟨xs,found,good⟩ := h (fun _ => tagged i)
    exact ⟨xs,found,fun t mem =>
      (p.transfer d r t i (fun q => fresh (branch_support Q xs found t mem q))).2 (good t mem)⟩

def Selector.achieved (value : (ι → Ty) → Ty) (bound : Ty) (e : ι → Ty)
    (up : ∀ ls, Subtype (value ls) bound) (attain : Subtype bound (value e)) : Selector ι where
  value := value
  bound := bound
  bracket := up
  choose d r _ h := by
    obtain ⟨xs,mem,ok⟩ := h e
    exact ⟨xs,mem,fun t found => trans_at (attain d r) (ok t found)⟩

structure Lower (ι : Type) where
  value : (ι → Ty) → Ty
  bound : Ty
  bracket : ∀ e, Subtype bound (value e)
  transfer : ∀ d r (Q : T), (∀ e, ProducerLeAt rowLe r Q (Common.observeTy d (value e))) →
      ProducerLeAt rowLe r Q (Common.observeTy d bound)

def Lower.fromBound (p : UniversalEnvelope.Bound ι) : Lower ι where
  value := p.value
  bound := p.lower
  bracket e := (p.brackets e).1
  transfer d r Q := (p.transfer d r Q).1

def Lower.achieved (value : (ι → Ty) → Ty) (bound : Ty) (e : ι → Ty)
    (lo : ∀ ls, Subtype bound (value ls)) (attain : Subtype (value e) bound) : Lower ι where
  value := value
  bound := bound
  bracket := lo
  transfer d r _ h := trans_at (h e) (attain d r)

def arrowLower (a : Selector ι) (b : Lower ι) (ri ro : Row) : Lower ι where
  value ls := arrow (a.value ls) ri (b.value ls) ro
  bound := arrow a.bound ri b.bound ro
  bracket e := C679.ArrowJoin.arrow_mono _ _ (a.bracket e) (b.bracket e)
  transfer := by
    intro d r Q all
    cases d with
    | zero => exact all seed
    | succ d =>
      simp only [observeArrow] at *
      cases r with
      | zero =>
        have each ls := (C682.NestedEnvelope.target_zero _ _ _ _ _).mp (all ls)
        exact (C682.NestedEnvelope.target_zero _ _ _ _ _).mpr
          ⟨(each seed).1,b.transfer d 0 _ (fun ls => (each ls).2)⟩
      | succ r =>
        have each ls := (C681.ResultView.target_full _ _ _ _ _ _).mp (all ls)
        exact (C681.ResultView.target_full _ _ _ _ _ _).mpr
          ⟨(each seed).1,a.choose d r Q (fun ls => (each ls).2.1),
            b.transfer d (r+1) _ (fun ls => (each ls).2.2)⟩

def arrowUpper (a : Lower ι) (b : Upper ι) (ri ro : Row) : Upper ι where
  value ls := arrow (a.value ls) ri (b.value ls) ro
  bound := arrow a.bound ri b.bound ro
  bracket e := C679.ArrowJoin.arrow_mono _ _ (a.bracket e) (b.bracket e)
  transfer := by
    intro d r Q all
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
          fun xs m => a.transfer d r _ (fun ls => (each ls).2.1 xs m),
          fun xs m => b.transfer d (r+1) _ (fun ls => (each ls).2.2 xs m)⟩

end Yulang.I143.C684.Directional
