import Yulang.I143SplitOpenCompare686

/-! Split required/optional tables transfer both bounds at every finite
observation, provided the optional table includes each required read.
The premise is pointwise on the same authored local assignment. -/
namespace Yulang.I143.C686.SplitOpenEnvelope
open Common (Ty Subtype)
open CommonFinite (producerLeAt_iff_probe)
open C684.UniversalEnvelope (Bound)
open SplitOpenMeet (concrete observe_zero observe_succ)
open SplitOpenCompare (Dominates payload target source)

variable {ι : Type}

theorem concrete_mono {p q p' q' : Nat → Ty} (m c : List Nat)
    (lo : ∀ l ∈ m, Subtype (p l) (p' l)) (hi : ∀ l ∈ c, Subtype (q l) (q' l)) :
    Subtype (concrete p q m c) (concrete p' q' m c) :=
  Common.common_inter_mono (C683.WidthTable.concrete_mono false _ _ m lo)
    (Common.common_union_mono (C683.WidthTable.concrete_mono false _ _ c hi) (Common.subtype_refl _))

theorem lower_dom (p q : Bound ι) (ordered : ∀ e, Subtype (q.value e) (p.value e)) :
    Subtype q.lower p.lower :=
  (p.lower_exact _).mp (fun e => Common.subtype_trans (q.brackets e).1 (ordered e))

theorem upper_dom (p q : Bound ι) (ordered : ∀ e, Subtype (q.value e) (p.value e)) :
    Subtype q.upper p.upper :=
  (q.upper_exact _).mp (fun e => Common.subtype_trans (ordered e) (p.brackets e).2)

theorem from_subtype (d r : Nat) (m : List Nat) (p q : Nat → Ty)
    (h : ∀ l ∈ m, Subtype (q l) (p l)) :
    Dominates r m (fun l => Common.observeTy d (p l)) (fun l => Common.observeTy d (q l)) :=
  fun l lm => (producerLeAt_iff_probe _ _ _).mp (h l lm d r)

def envelope (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c) (P Q : Nat → Bound ι)
    (ordered : ∀ l ∈ m, ∀ e, Subtype ((Q l).value e) ((P l).value e)) : Bound ι where
  value e := concrete (fun l => (P l).value e) (fun l => (Q l).value e) m c
  lower := concrete (fun l => (P l).lower) (fun l => (Q l).lower) m c
  upper := concrete (fun l => (P l).upper) (fun l => (Q l).upper) m c
  brackets e := ⟨concrete_mono m c (fun l _ => ((P l).brackets e).1) (fun l _ => ((Q l).brackets e).1),
    concrete_mono m c (fun l _ => ((P l).brackets e).2) (fun l _ => ((Q l).brackets e).2)⟩
  transfer depth r T := by
    let base : ι → Ty := fun _ => .top
    cases depth with
    | zero =>
      simp only [observe_zero]
      exact ⟨fun h => h base,fun h => h base⟩
    | succ d =>
      simp only [observe_succ]
      let pV e := fun l => Common.observeTy d ((P l).value e)
      let qV e := fun l => Common.observeTy d ((Q l).value e)
      have vDom e : Dominates r m (pV e) (qV e) :=
        from_subtype d r m _ _ (fun l yes => ordered l yes e)
      have loDom : Dominates r m (fun l => Common.observeTy d ((P l).lower)) (fun l => Common.observeTy d ((Q l).lower)) :=
        from_subtype d r m _ _ (fun l yes => lower_dom (P l) (Q l) (ordered l yes))
      have upDom : Dominates r m (fun l => Common.observeTy d ((P l).upper)) (fun l => Common.observeTy d ((Q l).upper)) :=
        from_subtype d r m _ _ (fun l yes => upper_dom (P l) (Q l) (ordered l yes))
      constructor
      · intro h
        have comparisons e := (target T (pV e) (qV e) m c sub r (vDom e)).mp (h e)
        apply (target T _ _ m c sub r loDom).mpr
        refine ⟨(comparisons base).1,?_⟩
        intro l opt mem
        cases opt with
        | false => exact ((P l).transfer d r _).1 (fun e => (comparisons e).2 l false mem)
        | true => exact ((Q l).transfer d r _).1 (fun e => (comparisons e).2 l true mem)
      · intro h
        have comparisons e := (source T (pV e) (qV e) m c sub r (vDom e)).mp (h e)
        apply (source T _ _ m c sub r upDom).mpr
        refine ⟨(comparisons base).1,?_⟩
        intro l opt mem packet found
        cases opt with
        | false => exact ((P l).transfer d r _).2 (fun e => (comparisons e).2 l false mem packet found)
        | true => exact ((Q l).transfer d r _).2 (fun e => (comparisons e).2 l true mem packet found)

end Yulang.I143.C686.SplitOpenEnvelope
