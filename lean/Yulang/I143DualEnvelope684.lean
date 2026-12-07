import Yulang.I143DualCompare684

/-! The mandatory and optional payloads may use different witnesses.
Pointwise coherence of the source implies coherence of both exact bounds. -/
namespace Yulang.I143.C684.DualChannels
open Common (Ty Subtype rowLe)
open CommonFinite (ProducerLeAt)
open UniversalEnvelope (Bound)
open SplitChannels (Tracks)

theorem concrete_mono {p q : Bool → Nat → Ty} (m c : List Nat)
    (ordered : ∀ opt l, Tracks m c opt l → Subtype (p opt l) (q opt l)) :
    Subtype (concrete p m c) (concrete q m c) :=
  Common.common_inter_mono
    (C683.WidthTable.concrete_mono false _ _ m (ordered false))
    (Common.common_union_mono (C683.WidthTable.concrete_mono true _ _ c (ordered true))
      (Common.subtype_refl _))

variable {ι : Type}

theorem coherence_lower (m c : List Nat) (parts : Bool → Nat → Bound ι)
    (valid : ∀ v, Coherent (fun opt l => (parts opt l).value v) m c) :
    Coherent (fun opt l => (parts opt l).lower) m c := by
  intro l hm hc
  apply ((parts false l).lower_exact _).mp
  intro v
  exact Common.subtype_trans ((parts true l).brackets v).1 (valid v l hm hc)

theorem coherence_upper (m c : List Nat) (parts : Bool → Nat → Bound ι)
    (valid : ∀ v, Coherent (fun opt l => (parts opt l).value v) m c) :
    Coherent (fun opt l => (parts opt l).upper) m c := by
  intro l hm hc
  apply ((parts true l).upper_exact _).mp
  intro v
  exact Common.subtype_trans (valid v l hm hc) ((parts false l).brackets v).2

def envelope (m c : List Nat) (parts : Bool → Nat → Bound ι)
    (valid : ∀ v, Coherent (fun opt l => (parts opt l).value v) m c) : Bound ι where
  value ls := concrete (fun opt l => (parts opt l).value ls) m c
  lower := concrete (fun opt l => (parts opt l).lower) m c
  upper := concrete (fun opt l => (parts opt l).upper) m c
  brackets ls := ⟨concrete_mono m c (fun opt l _ => ((parts opt l).brackets ls).1),
    concrete_mono m c (fun opt l _ => ((parts opt l).brackets ls).2)⟩
  transfer d r Q := by
    let seed : ι → Ty := fun _ => .top
    cases d with
    | zero =>
      simp only [observe_zero]
      exact ⟨fun h => h seed,fun h => h seed⟩
    | succ d =>
      simp only [observe_succ]
      have fits ls := fit_observed d r _ m c (valid ls)
      have lo := fit_observed d r _ m c (coherence_lower m c parts valid)
      have hi := fit_observed d r _ m c (coherence_upper m c parts valid)
      constructor
      · intro h
        have each ls := (target _ _ m c r (fits ls)).mp (h ls)
        exact (target _ _ m c r lo).mpr ⟨(each seed).1,fun l opt hit =>
          ((parts opt l).transfer d r _).1 (fun ls => (each ls).2 l opt hit)⟩
      · intro h
        have each ls := (source _ _ m c r (fits ls)).mp (h ls)
        exact (source _ _ m c r hi).mpr ⟨(each seed).1,fun l opt hit xs found =>
          ((parts opt l).transfer d r _).2 (fun ls => (each ls).2 l opt hit xs found)⟩

end Yulang.I143.C684.DualChannels
