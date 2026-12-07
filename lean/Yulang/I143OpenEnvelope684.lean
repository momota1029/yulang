import Yulang.I143OpenCompare684
import Yulang.I143UniversalEnvelope684

namespace Yulang.I143.C684.OpenOnly
open Common (Ty Subtype)
open UniversalEnvelope (Bound)
variable {ι : Type}
private def baseEnv : ι → Ty := fun _ => .top

theorem concrete_mono {p q : Nat → Ty} (m c : List Nat)
    (ordered : ∀ l ∈ m ++ c, Subtype (p l) (q l)) :
    Subtype (concrete p m c) (concrete q m c) :=
  Common.common_inter_mono
    (C683.WidthTable.concrete_mono false _ _ m (fun l h => ordered l (List.mem_append_left _ h)))
    (Common.common_union_mono
      (C683.WidthTable.concrete_mono false _ _ c (fun l h => ordered l (List.mem_append_right _ h)))
      (Common.subtype_refl _))

def profile (m c : List Nat) (sub : ∀ l ∈ m, l ∈ c) (parts : Nat → Bound ι) : Bound ι where
  value ls := OpenOnly.concrete (fun l => (parts l).value ls) m c
  lower := OpenOnly.concrete (fun l => (parts l).lower) m c
  upper := OpenOnly.concrete (fun l => (parts l).upper) m c
  brackets ls := ⟨OpenOnly.concrete_mono m c (fun l _ => ((parts l).brackets ls).1),
    OpenOnly.concrete_mono m c (fun l _ => ((parts l).brackets ls).2)⟩
  transfer d r Q := by
    cases d with
    | zero =>
      simp only [OpenOnly.observe_zero]
      exact ⟨fun h => h baseEnv,fun h => h baseEnv⟩
    | succ d =>
      simp only [OpenOnly.observe_succ]
      constructor
      · intro h
        have each ls := (OpenOnly.target _ _ m c sub r).mp (h ls)
        exact (OpenOnly.target _ _ m c sub r).mpr ⟨(each baseEnv).1,fun l opt hit =>
          ((parts l).transfer d r _).1 (fun ls => (each ls).2 l opt hit)⟩
      · intro h
        have each ls := (OpenOnly.source _ _ m c sub r).mp (h ls)
        exact (OpenOnly.source _ _ m c sub r).mpr ⟨(each baseEnv).1,fun l opt hit xs found =>
          ((parts l).transfer d r _).2 (fun ls => (each ls).2 l opt hit xs found)⟩

end Yulang.I143.C684.OpenOnly
