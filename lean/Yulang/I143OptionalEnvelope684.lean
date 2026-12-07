import Yulang.I143OptionalCompare684

/-! Both logical extrema transfer through a closed record profile. -/
namespace Yulang.I143.C684.OptionalOnly
open Common (Ty Row Subtype rowLe)
open CommonFinite (ProducerLeAt producerLeAt_iff_probe)
open C682.ModularEnvelope (Envelope)
open C681.AdaptiveTags (tags)
open C681.RankPackets (branchUnion)
open C681.UnboundedBundles (union_support)

theorem concrete_mono {p q : Nat → Ty} (m c : List Nat)
    (ordered : ∀ l ∈ m ++ c, Subtype (p l) (q l)) :
    Subtype (concrete p m c) (concrete q m c) :=
  Common.common_inter_mono
    (C683.WidthTable.concrete_mono false _ _ m (fun l h => ordered l (List.mem_append_left _ h)))
    (Common.common_union_mono
      (C683.WidthTable.concrete_mono true _ _ c (fun l h => ordered l (List.mem_append_right _ h)))
      (Common.subtype_refl _))

def envelope {ι : Type} (m c : List Nat)
    (parts : Nat → Envelope ι) : Envelope ι where
  value ls := concrete (fun l => (parts l).value ls) m c
  lower := concrete (fun l => (parts l).lower) m c
  upper := concrete (fun l => (parts l).upper) m c
  brackets ls := ⟨concrete_mono m c (fun l _ => ((parts l).brackets ls).1),
    concrete_mono m c (fun l _ => ((parts l).brackets ls).2)⟩
  transfer d r Q i fresh := by
    cases d with
    | zero => simp only [observe_zero]; exact ⟨id,id⟩
    | succ d =>
      simp only [observe_succ]
      constructor
      · intro h
        obtain ⟨base,body⟩ := (target _ _ m c r).mp h
        exact (target _ _ m c r).mpr ⟨base,fun l opt hit =>
          ((parts l).transfer d r _ i
            (fun q => fresh (C682.FieldChannels.view_support l Q opt q))).1 (body l opt hit)⟩
      · intro h
        obtain ⟨base,body⟩ := (source _ _ m c r).mp h
        exact (source _ _ m c r).mpr ⟨base,fun l opt hit xs found =>
          ((parts l).transfer d r _ i
            (fun q => fresh (union_support xs _ (C682.FieldChannels.supports l Q [] opt xs found) q))).2
              (body l opt hit xs found)⟩

end Yulang.I143.C684.OptionalOnly
