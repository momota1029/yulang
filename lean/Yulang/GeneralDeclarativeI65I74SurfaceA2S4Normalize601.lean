import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Recipe601

/-! The computed graph and the compact positive recipe agree at every
observation, including arbitrary nominal substitutions in the holes. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
open CommonNominalFullCarrier (Ty Equivalent observeTy)
open CommonNominalFullDemand
abbrev FTy := CommonNominalFullDemand.Ty Common.Row
local notation "RLe" => ProducerLe Common.rowLe
local notation "REq" => ProducerEq Common.rowLe
local notation "recTy" => CommonNominalFullCarrier.record

private theorem parameter_back (body : List NLayer) (p : Ty) :
    (p.map Sum.inr).map (CommonNominalSyntax.rawRef body) = p := by
  rw [CommonNominalSyntax.Layer.map_comp]
  change p.map id = p
  exact CommonNominalSyntax.Layer.map_id _

private theorem two_outer (l : Nat) (p : Ty) :
    pack (twoBody l p) 0 =
      .union (.union (.record l (.block (twoBody l p) 0) .emptyRecord) .bottom)
        (.union (.inter p .top) .bottom) := by
  change CommonNominalSyntax.Layer.union (.union (.record l (.block (twoBody l p) 0) .emptyRecord) .bottom)
    (.union (.inter ((p.map Sum.inr).map (CommonNominalSyntax.rawRef (twoBody l p))) .top) .bottom) = _
  rw [parameter_back]

private theorem three_outer (l : Nat) (p q : Ty) :
    pack (threeBody l p q) 0 =
      .union (.union (.record l (.block (threeBody l p q) 0) .emptyRecord)
        (.union (.record l (.block (threeBody l p q) 0) .emptyRecord) .bottom))
        (.union (.inter p .top) (.union (.inter q .top) .bottom)) := by
  change CommonNominalSyntax.Layer.union (.union (.record l (.block (threeBody l p q) 0) .emptyRecord)
        (.union (.record l (.block (threeBody l p q) 0) .emptyRecord) .bottom))
    (.union (.inter ((p.map Sum.inr).map (CommonNominalSyntax.rawRef (threeBody l p q))) .top)
      (.union (.inter ((q.map Sum.inr).map (CommonNominalSyntax.rawRef (threeBody l p q))) .top) .bottom)) = _
  rw [parameter_back,parameter_back]

private def sampleTwo (r p : FTy) : FTy :=
  .union (.union r .bottom) (.union (.inter p .top) .bottom)
private def sampleThree (r p q : FTy) : FTy :=
  .union (.union r (.union r .bottom)) (.union (.inter p .top) (.union (.inter q .top) .bottom))

private theorem observe_two (l d : Nat) (p : Ty) :
    observeTy d (pack (twoBody l p) 0) =
      sampleTwo (observeTy d (recTy l (pack (twoBody l p) 0) .emptyRecord)) (observeTy d p) := by
  calc
    observeTy d (pack (twoBody l p) 0) = _ := congrArg (observeTy d) (two_outer l p)
    _ = _ := by cases d <;> rfl

private theorem observe_three (l d : Nat) (p q : Ty) :
    observeTy d (pack (threeBody l p q) 0) =
      sampleThree (observeTy d (recTy l (pack (threeBody l p q) 0) .emptyRecord))
        (observeTy d p) (observeTy d q) := by
  calc
    observeTy d (pack (threeBody l p q) 0) = _ := congrArg (observeTy d) (three_outer l p q)
    _ = _ := by cases d <;> rfl

private theorem reflF (a : FTy) : REq a a := ⟨producerLe_refl _,producerLe_refl _⟩
private theorem transF {a b c : FTy} (x : REq a b) (y : REq b c) : REq a c :=
  ⟨producerLe_trans x.1 y.1,producerLe_trans y.2 x.2⟩

private theorem finite_bottom (t : FTy) : RLe .bottom t := by
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs _
  exact probeAt_bottom rank obs

private theorem finite_top (t : FTy) : RLe t .top := by
  apply (producerLe_iff_probe _ _).mpr
  intro rank env obs ht
  cases rank <;> cases obs <;> simp only [ProbeAt,ProbeStep,MaskedProbeStep] at ht
  all_goals try contradiction
  all_goals exact probeStep_trivial _

private theorem pad_zero (a : FTy) : REq (.union a .bottom) a :=
  ⟨(producerLe_union_iff _ _ _).mpr ⟨producerLe_refl _,finite_bottom _⟩,producerLe_union_left _ _⟩

private theorem pad_top (a : FTy) : REq (.inter a .top) a :=
  ⟨((producerLe_inter_iff _ _ _).mp (producerLe_refl _)).1,
    (producerLe_inter_iff _ _ _).mpr ⟨producerLe_refl _,finite_top _⟩⟩

private theorem drop_repeat (a : FTy) : REq (.union a a) a :=
  ⟨(producerLe_union_iff _ _ _).mpr ⟨producerLe_refl _,producerLe_refl _⟩,producerLe_union_left _ _⟩

private theorem norm_two (r p : FTy) : REq (sampleTwo r p) (.union r p) :=
  producerEq_union (pad_zero r) (transF (pad_zero _) (pad_top p))

private theorem norm_three (r p q : FTy) : REq (sampleThree r p q) (.union r (.union p q)) :=
  producerEq_union
    (transF (producerEq_union (reflF r) (pad_zero r)) (drop_repeat r))
    (producerEq_union (pad_top p) (transF (pad_zero _) (pad_top q)))

theorem computed_unaliased_pack_equivalent_to_specialized_positive_recipe (l : Nat) (p : Ty) :
    Equivalent (pack (twoBody l p) 0) (closePositive l p) := by
  have all (d : Nat) : REq (observeTy d (pack (twoBody l p) 0)) (observeTy d (closePositive l p)) := by
    induction d with
    | zero =>
      rw [observe_two,closePositive_unfolds_at_every_depth]
      exact norm_two _ _
    | succ d ih =>
      rw [observe_two,closePositive_unfolds_at_every_depth]
      exact transF (norm_two _ _) (producerEq_union
        ⟨producerLe_record_mono l ih.1 (producerLe_refl _),
         producerLe_record_mono l ih.2 (producerLe_refl _)⟩
        (reflF _))
  exact ⟨fun d => (all d).1,fun d => (all d).2⟩

theorem computed_aliased_pack_equivalent_to_one_joint_parameter (l : Nat) (p q : Ty) :
    Equivalent (pack (threeBody l p q) 2) (closePositive l (.union p q)) := by
  rw [←actual_three_packed_return_and_item_share_the_layer]
  have all (d : Nat) : REq (observeTy d (pack (threeBody l p q) 0))
      (observeTy d (closePositive l (.union p q))) := by
    induction d with
    | zero =>
      rw [observe_three,closePositive_unfolds_at_every_depth]
      exact norm_three _ _ _
    | succ d ih =>
      rw [observe_three,closePositive_unfolds_at_every_depth]
      exact transF (norm_three _ _ _) (producerEq_union
        ⟨producerLe_record_mono l ih.1 (producerLe_refl _),
         producerLe_record_mono l ih.2 (producerLe_refl _)⟩
        (reflF _))
  exact ⟨fun d => (all d).1,fun d => (all d).2⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4.Kernel
