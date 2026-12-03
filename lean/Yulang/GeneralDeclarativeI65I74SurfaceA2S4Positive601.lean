import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Goal601

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open CommonNominalFullCarrier (Ty Subtype Equivalent observeTy subtype_trans subtype_refl)
open CommonNominalFullDemand
local notation "recTy" => CommonNominalFullCarrier.record

private theorem close_outer (l : Nat) (p : Ty) :
    closePositive l p =
      .union (.record l (.block (recipeLayers l p) 0) .emptyRecord) p := by
  change CommonNominalSyntax.Layer.union _ ((p.map Sum.inr).map
    (CommonNominalSyntax.rawRef (recipeLayers l p))) = _
  rw [CommonNominalSyntax.Layer.map_comp]
  change CommonNominalSyntax.Layer.union _ (p.map id) = _
  rw [CommonNominalSyntax.Layer.map_id]
  rfl

theorem closePositive_unfolds_at_every_depth (l d : Nat) (p : Ty) :
    observeTy d (closePositive l p) =
      .union (observeTy d (recTy l (closePositive l p) .emptyRecord)) (observeTy d p) := by
  calc
    observeTy d (closePositive l p) =
      observeTy d (.union (.record l (.block (recipeLayers l p) 0) .emptyRecord) p) :=
        congrArg (observeTy d) (close_outer l p)
    _ = _ := by cases d <;> rfl

theorem selfRecord_unfolds_at_every_depth (l d : Nat) :
    observeTy d (selfRecord l) =
      observeTy d (recTy l (selfRecord l) .emptyRecord) := by
  cases d <;> rfl

theorem closePositive_contains_original_parameter (l : Nat) (p : Ty) :
    Subtype p (closePositive l p) := by
  intro d
  rw [closePositive_unfolds_at_every_depth]
  exact producerLe_union_right _ _

theorem closePositive_satisfies_the_one_way_record_bound (l : Nat) (p : Ty) :
    Subtype (recTy l (closePositive l p) .emptyRecord) (closePositive l p) := by
  intro d
  rw [closePositive_unfolds_at_every_depth]
  exact producerLe_union_left _ _

/-- This is a least *post-fixed extension of the supplied parameter* at
the positive recursive position. It is not a lower bound on the
invariant nominal receiver. -/
theorem closePositive_is_least_postfixed_extension (l : Nat) {p x : Ty}
    (over : Subtype p x) (closed : Subtype (recTy l x .emptyRecord) x) :
    Subtype (closePositive l p) x := by
  intro d
  induction d with
  | zero =>
    rw [closePositive_unfolds_at_every_depth]
    exact (producerLe_union_iff _ _ _).mpr ⟨closed 0,over 0⟩
  | succ n ih =>
    rw [closePositive_unfolds_at_every_depth]
    apply (producerLe_union_iff _ _ _).mpr
    constructor
    · have recOrder := producerLe_record_mono l ih
        (producerLe_refl (observeTy (n+1) (.emptyRecord : Ty)))
      exact producerLe_trans recOrder (closed (n+1))
    · exact over (n+1)

theorem closePositive_retracts_an_original_postfixed_parameter (l : Nat) {p : Ty}
    (closed : Subtype (recTy l p .emptyRecord) p) :
    Equivalent (closePositive l p) p :=
  ⟨closePositive_is_least_postfixed_extension l (subtype_refl _) closed,
    closePositive_contains_original_parameter l p⟩

theorem selfRecord_below_every_postfixed_type (l : Nat) {x : Ty}
    (closed : Subtype (recTy l x .emptyRecord) x) : Subtype (selfRecord l) x := by
  intro d
  induction d with
  | zero => exact closed 0
  | succ n ih =>
    rw [selfRecord_unfolds_at_every_depth]
    have recOrder := producerLe_record_mono l ih
      (producerLe_refl (observeTy (n+1) (.emptyRecord : Ty)))
    exact producerLe_trans recOrder (closed (n+1))

theorem closePositive_bottom_is_the_canonical_self_record (l : Nat) :
    Equivalent (closePositive l .bottom) (selfRecord l) := by
  have bot : Subtype (.bottom : Ty) (selfRecord l) := by
    intro d
    apply (producerLe_iff_probe _ _).mpr
    intro rank env obs _
    exact probeAt_bottom rank obs
  have fixed : Subtype (recTy l (selfRecord l) .emptyRecord) (selfRecord l) := by
    intro d
    rw [←selfRecord_unfolds_at_every_depth]
    exact producerLe_refl _
  exact ⟨closePositive_is_least_postfixed_extension l bot fixed,
    selfRecord_below_every_postfixed_type l (closePositive_satisfies_the_one_way_record_bound l .bottom)⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
