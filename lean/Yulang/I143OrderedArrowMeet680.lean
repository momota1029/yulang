import Yulang.I143NoFiniteProbes679
import Yulang.I143MeetExtrema679

/-! Ordered arrow domains make the two-point meet exact. Contrary to
assuming distributivity for arbitrary arrow meets, comparison between
the actual domains is a named premise. Then separate the telescope
axes by declaration identity, not by how many times each name appears. -/
namespace Yulang.I143.C680.OrderedArrowMeet

open Yulang.I143.C679
open Common (Ty Row Subtype Equivalent arrow)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)
open NoFiniteProbes (edge)
open CommonEffectTypeNormalisation (bottom_subtype subtype_top inter_upper_iff)
open CommonEffectUniversalArms (union_le_iff)

theorem meet_ordered (C A D B : Ty) (ri ro : Row) (dom : Subtype C A) :
    Equivalent (.inter (arrow A ri B ro) (arrow C ri D ro))
      (arrow A ri (.inter B D) ro) := by
  apply (CommonCanonicalShapes.equivalent_iff_probes _ _).mpr
  intro depth rank env obs
  cases depth <;> cases rank <;> cases obs <;>
    simp [Common.arrow,Common.observeTy,CommonSyntax.Layer.evalAt,
      CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep]
  case succ.succ.arrowArgument =>
    rename_i depth rank name
    intro lower next obs demand
    exact lower next obs
      ((CommonFinite.producerLe_iff_probe _ _).mp (dom depth) rank next obs demand)

theorem union_self (r : Ty) : Equivalent (.union r r) r :=
  ⟨(union_le_iff _ _ _).mpr ⟨Common.subtype_refl _,Common.subtype_refl _⟩,
    ((union_le_iff _ _ _).mp (Common.subtype_refl (.union r r))).1⟩

theorem inter_bottom (r : Ty) : Equivalent (.inter r .bottom) .bottom :=
  ⟨((inter_upper_iff _ _ _).mp (Common.subtype_refl (.inter r .bottom))).2,
    (inter_upper_iff _ _ _).mpr ⟨bottom_subtype _,Common.subtype_refl _⟩⟩

variable {n : Nat}

def low : Fin n → Ty := fun _ => .bottom

def high (j : Fin n) : Fin n → Ty := fun i => if i = j then .top else .bottom

def envelope (ri ro : Row) (r : Ty) : Ty :=
  arrow (edge (edge .bottom .top) .bottom) ri r ro

def atAxes (i j k : Fin n) (ri ro : Row) (r : Ty) (ls : Fin n → Ty) : Ty :=
  arrow (edge (edge (ls i) (ls j)) (ls k)) ri r ro

theorem pointwise_bound (i j k : Fin n) (ri ro : Row) (r : Ty) (ls : Fin n → Ty) :
    Subtype (atAxes i j k ri ro r ls) (envelope ri ro r) :=
  ArrowJoin.arrow_mono _ _
    (ArrowJoin.arrow_mono _ _
      (ArrowJoin.arrow_mono _ _ (bottom_subtype _) (subtype_top _)) (bottom_subtype _))
    (Common.subtype_refl _)

/-- If the inner input and output indices differ, the canonical maximum
is the actual join of two assignments. The final output index may still
coincide with the inner output index: the meet proof, not a false claim
about one assignment realizing both extrema, handles that case. -/
theorem actual_pair_join (i j k : Fin n) (distinct : i ≠ j) (ri ro : Row) (r : Ty) :
    Equivalent (.union (atAxes i j k ri ro r (high j)) (atAxes i j k ri ro r low))
      (envelope ri ro r) := by
  have narrow : Subtype (edge .bottom .bottom) (edge .bottom .top) :=
    ArrowJoin.arrow_mono _ _ (Common.subtype_refl _) (subtype_top _)
  let h := high j k
  let A := edge (edge .bottom .top) h
  let B := edge (edge .bottom .bottom) .bottom
  have pairEq : Equivalent (.inter A B) (edge (edge .bottom .top) .bottom) :=
    (meet_ordered _ _ _ _ _ _ narrow) |> fun first => Common.equivalent_trans first
      ⟨ArrowJoin.arrow_mono _ _ (Common.subtype_refl _) (inter_bottom h).1,
        ArrowJoin.arrow_mono _ _ (Common.subtype_refl _) (inter_bottom h).2⟩
  have sourceEq :
      (.union (atAxes i j k ri ro r (high j)) (atAxes i j k ri ro r low) : Ty) =
        .union (arrow A ri r ro) (arrow B ri r ro) := by
    unfold atAxes low A B h
    simp only [high, distinct, ite_false, ite_true]
  rw [sourceEq]
  exact Common.equivalent_trans (CommonCanonicalShapes.arrow_union_group A B r r ri ro)
    ⟨ArrowJoin.arrow_mono ri ro pairEq.2 (union_self r).1,
      ArrowJoin.arrow_mono ri ro pairEq.1 (union_self r).2⟩

theorem universal (i j k : Fin n) (distinct : i ≠ j) (ri ro : Row) (r out : Ty) :
    (∀ ls, Subtype (atAxes i j k ri ro r ls) out) ↔ Subtype (envelope ri ro r) out := by
  constructor
  · intro all
    exact Common.subtype_trans (actual_pair_join i j k distinct ri ro r).2
      ((union_le_iff _ _ _).mpr ⟨all _,all _⟩)
  · intro bound ls
    exact Common.subtype_trans (pointwise_bound i j k ri ro r ls) bound

/-- When the inner output index also differs from the outer result, the
sharply typed envelope is attained at one of the two assignments. -/
theorem attained (i j k : Fin n) (hi : i ≠ j) (hk : k ≠ j) (ri ro : Row) (r : Ty) :
    atAxes i j k ri ro r (high j) = envelope ri ro r := by
  simp only [atAxes,high,hi,ite_false,ite_true,hk,envelope,edge]


end Yulang.I143.C680.OrderedArrowMeet
