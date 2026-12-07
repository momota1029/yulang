import Yulang.I143AxisDichotomy680
import Yulang.I143RepeatedPartial680

/-! Compute a fresh separating tag from the root-layer finite
approximations of the actual proposed samples. This constructs the
witness, rather than looking through concrete types to find one. -/
namespace Yulang.I143.C680.FreshWitness
open Yulang.I143.C679
open NoFiniteProbes (tagged onlyTag seesTag)
open Common (Ty Row Subtype)
open CommonFinite (MaskedProbeStep ProbeAt ProbeStep)
open OrderedArrowMeet (atAxes)
open Yulang.I143.C678.PairTreeExtrema (imageJoin imageJoin_le)

def cut : CommonFinite.Ty Row → Nat
  | .variant i _ => i + 1
  | .inter l r | .union l r => max (cut l) (cut r)
  | .mask _ l => cut l
  | _ => 0

theorem probe_stable (t : CommonFinite.Ty Row) (i j : Nat)
    (hi : cut t ≤ i) (hj : cut t ≤ j)
    (e : CommonFinite.Environment Row) (p : CommonFinite.Ty Row → CommonFinite.Ty Row → Prop)
    (mask : List Nat) :
    MaskedProbeStep Common.rowLe e p mask t (.variant i .trivial) ↔
      MaskedProbeStep Common.rowLe e p mask t (.variant j .trivial) := by
  induction t generalizing mask <;> try rfl
  case variant label payload ih =>
    have his : label < i := Nat.lt_of_succ_le hi
    have hjs : label < j := Nat.lt_of_succ_le hj
    simp [MaskedProbeStep,Nat.ne_of_lt his,Nat.ne_of_lt hjs]
  case inter l r il ir =>
    simp only [cut,Nat.max_le] at hi hj
    exact or_congr (il hi.1 hj.1 mask) (ir hi.2 hj.2 mask)
  case union l r il ir =>
    simp only [cut,Nat.max_le] at hi hj
    exact and_congr (il hi.1 hj.1 mask) (ir hi.2 hj.2 mask)
  case mask more l il => exact il hi hj (mask ++ more)

theorem both_or_neither (t : Ty) (i j : Nat)
    (hi : cut (Common.observeTy 1 t) ≤ i) (hj : cut (Common.observeTy 1 t) ≤ j) :
    seesTag t i ↔ seesTag t j := by
  unfold seesTag ProbeAt ProbeStep
  exact probe_stable _ _ _ hi hj _ _ _

def choose : List Ty → Nat
  | [] => 0
  | t :: later => max (cut (Common.observeTy 1 t)) (choose later)

theorem choose_ge (samples : List Ty) (t : Ty) (given : t ∈ samples) :
    cut (Common.observeTy 1 t) ≤ choose samples := by
  induction samples with
  | nil => cases given
  | cons u rest ih =>
    rcases List.mem_cons.mp given with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem choose_sound (samples : List Ty) (t : Ty) (member : t ∈ samples) :
    ¬ onlyTag t (choose samples) := by
  intro unique
  have clear := choose_ge samples t member
  have first := (unique _).mpr rfl
  have last := (both_or_neither t _ _ clear (Nat.le_trans clear (Nat.le_succ _))).mp first
  exact Nat.succ_ne_self _ ((unique _).mp last)

def sampleBound (i k : Fin n) (ri ro : Row) (r : Ty)
    (first : Fin n → Ty) (more : List (Fin n → Ty)) : Ty :=
  imageJoin (atAxes i i k ri ro r) first more

def separator (i : Fin n) (first : Fin n → Ty) (more : List (Fin n → Ty)) : Fin n → Ty :=
  fun _ => tagged (choose ((first :: more).map (fun ls => ls i)))

theorem computed_counterexample (i k : Fin n) (ri ro : Row) (r : Ty)
    (first : Fin n → Ty) (more : List (Fin n → Ty)) :
    (∀ ls ∈ first :: more, Subtype (atAxes i i k ri ro r ls) (sampleBound i k ri ro r first more)) ∧
    ¬ Subtype (atAxes i i k ri ro r (separator i first more)) (sampleBound i k ri ro r first more) := by
  refine ⟨(imageJoin_le _ _ _ _).mp (Common.subtype_refl _),?_⟩
  intro h
  have grouped := ArrowJoin.join (AxisDichotomy.domain i k) (fun _ => r) ri ro first more
  have bad := Common.subtype_trans h grouped.1
  apply AxisDichotomy.not_common_domain i k first more _
    (fun ls member => choose_sound _ _ (List.mem_map.mpr ⟨ls,member,rfl⟩))
  exact ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp bad).1


private def lift (a : Ty) : Fin 2 → Ty := fun i => if i = 0 then a else .bottom

/-- The same witness survives reduction to one local axis. Sampling
the compacted form is no more complete than sampling the source. -/
theorem compact_counterexample (ri ro : Row) (r first : Ty) (more : List Ty) :
    let upper := sampleBound 0 1 ri ro r (lift first) (more.map lift)
    (∀ a ∈ first :: more, Subtype (RepeatedPartial.residualArrow ri ro r a) upper) ∧
    ¬ Subtype (RepeatedPartial.residualArrow ri ro r (tagged (choose (first :: more)))) upper := by
  dsimp only
  have both := computed_counterexample 0 1 ri ro r (lift first) (more.map lift)
  constructor
  · intro a member
    have found : lift a ∈ lift first :: more.map lift :=
      List.mem_map.mpr ⟨a,member,rfl⟩
    exact both.1 (lift a) found
  · intro false
    have names : ((lift first :: more.map lift).map (fun (ls : Fin 2 → Ty) => ls 0)) = first :: more := by
      simp [lift,List.map_map,Function.comp_def]
    let t := tagged (choose (first :: more))
    have point : Subtype (atAxes (0 : Fin 2) 0 1 ri ro r (fun _ => t))
        (RepeatedPartial.residualArrow ri ro r t) :=
      ArrowJoin.arrow_mono ri ro
        (ArrowJoin.arrow_mono Common.rowEmpty Common.rowEmpty
          (Common.subtype_refl (NoFiniteProbes.inner t))
          (CommonEffectTypeNormalisation.bottom_subtype t))
        (Common.subtype_refl r)
    apply both.2
    unfold separator
    rw [names]
    exact Common.subtype_trans point false

end Yulang.I143.C680.FreshWitness
