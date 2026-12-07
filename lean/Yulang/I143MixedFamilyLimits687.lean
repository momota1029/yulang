import Yulang.I143FreshVariantBound687

/-! Neither one actual instance nor a prechosen finite list supplies
the upper bound of this semantic family. -/
namespace Yulang.I143.C687.MixedFamilyLimits
open Common (Ty Row rowLe Subtype)
open CommonFinite (ProbeAt ProducerLeAt producerLeAt_iff_probe)
open C681.Rectangles (T)
open C685.ArrowShape (E probe_eq)
open C685.DeliverDecision (bottomLike)
open FreshVariantBound (cell upper observe_cell observe_upper)

def rootBottom {ι : Type} : CommonSyntax.Layer Row ι → Bool
  | .bottom => true
  | .union a b => rootBottom a && rootBottom b
  | .inter a b => rootBottom a || rootBottom b
  | .mask _ a => rootBottom a
  | _ => false

theorem preserves {ι : Type} (A : CommonSyntax.Layer Row ι) (z : ι → T) (d : Nat) :
    bottomLike (A.evalAt d z) = rootBottom A := by
  induction A <;> simp_all [CommonSyntax.Layer.evalAt,rootBottom,bottomLike]
  case recordDefault => cases d <;> rfl

theorem bottom_test (A : Ty) : Subtype A .bottom ↔ rootBottom A = true := by
  constructor
  · intro cmp
    have seen := (C686.RootExtrema.bottom_exact (Common.observeTy 0 A) 0).mp (cmp 0 0)
    rwa [Common.observeTy,preserves] at seen
  · intro test d r
    apply (C686.RootExtrema.bottom_exact _ _).mpr
    rw [Common.observeTy,preserves,test]

theorem upper_not_bottom (B : Ty) (i o : Row) : ¬ Subtype (upper B i o) .bottom := by
  intro check
  have squeeze := (bottom_test _).mp check
  contradiction

/-- Nonattainment already follows from just the depth-one argument
and depth-zero root comparisons. -/
theorem not_attained (A B : Ty) (i o : Row) : ¬ Subtype (upper B i o) (cell A B i o) := by
  intro whole
  let U : T := Common.observeTy 0 A
  let e : E := ⟨fun _ => U,fun _ => []⟩
  have yes : ProbeAt rowLe 1 e (Common.observeTy 1 (cell A B i o)) (.arrowArgument 0) := by
    rw [observe_cell,CommonFinite.probeAt_inter]
    exact Or.inr (fun _ _ yes => yes)
  have h := (producerLeAt_iff_probe _ _ _).mp (whole 1 1) e (.arrowArgument 0) yes
  rw [observe_upper,probe_eq] at h
  change ∀ (q : E) (z : Common.Observation), ProbeAt rowLe 0 q .bottom z → ProbeAt rowLe 0 q U z at h
  have d : ProducerLeAt rowLe 0 U .bottom := (producerLeAt_iff_probe _ _ _).mpr h
  have good := (C686.RootExtrema.bottom_exact _ _).mp d
  have root : rootBottom A = true := by
    change bottomLike (Common.observeTy 0 A) = true at good
    rwa [Common.observeTy,preserves] at good
  have proj := ((Common.common_inter_is_meet A (Common.arrow A i B o) (cell A B i o)).mp
    (Common.subtype_refl _)).1
  exact upper_not_bottom B i o (Common.subtype_trans whole (Common.subtype_trans proj ((bottom_test A).mpr root)))

def restrict (menu : List Ty) : Ty :=
  match menu with
  | [] => .top
  | A::tail => if rootBottom A then restrict tail else .inter A (restrict tail)

theorem restrict_nonbottom (menu : List Ty) : rootBottom (restrict menu) = false := by
  induction menu with
  | nil => rfl
  | cons A tail ih =>
    cases h : rootBottom A <;> simp [restrict,h,rootBottom,ih]

theorem restrict_hits (menu : List Ty) (A : Ty) (m : A ∈ menu) :
    rootBottom A = true ∨ Subtype (restrict menu) A := by
  induction menu generalizing A with
  | nil => cases m
  | cons b tail ih =>
    cases h : rootBottom b with
    | true =>
      rcases List.mem_cons.mp m with rfl | mem
      · exact Or.inl h
      · simpa [restrict,h] using ih A mem
    | false =>
      have le := (Common.common_inter_is_meet b (restrict tail) (.inter b (restrict tail))).mp (Common.subtype_refl _)
      rcases List.mem_cons.mp m with rfl | mem
      · exact Or.inr (by simpa [restrict,h] using le.1)
      · rcases ih A mem with gone | kept
        · exact Or.inl gone
        · exact Or.inr (by simpa [restrict,h] using Common.subtype_trans le.2 kept)

theorem finite_failure (menu : List Ty) (B : Ty) (i o : Row) :
    ∃ Q : Ty, (∀ A ∈ menu, Subtype (cell A B i o) Q) ∧ ¬ Subtype (upper B i o) Q := by
  let Q := Common.arrow (restrict menu) i B o
  refine ⟨Q,?_,?_⟩
  · intro A hit
    have parts := (Common.common_inter_is_meet A (Common.arrow A i B o) (cell A B i o)).mp (Common.subtype_refl _)
    rcases restrict_hits menu A hit with gone | insured
    · exact Common.subtype_trans parts.1
        (Common.subtype_trans ((bottom_test A).mpr gone) (CommonEffectTypeNormalisation.bottom_subtype _))
    · exact Common.subtype_trans parts.2
        ((Common.common_arrow_iff A (restrict menu) B B i i o o).mpr
          ⟨insured,Common.rowLe_refl _,Common.subtype_refl _,Common.rowLe_refl _⟩)
  · intro h
    have bad := (Common.common_arrow_iff .bottom (restrict menu) B B i i o o).mp h
    have root := (bottom_test _).mp bad.1
    rw [restrict_nonbottom] at root
    contradiction

end Yulang.I143.C687.MixedFamilyLimits
