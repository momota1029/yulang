import Yulang.I143CombinedResume679

/-! The two diagonal extremes do not generalize to arbitrarily alternating
arrow constructors. The following bounded finite probe witnesses failure,
rather than treating unsupported syntax as inherently untypable. -/
namespace Yulang.I143.C679.NestedArrowBoundary
open Common (Ty Subtype arrow)
open CommonFinite (ProbeAt ProbeStep MaskedProbeStep)
open CommonEffectUniversalArms (union_le_iff)

def edge (a b : Ty) : Ty := arrow a Common.rowEmpty b Common.rowEmpty
def inside (a : Ty) : Ty := edge a a
def varying (a : Ty) : Ty := edge (inside a) a
def outer (a : Ty) : Ty := edge (varying a) (.base .unit)
def boolTy : Ty := .base .bool

private def env (t : CommonFinite.Ty Common.Row) : CommonFinite.Environment Common.Row :=
  ⟨fun _ => t,fun _ => []⟩

private theorem no_lower_envelope :
    ¬ Subtype (.inter (varying .top) (varying .bottom)) (varying boolTy) := by
  intro bound
  let e := env (Common.observeTy 1 (inside boolTy))
  have pick := (CommonFinite.producerLe_iff_probe _ _).mp (bound 2) 2 e (.arrowArgument 0)
  have yes : ProbeAt Common.rowLe 2 e (Common.observeTy 2 (varying boolTy)) (.arrowArgument 0) := by
    change ∀ next obs, ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside boolTy)) obs →
      ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside boolTy)) obs
    exact fun _ _ h => h
  have bad := pick yes
  change (∀ next obs, ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside .top)) obs →
      ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside boolTy)) obs) ∨
    (∀ next obs, ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside .bottom)) obs →
      ProbeAt Common.rowLe 1 next (Common.observeTy 1 (inside boolTy)) obs) at bad
  cases bad with
  | inl follows =>
    let e' := env .top
    have here : ProbeAt Common.rowLe 1 e' (Common.observeTy 1 (inside .top)) (.arrowArgument 0) := by
      change ∀ next obs, ProbeAt Common.rowLe 0 next .top obs → ProbeAt Common.rowLe 0 next .top obs
      exact fun _ _ h => h
    have no := follows e' (.arrowArgument 0) here
    have pick := no (env .top) (.base .bool)
    simp [e',env,boolTy,CommonSyntax.Layer.evalAt,
      CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep] at pick
  | inr follows =>
    have here : ProbeAt Common.rowLe 1 (env .top) (Common.observeTy 1 (inside .bottom))
        (.arrowResult (.base .int)) := by
      simp [inside,edge,Common.arrow,Common.observeTy,CommonSyntax.Layer.evalAt,
        CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep]
    have no := follows (env .top) (.arrowResult (.base .int)) here
    simp [inside,edge,boolTy,Common.arrow,Common.observeTy,CommonSyntax.Layer.evalAt,
      CommonSyntax.observe,CommonSyntax.graph,ProbeAt,ProbeStep,MaskedProbeStep] at no

def upper : Ty := .union (outer .top) (outer .bottom)

/-- Testing only all-top and all-bottom is not complete after a further
negative nesting. The middle boolean assignment supplies a new required
argument observation. -/
theorem deeper_two_tests_fail :
    Subtype (outer .top) upper ∧ Subtype (outer .bottom) upper ∧
      ¬ (∀ a, Subtype (outer a) upper) := by
  have inj := (union_le_iff (outer .top) (outer .bottom) upper).mp (Common.subtype_refl _)
  refine ⟨inj.1,inj.2,?_⟩
  intro all
  have grouped := CommonCanonicalShapes.arrow_union_group (varying .top) (varying .bottom)
    (.base .unit) (.base .unit) Common.rowEmpty Common.rowEmpty
  have bad := Common.subtype_trans (all boolTy) grouped.1
  exact no_lower_envelope ((Common.common_arrow_iff _ _ _ _ _ _ _ _).mp bad).1

end Yulang.I143.C679.NestedArrowBoundary

#print axioms Yulang.I143.C679.NestedArrowBoundary.deeper_two_tests_fail
