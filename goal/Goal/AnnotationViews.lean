import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AnnotationViews

abbrev Fits := {p : Polarity} → MonoTy → Ty Empty p → Prop

mutual
  theorem step_eq (casts : CastTable) (arg : Fits)
      (inputs : ∀ (sent : MonoTy) (spec : AnnotationTy Empty),
        arg sent (spec.toTy .demand) ↔ arg sent (spec.toTy .producer))
      (a : AnnotationTy Empty) (q : Probe) :
      Probe.step casts arg (a.toTy .demand) q ↔ Probe.step casts arg (a.toTy .producer) q := by
    cases a with
    | param i => exact nomatch i
    | arrow d r =>
      cases q <;> try rfl
      case call actual response =>
        exact and_congr (inputs actual d).symm (step_eq casts arg inputs r response)
    | record rows =>
      cases q <;> try rfl
      case field label obs => exact step_fields_eq casts arg inputs rows label obs
    | _ => cases q <;> rfl

  theorem step_fields_eq (casts : CastTable) (arg : Fits)
      (inputs : ∀ (sent : MonoTy) (spec : AnnotationTy Empty),
        arg sent (spec.toTy .demand) ↔ arg sent (spec.toTy .producer))
      (rows : List (Nat × AnnotationTy Empty)) (label : Nat) (q : Probe) :
      Probe.step casts arg ((AnnotationTy.record rows).toTy .demand) (.field label q) ↔
        Probe.step casts arg ((AnnotationTy.record rows).toTy .producer) (.field label q) := by
    cases rows with
    | nil => rfl
    | cons head rest =>
      rcases head with ⟨name,field⟩
      change (if name=label then Probe.step casts arg (field.toTy .demand) q
        else Probe.step casts arg ((AnnotationTy.record rest).toTy .demand) (.field label q)) ↔
        (if name=label then Probe.step casts arg (field.toTy .producer) q
        else Probe.step casts arg ((AnnotationTy.record rest).toTy .producer) (.field label q))
      by_cases same : name=label
      · simpa [same] using step_eq casts arg inputs field q
      · simpa [same] using step_fields_eq casts arg inputs rest label q
end

/-- Annotations without producer unions or demand intersections have the
same finite-depth observations in both views, in every cast table. -/
theorem holds_eq (casts : CastTable) (depth : Nat) (a : AnnotationTy Empty) (q : Probe) :
    q.holdsAt casts depth (a.toTy .demand) ↔ q.holdsAt casts depth (a.toTy .producer) := by
  induction depth generalizing casts a q with
  | zero => exact step_eq casts (fun _ _ => True) (fun _ _ => Iff.rfl) a q
  | succ depth ih =>
    apply step_eq casts (fun argument domain =>
      ∀ (probe : Probe), probe.holdsAt CastTable.empty depth domain → probe.holdsAt casts depth argument)
    intro want domain
    constructor
    · intro f obs h
      exact f obs ((ih CastTable.empty domain obs).mpr h)
    · intro f obs h
      exact f obs ((ih CastTable.empty domain obs).mp h)

end Yulang.Goal.AnnotationViews

