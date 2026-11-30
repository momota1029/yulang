import Yulang.GeneralDeclarativeI65I74G21VisibleRigidClash544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal Value evaluate)
open CommonNominalConstraints (ArgumentTerm)

def writtenVisibleArgumentKind544 : ArgumentTerm Nat → Bool
  | .value _ => true
  | .row _ => false

theorem evaluating_visible_arguments_preserves_written_kind_and_arity544
    (args : List (ArgumentTerm Nat)) (m : AuthoredAssignment541) :
    (args.map (evaluate m)).map Sum.isLeft = args.map writtenVisibleArgumentKind544 := by
  induction args with
  | nil => rfl
  | cons a rest ih => cases a <;> simp [evaluate,writtenVisibleArgumentKind544,ih]

def hasOriginalVisibleHeaderConflict544 (a b : AuthoredNominal) : Bool :=
  decide (a.place = b.place ∧ (a.tag ≠ b.tag ∨ a.name ≠ b.name ∨
    a.arguments.map writtenVisibleArgumentKind544 ≠ b.arguments.map writtenVisibleArgumentKind544))

theorem a_visible_header_or_kind_conflict_excludes_original_agreement544
    {a b : AuthoredNominal} (h : hasOriginalVisibleHeaderConflict544 a b = true) (m : AuthoredAssignment541) :
    ¬ (a.place = b.place → authoredCanonicalValue540 m a = authoredCanonicalValue540 m b) := by
  have flags := of_decide_eq_true h
  intro agrees
  have eq := agrees flags.1
  have tags := congrArg Value.tag eq
  have names := congrArg Value.name eq
  have args := congrArg (List.map Sum.isLeft ∘ Value.arguments) eq
  change (a.arguments.map (evaluate m)).map Sum.isLeft = (b.arguments.map (evaluate m)).map Sum.isLeft at args
  rw [evaluating_visible_arguments_preserves_written_kind_and_arity544,
    evaluating_visible_arguments_preserves_written_kind_and_arity544] at args
  exact flags.2.elim (fun bad => bad tags) (fun x => x.elim (fun bad => bad names) (fun bad => bad args))

def scanOriginalVisibleHeaderConflicts544 (s : State) : Bool :=
  s.current.visible.any (fun a => s.current.visible.any (hasOriginalVisibleHeaderConflict544 a))

theorem scanning_an_actual_same_place_visible_header_conflict_proves_no_original_fit544
    {s : State} (conflict : scanOriginalVisibleHeaderConflicts544 s = true) : ¬ ∃ m, Fits s m := by
  obtain ⟨a,ha,rest⟩ := List.any_eq_true.mp conflict
  obtain ⟨b,hb,bad⟩ := List.any_eq_true.mp rest
  rintro ⟨m,fit⟩
  exact a_visible_header_or_kind_conflict_excludes_original_agreement544 bad m.assignment
    (an_actual_view_table_enforces_same_place_pair_agreement540 m.assignment _ m.authoredValues fit.1.2 a ha b hb)

inductive MixedVisiblePreflight544 where
  | outsideCompiler
  | incompatibleWrittenViews
  | inconsistentRigidValue
  | requiresSeed (data : MixedVisibleFrameData544)

/-- A pending row program is not a fitting model. This preflight does not
decide ordinary value satisfiability or change a production diagnostic. -/
def preflightMixedVisible544 (s : State) : MixedVisiblePreflight544 :=
  if scanOriginalVisibleHeaderConflicts544 s then .incompatibleWrittenViews
  else
    match compileMixedVisibleUnionFrame544 s with
    | none => .outsideCompiler
    | some data =>
      if data.2.2.any hasRigidVisibleValueClash544 then .inconsistentRigidValue
      else .requiresSeed data

theorem visible_preflight_only_reports_inconsistency_when_the_original_fit_is_impossible544
    {s : State} (bad : preflightMixedVisible544 s = .incompatibleWrittenViews ∨
      preflightMixedVisible544 s = .inconsistentRigidValue) : ¬ ∃ m, Fits s m := by
  unfold preflightMixedVisible544 at bad
  by_cases header : scanOriginalVisibleHeaderConflicts544 s = true
  · exact scanning_an_actual_same_place_visible_header_conflict_proves_no_original_fit544 header
  · simp only [ite_eq_right header] at bad
    cases comp : compileMixedVisibleUnionFrame544 s with
    | none => simp [comp] at bad
    | some data =>
      by_cases clash : data.2.2.any hasRigidVisibleValueClash544 = true
      · exact retained_rigid_visible_clash_proves_there_is_no_original_fitting_model544 comp clash
      · simp [comp,clash] at bad

theorem a_pending_visible_preflight_returns_the_exact_compilation_not_a_fitting_claim544
    {s : State} {data : MixedVisibleFrameData544}
    (pending : preflightMixedVisible544 s = .requiresSeed data) :
    compileMixedVisibleUnionFrame544 s = some data := by
  unfold preflightMixedVisible544 at pending
  by_cases header : scanOriginalVisibleHeaderConflicts544 s = true
  · simp [header] at pending
  · simp only [ite_eq_right header] at pending
    cases comp : compileMixedVisibleUnionFrame544 s with
    | none => simp [comp] at pending
    | some d =>
      by_cases clash : d.2.2.any hasRigidVisibleValueClash544 = true
      · simp [comp,clash] at pending
      · simpa [comp,clash] using pending

end Yulang.G21OriginalKind535
