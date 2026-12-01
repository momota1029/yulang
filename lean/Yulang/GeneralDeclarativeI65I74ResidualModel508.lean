import Yulang.GeneralDeclarativeI65I74ResidualGoal508
import Yulang.GeneralDeclarativeExactDeleteAuth337

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open GeneralDeclarativeWhere319 (InInterval)
open GeneralNominalMaterialization (Mode)
open GeneralDeclarativeHead320 (Models byMode)
open GeneralDeclarativeRecordSpine330 (Terminal was_named tail_append)
open GeneralDeclarativeEqualities322 (semantic)
open GeneralDeclarativeEndpointRecord336 (interp)
open GeneralDeclarativeRecordResidual323 (withTail prefix_congr)
open GeneralDeclarativeExactDelete337 (subtract congruent monotone)
open GeneralDeclarativeExactDeleteAuth337 (canonical)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans eqv_symm)
open CommonNominalFullCarrier (Equivalent subtype_trans)
open GeneralNominalCommonBridge (Assignment)
open CommonRoleCanonicalRows (capture)
open GeneralDeclarativeDemand320 (bounds_sound WhereMeaning where_args)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open CommonRoleOutermostResolver (All₂)

theorem actual_terminal_is_never_tagged_as_opaque508 {ending : Expr} (h : Terminal ending) :
    authoredEnd508 ending ≠ .opaque ending := by
  cases h <;> simp [authoredEnd508]

theorem any_nontagged_opaque_terminal_is_really_closed508 (ending : Expr)
    (nonopaque : authoredEnd508 ending ≠ .opaque ending) : Terminal ending := by
  cases ending with
  | primitive kind args =>
    cases args with
    | cons x xs => exact False.elim (nonopaque (by cases kind <;> rfl))
    | nil =>
      cases kind with
      | emptyRecord => exact .width
      | exactEmpty => exact .exactEnd
      | scalar b => exact False.elim (nonopaque rfl)
      | pair => exact False.elim (nonopaque rfl)
  | «variable» | nominal | record | variant | join =>
    exact False.elim (nonopaque rfl)

theorem printed_remainder_keeps_exact_authored_terminal_and_survivors508
    (shape : EndpointShape508) (ks : List Nat) (fs : CommonRoleCanonicalRows.Row Expr) (tag : EndView508)
    (h : shape.remainder ks = some (fs,tag)) :
    Terminal shape.ending ∧ fs = capture ks shape.rows ∧ tag = authoredEnd508 shape.ending := by
  have closed : Terminal shape.ending := by
    apply any_nontagged_opaque_terminal_is_really_closed508
    intro eq
    simp [EndpointShape508.remainder,eq] at h
  cases hEnd : authoredEnd508 shape.ending with
  | «opaque» _ => simp [EndpointShape508.remainder,hEnd] at h
  | width =>
    have actual := Option.some.inj (by simpa only [EndpointShape508.remainder,hEnd] using h)
    exact ⟨closed,congrArg Prod.fst actual.symm,congrArg Prod.snd actual.symm⟩
  | exact =>
    have actual := Option.some.inj (by simpa only [EndpointShape508.remainder,hEnd] using h)
    exact ⟨closed,congrArg Prod.fst actual.symm,congrArg Prod.snd actual.symm⟩

theorem actual_open_rhs_has_no_fabricated_printed_remainder508
    (shape : EndpointShape508) (ks : List Nat) (h : ¬ Terminal shape.ending) :
    shape.remainder ks = none := by
  cases found : shape.remainder ks with
  | none => rfl
  | some x =>
    obtain ⟨fs,tag⟩ := x
    exact False.elim (h (printed_remainder_keeps_exact_authored_terminal_and_survivors508 shape ks fs tag found).1)

theorem original_endpoint_read_compares_the_same_source_value_in_every_model508
    {p : FullProblem} {s : SourceLedger502 p} {name rows ending}
    (read : AuthoredEndpoint508 s name rows ending) (m : Assignment)
    (fit : Models p.old.state.core.current.ordinary m) :
    Equivalent (m name).1 (interp m (withTail rows ending)) := by
  induction read with
  | known src => exact semantic (was_named src) m fit
  | front row _ => exact GeneralDeclarativeCompoundOpenPrefix338.authorized row m fit
  | @through root frontRows rest ending next edge _tail rec =>
    rw [← tail_append]
    exact eqv_trans (GeneralDeclarativeCompoundOpenPrefix338.authorized edge m fit) (prefix_congr m frontRows rec)

theorem exact_residual_value_and_interval_do_not_invent_a_center_row508
    {p : FullProblem} {s : SourceLedger502 p} {a : OriginalResidualSite508 p} {lo hi : EndpointShape508}
    (r : ResidualInputs508 s a lo hi) (m : I72.Model) (fit : Fits p.old.state m) :
    OriginalValuesMeaning508 m a lo hi := by
  let ks := a.labels
  let assn := m.assignment
  have low := congruent ks (original_endpoint_read_compares_the_same_source_value_in_every_model508 r.lower assn fit.1.1)
  have high := congruent ks (original_endpoint_read_compares_the_same_source_value_in_every_model508 r.upper assn fit.1.1)
  have h := bounds_sound r.bounds assn fit.1.1
  refine ⟨⟨monotone ks h.1,monotone ks h.2⟩,low,high,?_,?_⟩
  · intro fs tag printed
    obtain ⟨terminal,rfl,_⟩ := printed_remainder_keeps_exact_authored_terminal_and_survivors508 lo ks fs tag printed
    exact eqv_trans low (canonical ks assn lo.rows terminal)
  · intro fs tag printed
    obtain ⟨terminal,rfl,_⟩ := printed_remainder_keeps_exact_authored_terminal_and_survivors508 hi ks fs tag printed
    exact eqv_trans high (canonical ks assn hi.rows terminal)

theorem original_named_split_preserves_each_old_actual_capture_in_all_models508
    {p : FullProblem} {s : SourceLedger502 p} {a : OriginalResidualSite508 p} {lo hi : EndpointShape508}
    (named : OriginalNamedSubtraction508 s a lo hi) (m : I72.Model) (fit : Fits p.old.state m)
    (mode : Mode) :
    Equivalent (m.assignment (byMode (a.frame.names.input a.binder) mode)).1
      (subtract a.labels (m.assignment (byMode a.input mode)).1) := by
  obtain ⟨rows,ending,_,_,src,_,_,dst⟩ := named mode
  let assn := m.assignment
  have read := semantic (was_named src) assn fit.1.1
  have actual := GeneralDeclarativeCompoundOpenPrefix338.authorized dst assn fit.1.1
  exact eqv_trans actual (eqv_symm (eqv_trans (congruent a.labels read)
    (canonical a.labels assn rows (GeneralDeclarativeRecordSpine330.ends src))))

theorem actual_where_child_keeps_its_ordinal_and_its_same_model_meaning508
    {p : FullProblem} {a : OriginalResidualSite508 p} (u : OriginalResidualUse508 a)
    (given : G07WhereInputs508 u) (m : I72.Model) (fit : Fits p.old.state m) :
    u.child.occurrence = p.old.root.occurrence ++ [u.clauseIndex] ∧
    let c := p.old.state.core.current
    All₂ (WhereMeaning (authoredRegistry c).constructors
      (interpretation c.environment.source.snapshot) a.frame.names.input m.assignment)
      u.child.demand.arguments u.clause.arguments := by
  have h := ResidualScope508.OriginalResidualUse508.childAt u
  have eq := G06Scope498.exact_frame_child_at_every_original_clause507 a.frame u.clauseIndex u.clauseAt
  have same := Option.some.inj (h.symm.trans eq)
  exact ⟨congrArg GeneralDeclarativeI65.Request.occurrence same,where_args given m.assignment fit.1.1⟩

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
