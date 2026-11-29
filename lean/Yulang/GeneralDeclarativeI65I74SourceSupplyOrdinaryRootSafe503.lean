import Yulang.GeneralDeclarativeI65I74SourceSupplyModelTagBridge503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture variables)
open GeneralDeclarativeHead320 (Models environment)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalCenteredHeadMatExpressions (Expr translate value)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_trans)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeNormalized320 (center_sound)
open GeneralDictionaryInspectionHeads215 (tagged_equivalent)
open CommonNominalFullCarrier (Equivalent)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (exactExpressionHead496 exact_expression_head_is_semantically_tagged496)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open RetainedFull445 (FullProblem)
open G06Scope498

private theorem raw_trace_empty_value503
    {s : GeneralDeclarativeHead320.State} {src dst : Expr} {path : List OriginProbeStep502}
    (m : Assignment) (fit : Models s m) (h : OriginProbe502 s.equations src path dst) :
    path = [] → Equivalent (value (environment m) .actual src) (value (environment m) .actual dst) := by
  induction h with
  | here => exact fun _ => eqv_refl _
  | chase row _ step => exact fun empty => eqv_trans (fit.2 _ row) (step empty)
  | field | variant | primitive | nominal => intro impossible; cases impossible

theorem a_zero_action_physical_probe_preserves_ordinary_assignment_in_each_old_fit503
    {p : FullProblem} {site result : Nat}
    (trace : OriginProbe502 p.old.state.core.current.ordinary.equations
      (.variable site) [] (.variable result)) (m : I72.Model) (fit : Fits p.old.state m) :
    Equivalent (m.assignment site).1 (m.assignment result).1 :=
  raw_trace_empty_value503 m.assignment fit.1.1 trace rfl

private theorem heads_at_index503 {α β : Type} {rel : α → β → Prop}
    {xs : List α} {ys : List β} (both : All₂ rel xs ys) (i : Nat) {x : α} {y : β}
    (lx : xs[i]? = some x) (ly : ys[i]? = some y) : rel x y := by
  induction both generalizing i with
  | nil => simp at lx
  | cons first rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at lx ly
      cases lx; cases ly
      exact first
    | succ i => exact ih i lx ly

/-- A checkable shape restriction for one narrow repair route. The genuine
written pattern is not an application, and no structural action is used
between the original ordinary center and the nominated site. Raw variable
rows locate it; the positive terminal equation still has to be backed. -/
structure OrdinaryRootSite503 (p : FullProblem) (key : G06ConflictKey498)
    (d : Declaration) : Prop where
  index : ∃ (pattern : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pattern ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    (∀ name args, normalize pattern ≠ .app name args) ∧
    translate (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) pattern = some code ∧
    exactExpressionHead496 code = some key.expected ∧
    OriginProbe502 p.old.state.core.current.ordinary.equations
      (.variable arg.center) [] (.variable key.originalSite)

theorem nonapplication_root_reads_supply_the_missing_ordinary_bridge503
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (root : OrdinaryRootSite503 p key d) :
    ExpectedHeadAtOrdinarySite503 (p := p) key d := by
  intro m fit capture all
  obtain ⟨pattern,arg,code,pAt,aAt,original,notApp,hCode,hTyped,trace⟩ := root.index
  have selected := heads_at_index503 all key.headArgument aAt pAt
  cases selected with
  | declared view _ => exact False.elim (notApp _ _ view.syntaxHead)
  | ordinary proof =>
    obtain ⟨_,other,compiled,center⟩ := proof
    obtain rfl := Option.some.inj (compiled.symm.trans hCode)
    have valueAt := center_sound center m.assignment fit.1.1
    have site := a_zero_action_physical_probe_preserves_ordinary_assignment_in_each_old_fit503 trace m fit
    have carry := eqv_trans ⟨site.2,site.1⟩ valueAt
    exact tagged_equivalent carry (exact_expression_head_is_semantically_tagged496 hTyped _ _)

theorem an_independent_backed_root_clash_with_nonapplication_shape_rejects_in_all_old_fits503
    {p : FullProblem} {s : SourceLedger502 p} {key : G06ConflictKey498}
    (rigid : KnownClash502 s key)
    (root : ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryRootSite503 p key d) :
    ∀ d, OriginalRosterCell485 p key.index (key.ordinal,d) →
      ∀ (m : I72.Model), Fits p.old.state m → ∀ capture,
      ¬ All₂ (DeepHead p.old.state.core capture) p.old.root.demand.arguments d.head := by
  obtain ⟨other,atOther,source⟩ := root
  intro d atD m fit capture
  have stable := Option.some.inj (((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atOther).symm.trans
    ((roster_cell_reads_exactly_its_two_original_slots485 ..).mpr atD))
  have equal : other = d := congrArg Prod.snd stable
  subst d
  exact a_same_site_expected_head_bridge_is_sufficient_for_the_original_old_fit_obligation503 rigid
    (nonapplication_root_reads_supply_the_missing_ordinary_bridge503 source) m fit capture

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
