import Yulang.GeneralDeclarativeI65I74CheckedModeWindowAbsence504
import Yulang.GeneralDeclarativeI65I74CheckedZeroActionOrigin504
import Yulang.GeneralDeclarativeI65I74SourceSupplyOrdinaryRootSafe503

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralDeclarativeI65 (DeepHead ModeWindow)
open GeneralDeclarations (Declaration)
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_trans)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeNormalized320 (center_sound)
open GeneralDictionaryInspectionHeads215 (tagged_equivalent)
open CommonRoleOutermostResolver (All₂)
open OpenTail414 (exactExpressionHead496 exact_expression_head_is_semantically_tagged496)
open CandidateTape485 (OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485 rosterCell485)
open RetainedFull445 (FullProblem)
open G06Scope498

/-- The original argument and head are fixed by their actual source indices.
The zero-action path can chase only original variable rows. Lack of a native
window is independent of receipt decoding, model choice and dispatch. -/
def OrdinaryRootNoWindow504 (p : FullProblem) (key : G06ConflictKey498)
    (d : Declaration) : Prop :=
  let cur := p.old.state.core.current
  ∃ (pat : Pattern) (arg : Capture) (code : Expr),
    d.head[key.headArgument]? = some pat ∧
    p.old.root.demand.arguments[key.headArgument]? = some arg ∧
    captureKey498 arg = key.originalArgument ∧
    ¬ Nonempty (ModeWindow p.old.state.core arg pat) ∧
    translate (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) pat = some code ∧
    exactExpressionHead496 code = some key.expected ∧
    OriginProbe502 cur.ordinary.equations (.variable arg.center) [] (.variable key.originalSite)

def readOrdinaryRoot504 (p : FullProblem) (key : G06ConflictKey498) : Option (Pattern × Capture × Expr) := do
  let (ord,d) ← rosterCell485 p key.index
  if ord ≠ key.ordinal then none else do
    let pat ← d.head[key.headArgument]?
    let arg ← p.old.root.demand.arguments[key.headArgument]?
    if captureKey498 arg ≠ key.originalArgument then none else do
      let cur := p.old.state.core.current
      let code ← translate (authoredRegistry cur).constructors
        (interpretation cur.environment.source.snapshot) pat
      pure (pat,arg,code)

def checkOrdinaryRootNoWindow504 (p : FullProblem) (key : G06ConflictKey498) : Bool :=
  match readOrdinaryRoot504 p key with
  | none => false
  | some (pat,arg,code) =>
    (!anyAuthorisedNativeWindow504 p.old.state.core arg pat) &&
    (decide (exactExpressionHead496 code = some key.expected) &&
      checkZeroActionOrigin504 p.old.state.core.current.ordinary.equations arg.center key.originalSite)

theorem exact_root_locator504 (p : FullProblem) (key : G06ConflictKey498)
    (pat : Pattern) (arg : Capture) (code : Expr) :
    readOrdinaryRoot504 p key = some (pat,arg,code) ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧
      d.head[key.headArgument]? = some pat ∧
      p.old.root.demand.arguments[key.headArgument]? = some arg ∧
      captureKey498 arg = key.originalArgument ∧
      translate (authoredRegistry p.old.state.core.current).constructors
        (interpretation p.old.state.core.current.environment.source.snapshot) pat = some code := by
  constructor
  · intro ran
    simp only [readOrdinaryRoot504,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨⟨ord,d⟩,roster,ran⟩ := ran
    by_cases hOrd : ord = key.ordinal
    · subst ord
      simp only [ne_eq,not_true_eq_false,ite_false,Option.bind_eq_some_iff] at ran
      obtain ⟨pat',head,arg',atArg,rem⟩ := ran
      by_cases address : captureKey498 arg' = key.originalArgument
      · simp only [address,not_true_eq_false,ite_false,Option.bind_eq_some_iff] at rem
        obtain ⟨c,translated,equal⟩ := rem
        change some (pat',arg',c) = some (pat,arg,code) at equal
        rcases Prod.mk.inj (Option.some.inj equal) with ⟨rfl,eq⟩
        rcases Prod.mk.inj eq with ⟨rfl,rfl⟩
        exact ⟨d,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster,
          head,atArg,address,translated⟩
      · simp [address] at rem
    · simp [hOrd] at ran
  · rintro ⟨d,roster,hPat,hArg,address,translation⟩
    have cell := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster
    simp [readOrdinaryRoot504,cell,hPat,hArg,address,translation,bind]

theorem executable_ordinary_root_guard_is_exact504 (p : FullProblem) (key : G06ConflictKey498) :
    checkOrdinaryRootNoWindow504 p key = true ↔
    ∃ d, OriginalRosterCell485 p key.index (key.ordinal,d) ∧ OrdinaryRootNoWindow504 p key d := by
  constructor
  · intro yes
    cases read : readOrdinaryRoot504 p key with
    | none => simp [checkOrdinaryRootNoWindow504,read] at yes
    | some data =>
      obtain ⟨pat,arg,code⟩ := data
      obtain ⟨d,roster,hPat,hArg,address,translation⟩ := (exact_root_locator504 ..).mp read
      simp only [checkOrdinaryRootNoWindow504,read,Bool.and_eq_true,Bool.not_eq_true',
        decide_eq_true_eq] at yes
      exact ⟨d,roster,pat,arg,code,hPat,hArg,address,
        (false_native_window_search_excludes_exactly_the_original_window504 ..).mp yes.1,translation,
        yes.2.1,(exact_directed_zero_action_origin504 ..).mp yes.2.2⟩
  · rintro ⟨d,roster,pat,arg,code,hPat,hArg,address,noNative,translation,typed,trace⟩
    have read := (exact_root_locator504 p key pat arg code).mpr ⟨d,roster,hPat,hArg,address,translation⟩
    have hNative := (false_native_window_search_excludes_exactly_the_original_window504 ..).mpr noNative
    have hTrace := (exact_directed_zero_action_origin504 ..).mpr trace
    simp [checkOrdinaryRootNoWindow504,read,hNative,hTrace,typed]

theorem heads_at_index504 {α β : Type} {rel : α → β → Prop}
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

theorem checked_no_window_root_has_the_missing_ordinary_tag_in_every_old_fit504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (root : OrdinaryRootNoWindow504 p key d) :
    ExpectedHeadAtOrdinarySite503 (p := p) key d := by
  intro m fit capture all
  obtain ⟨pattern,arg,code,pAt,aAt,_,excluded,hCode,hTyped,trace⟩ := root
  have selected := heads_at_index504 all key.headArgument aAt pAt
  cases selected with
  | declared view _ => exact False.elim (excluded ⟨view⟩)
  | ordinary proof =>
    obtain ⟨_,other,compiled,center⟩ := proof
    obtain rfl := Option.some.inj (compiled.symm.trans hCode)
    have valueAt := center_sound center m.assignment fit.1.1
    have site := a_zero_action_physical_probe_preserves_ordinary_assignment_in_each_old_fit503 trace m fit
    have carry := eqv_trans ⟨site.2,site.1⟩ valueAt
    exact tagged_equivalent carry (exact_expression_head_is_semantically_tagged496 hTyped _ _)

theorem nonapplication_root_gate_is_a_special_case504
    {p : FullProblem} {key : G06ConflictKey498} {d : Declaration}
    (given : OrdinaryRootSite503 p key d) : OrdinaryRootNoWindow504 p key d := by
  obtain ⟨pattern,arg,code,pAt,aAt,address,notApp,hCode,hTyped,trace⟩ := given.index
  exact ⟨pattern,arg,code,pAt,aAt,address,fun ⟨view⟩ => notApp _ _ view.syntaxHead,hCode,hTyped,trace⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
