import Yulang.GeneralDeclarativeI65I74G06RecursiveReadExact499

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralNominalExpressionIntervals237 (reads)
open GeneralDeclarativeBounds319 (Tracks)
open GeneralDeclarativeDemand320 (WhereArg WhereMeaning)
open GeneralDeclarativeHead320 (Models)
open GeneralDeclarativeSourceEmission322 (Names inputs useArg)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessBound349 (Range fits)
open GeneralDeclarativeWitnessReceipt349 (checks)
open CommonRoleOutermostResolver (All₂)

structure G06WhereWire499 where
  track : List Range
  lower : G06ReadWire499
  center : G06ReadWire499
  upper : G06ReadWire499

def checkG06Tracks499 (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (code : Expr) (paths : List Range) : Bool :=
  checks (fun n => fits s (capture n)) (reads code) paths

private theorem tracksSound {s : GeneralDeclarativeHead320.State} {capture code paths}
    (h : checkG06Tracks499 s capture code paths = true) : Tracks s.normal capture code := by
  intro n atBinder
  obtain ⟨_,_,ok⟩ := GeneralDeclarativeWitnessReceipt349.each h n atBinder
  exact GeneralDeclarativeWitnessBound349.bounds_sound ok

private theorem tracksExistence (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture)
    (ns : List Nat) (h : ∀ n ∈ ns, GeneralDeclarativeDemand320.Bounds s (capture n)) :
    ∃ paths, checks (fun n => fits s (capture n)) ns paths = true := by
  induction ns with
  | nil => exact ⟨[],rfl⟩
  | cons n ns ih =>
    obtain ⟨lo,hi⟩ := h n List.mem_cons_self
    obtain ⟨pl,l⟩ := ordinary_bound_has_finite_check499 s lo
    obtain ⟨ph,r⟩ := ordinary_bound_has_finite_check499 s hi
    obtain ⟨tail,t⟩ := ih (fun k atRest => h k (List.mem_cons_of_mem _ atRest))
    exact ⟨⟨pl,ph⟩ :: tail, Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨l,r⟩,t⟩⟩

theorem g06_lexical_tracks_exactly_ordered_bound_paths499
    (s : GeneralDeclarativeHead320.State) (capture : Nat → Capture) (code : Expr) :
    (∃ paths, checkG06Tracks499 s capture code paths = true) ↔ Tracks s.normal capture code :=
  ⟨fun ⟨_,ok⟩ => tracksSound ok,tracksExistence s capture (reads code)⟩

/-- For every pattern, the verifier compiles its genuine code once and checks
the same code and lexical mapping at all three actual source coordinates. -/
def checkG06RecursiveWhereArg499 (s : GeneralDeclarativeHead320.State)
    (cat : Constructors) (interp : Interpretation) (capture : Nat → Capture)
    (arg : Capture) (pat : Pattern) (w : G06WhereWire499) : Bool :=
  match translate cat interp pat with
  | none => false
  | some code =>
      checkG06Tracks499 s capture code w.track &&
      (checkG06Read499 s capture .lower arg.lower code w.lower &&
       (checkG06Read499 s capture .actual arg.center code w.center &&
        checkG06Read499 s capture .upper arg.upper code w.upper))

theorem checked_g06_recursive_where_arg_is_ordinary499
    {s : GeneralDeclarativeHead320.State} {cat : Constructors} {interp : Interpretation}
    {capture : Nat → Capture} {arg : Capture} {pat : Pattern} {w : G06WhereWire499}
    (h : checkG06RecursiveWhereArg499 s cat interp capture arg pat w = true) :
    WhereArg s cat interp capture arg pat := by
  unfold checkG06RecursiveWhereArg499 at h
  cases hCode : translate cat interp pat with
  | none => simp [hCode] at h
  | some code =>
    simp only [hCode, Bool.and_eq_true] at h
    obtain ⟨tracks,lo,ce,hi⟩ := h
    exact ⟨code,hCode,tracksSound tracks,
      checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ _ lo,
      checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ _ ce,
      checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _ _ hi⟩

theorem ordinary_where_arg_has_g06_recursive_wire499
    {s : GeneralDeclarativeHead320.State} {cat : Constructors} {interp : Interpretation}
    {capture : Nat → Capture} {arg : Capture} {pat : Pattern}
    (h : WhereArg s cat interp capture arg pat) :
    ∃ w, checkG06RecursiveWhereArg499 s cat interp capture arg pat w = true := by
  obtain ⟨code,translated,tracked,lo,ce,hi⟩ := h
  obtain ⟨track,tracks⟩ := (g06_lexical_tracks_exactly_ordered_bound_paths499 s capture code).mpr tracked
  obtain ⟨lower,hl⟩ := existing_read_has_finite_g06_wire499 lo
  obtain ⟨center,hc⟩ := existing_read_has_finite_g06_wire499 ce
  obtain ⟨upper,hu⟩ := existing_read_has_finite_g06_wire499 hi
  exact ⟨⟨track,lower,center,upper⟩, by simp [checkG06RecursiveWhereArg499,translated,tracks,hl,hc,hu]⟩

theorem g06_recursive_where_arg_exactly_finite_wire499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (arg : Capture) (pat : Pattern) :
    (∃ w, checkG06RecursiveWhereArg499 s cat interp capture arg pat w = true) ↔
      WhereArg s cat interp capture arg pat :=
  ⟨fun ⟨_,h⟩ => checked_g06_recursive_where_arg_is_ordinary499 h,ordinary_where_arg_has_g06_recursive_wire499⟩

def checkG06RecursiveClauseInputs499 (s : GeneralDeclarativeHead320.State)
    (cat : Constructors) (interp : Interpretation) (names : Names) (place : Nat → Capture)
    (index : Nat) : List Pattern → List G06WhereWire499 → Bool
  | [],[] => true
  | p::ps,w::ws =>
      checkG06RecursiveWhereArg499 s cat interp names.input (useArg names (place index) p) p w &&
        checkG06RecursiveClauseInputs499 s cat interp names place (index+1) ps ws
  | _,_ => false

private theorem recursiveClauseSound (s : GeneralDeclarativeHead320.State)
    (cat : Constructors) (interp : Interpretation) (names : Names) (place : Nat → Capture)
    (index : Nat) (ps : List Pattern) (ws : List G06WhereWire499)
    (h : checkG06RecursiveClauseInputs499 s cat interp names place index ps ws = true) :
    All₂ (WhereArg s cat interp names.input) (inputs names place index ps) ps := by
  induction ps generalizing index ws with
  | nil => exact .nil
  | cons p ps ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp h
      exact .cons (checked_g06_recursive_where_arg_is_ordinary499 head) (ih (index+1) ws tail)

private theorem recursiveClauseComplete (s : GeneralDeclarativeHead320.State)
    (cat : Constructors) (interp : Interpretation) (names : Names) (place : Nat → Capture)
    (index : Nat) (ps : List Pattern)
    (h : All₂ (WhereArg s cat interp names.input) (inputs names place index ps) ps) :
    ∃ ws, checkG06RecursiveClauseInputs499 s cat interp names place index ps ws = true := by
  induction ps generalizing index with
  | nil => exact ⟨[],rfl⟩
  | cons p ps ih =>
    cases h with
    | cons head tail =>
      obtain ⟨w,hw⟩ := ordinary_where_arg_has_g06_recursive_wire499 head
      obtain ⟨ws,hws⟩ := ih (index+1) tail
      exact ⟨w::ws,Bool.and_eq_true_iff.mpr ⟨hw,hws⟩⟩

def checkG06OriginalRecursiveClause499 {p : FullProblem} (a : G06OriginalSite498 p)
    (ws : List G06WhereWire499) : Bool :=
  let cur := p.old.state.core.current
  checkG06RecursiveClauseInputs499 cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.names
    (a.frame.placement.compound a.clause) 0 a.clause.arguments ws

/-- Exact at the actual ordered arguments of the obtained original child.
Only lexical bounds and ordinary rows are replayed; no new site, child, or
fitting model is chosen by the certificate. -/
theorem original_recursive_clause_has_exact_g06_where_read499 {p : FullProblem}
    (a : G06OriginalSite498 p) :
    (∃ ws, checkG06OriginalRecursiveClause499 a ws = true) ↔
      All₂ (WhereArg p.old.state.core.current.ordinary
        (authoredRegistry p.old.state.core.current).constructors
        (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input)
        a.child.demand.arguments a.clause.arguments := by
  rw [g06_actual_child_keeps_the_literal_original_clause_ordinal498 a]
  exact ⟨fun ⟨w,h⟩ => recursiveClauseSound _ _ _ _ _ 0 _ w h,
    recursiveClauseComplete _ _ _ _ _ 0 _⟩

theorem original_recursive_clause_uses_one_fitting_g06_model499 {p : FullProblem}
    (a : G06OriginalSite498 p) (ws : List G06WhereWire499)
    (h : checkG06OriginalRecursiveClause499 a ws = true)
    (m : GeneralNominalCommonBridge.Assignment)
    (fit : Models p.old.state.core.current.ordinary m) :
    All₂ (WhereMeaning (authoredRegistry p.old.state.core.current).constructors
      (interpretation p.old.state.core.current.environment.source.snapshot) a.frame.names.input m)
      a.child.demand.arguments a.clause.arguments :=
  GeneralDeclarativeDemand320.where_args
    ((original_recursive_clause_has_exact_g06_where_read499 a).mp ⟨ws,h⟩) m fit

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
