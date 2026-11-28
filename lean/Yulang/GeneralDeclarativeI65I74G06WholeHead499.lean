import Yulang.GeneralDeclarativeI65I74G06SourcePacket499
import Yulang.GeneralDeclarativeI65I74GeneralWhereSpan496

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (DeepHead)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (State)
open GeneralDeclarativeDemand320 (Bounds)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralNominalCenteredHeadMatExpressions (translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open OpenTail414 (checkGeneralWhereBounds496 check_general_where_bounds_exact496)

def G06DirectWholeHead499 (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (arg : Capture) (pat : Pattern) : Prop :=
  Bounds s arg ∧ ∃ code, translate cat interp pat = some code ∧
    ⟨arg.center,logical capture .actual code⟩ ∈ s.equations

def checkG06DirectWholeHead499 (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (arg : Capture) (pat : Pattern) : Bool :=
  match translate cat interp pat with
  | none => false
  | some code =>
    checkGeneralWhereBounds496 s arg &&
    decide (⟨arg.center,logical capture .actual code⟩ ∈ s.equations)

theorem g06_direct_whole_head_checks_the_literal_equation499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (arg : Capture) (pat : Pattern) :
    checkG06DirectWholeHead499 s cat interp capture arg pat = true ↔
      G06DirectWholeHead499 s cat interp capture arg pat := by
  cases compiled : translate cat interp pat with
  | none => simp [checkG06DirectWholeHead499,G06DirectWholeHead499,compiled]
  | some code => simp [checkG06DirectWholeHead499,G06DirectWholeHead499,compiled,check_general_where_bounds_exact496]

def checkG06DirectWholeHeads499 (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) : List Capture → List Pattern → Bool
  | [], [] => true
  | a::as, p::ps => checkG06DirectWholeHead499 s cat interp capture a p &&
      checkG06DirectWholeHeads499 s cat interp capture as ps
  | _, _ => false

theorem g06_direct_whole_heads_retain_original_alignment499
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (capture : Nat → Capture) (as : List Capture) (ps : List Pattern) :
    checkG06DirectWholeHeads499 s cat interp capture as ps = true ↔
      All₂ (G06DirectWholeHead499 s cat interp capture) as ps := by
  induction as generalizing ps with
  | nil =>
    cases ps with
    | nil => exact ⟨fun _ => .nil,fun _ => rfl⟩
    | cons _ _ => exact ⟨fun h => by contradiction,fun h => by cases h⟩
  | cons a as ih =>
    cases ps with
    | nil => exact ⟨fun h => by contradiction,fun h => by cases h⟩
    | cons p ps =>
      constructor
      · intro passing
        obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp passing
        exact .cons ((g06_direct_whole_head_checks_the_literal_equation499 s cat interp capture a p).mp h) ((ih ps).mp t)
      · intro derived
        cases derived with
        | cons h t =>
          exact Bool.and_eq_true_iff.mpr ⟨
            (g06_direct_whole_head_checks_the_literal_equation499 s cat interp capture a p).mpr h,
            (ih ps).mpr t⟩

def checkG06OriginalWholeHeadSpan499 {p : FullProblem} (a : G06OriginalSite498 p)
    (_unused : List Nat) : Bool :=
  let cur := p.old.state.core.current
  checkG06DirectWholeHeads499 cur.ordinary (authoredRegistry cur).constructors
    (interpretation cur.environment.source.snapshot) a.frame.input
    p.old.root.demand.arguments a.frame.decl.head

theorem original_g06_whole_rows_supply_the_real_deep_head_span499
    {p : FullProblem} (a : G06OriginalSite498 p) (token : List Nat)
    (accepted : checkG06OriginalWholeHeadSpan499 a token = true) :
    G06OriginalHeadSpan499 a := by
  let cur := p.old.state.core.current
  have read := (g06_direct_whole_heads_retain_original_alignment499 cur.ordinary
    (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot)
    a.frame.input p.old.root.demand.arguments a.frame.decl.head).mp accepted
  exact GeneralDeclarativeNormalized320.ordered_map read (fun _ _ _ _ ⟨bounds,code,compiled,row⟩ =>
    DeepHead.ordinary ⟨bounds,code,compiled,.direct (.whole row)⟩)

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
