import Yulang.GeneralDeclarativeI65I74KnownFieldForOpenWhere494
import Yulang.GeneralDeclarativeI65I74GeneralWhereSpan496
import Yulang.GeneralDeclarativeI65I74ProjectedAliasClosure496

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeOrigins321 (restriction)
open GeneralDeclarativeLowerKnown321 (Knows constructorTag)
open GeneralDeclarativeWitnessOrigins350 (Table Attached support visible_iff)
open RetainedFull445 (FullProblem)

def zeroScalar496 (row : Equation) : Option Inference.Base :=
  match row.right with
  | .primitive (.scalar base) [] => some base
  | _ => none

theorem zero_scalar_exact496 (row : Equation) (base : Inference.Base) :
    zeroScalar496 row = some base ↔ constructorTag row.right = some (.primitive (.scalar base) 0) := by
  rcases row with ⟨owner,body⟩
  cases body with
  | primitive kind args => cases kind <;> cases args <;> simp [zeroScalar496,constructorTag]
  | «variable» | nominal | record | variant | join => simp [zeroScalar496,constructorTag]

def checkProjectedScalar496 (s : GeneralDeclarativeHead320.State) (t : Table) (name : Nat)
    (criterion : Inference.Base → Bool) : Bool :=
  let aliasGraph := projectedAliasGraph496 s t
  (GeneralDeclarativeWitnessOrigins350.visible t).any fun row => aliasGraph name row.left &&
    (zeroScalar496 row).elim false criterion

theorem check_projected_scalar_exact496 {s : GeneralDeclarativeHead320.State} {t : Table} (attached : Attached s t)
    (name : Nat) (criterion : Inference.Base → Bool) :
    checkProjectedScalar496 s t name criterion = true ↔
      ∃ base, criterion base = true ∧
        Knows (restriction (support attached)) name (.primitive (.scalar base) 0) := by
  rw [checkProjectedScalar496,List.any_eq_true]
  constructor
  · rintro ⟨row,present,used⟩
    obtain ⟨linked,test⟩ := Bool.and_eq_true_iff.mp used
    cases code : zeroScalar496 row with
    | none => simp [code] at test
    | some base =>
      exact ⟨base,by simpa [code] using test,row,(visible_iff attached _).mpr present,
        (projected_alias_graph_exact496 attached _ _).mp linked,(zero_scalar_exact496 _ _).mp code⟩
  · rintro ⟨base,yes,row,present,alias,tag⟩
    exact ⟨row,(visible_iff attached _).mp present,
      Bool.and_eq_true_iff.mpr ⟨(projected_alias_graph_exact496 attached _ _).mpr alias,
        by simpa [(zero_scalar_exact496 _ _).mpr tag] using yes⟩⟩

def checkBackedScalarInt496 (s : GeneralDeclarativeHead320.State) (t : Table) (name : Nat) : Bool :=
  checkProjectedScalar496 s t name (fun base => decide (base = .int))

def checkBackedScalarConflict496 (s : GeneralDeclarativeHead320.State) (t : Table) (name : Nat) : Bool :=
  checkProjectedScalar496 s t name (fun base => decide (base ≠ .int))

theorem check_backed_int_exact496 {s : GeneralDeclarativeHead320.State} {t : Table} (attached : Attached s t) (name : Nat) :
    checkBackedScalarInt496 s t name = true ↔
      Knows (restriction (support attached)) name (.primitive (.scalar .int) 0) := by
  rw [checkBackedScalarInt496,check_projected_scalar_exact496 attached]
  simp

theorem check_backed_nonint_exact496 {s : GeneralDeclarativeHead320.State} {t : Table} (attached : Attached s t) (name : Nat) :
    checkBackedScalarConflict496 s t name = true ↔
      ∃ base, base ≠ .int ∧ Knows (restriction (support attached)) name (.primitive (.scalar base) 0) := by
  simp only [checkBackedScalarConflict496,check_projected_scalar_exact496 attached,decide_eq_true_eq]

def OriginalFieldLocator496 (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493) : Prop :=
  p.old.root.demand.arguments = [a.root] ∧
  (∃ o : Origin, p.old.state.core.origins[a.origins.center]? = some o ∧
    o.slot = a.root.center ∧ o.endpoint = openTerm a.label a.field.center a.tail.center) ∧
  openRow a.root.center a.label a.field.center a.tail.center ∈ p.old.state.core.current.ordinary.equations ∧
  OriginalRosterTailCandidate493 p (a.names .lower) c

def checkOriginalFieldLocator496 (p : FullProblem) (a : RawWhereSpan494) (c : RawTailCandidateClaim493) : Bool :=
  originalWhereSpanArg494 p.old a.root &&
    (checkOriginalTailOrigin493 p.old a.origins.center (a.names .actual) &&
      (decide (openRow a.root.center a.label a.field.center a.tail.center ∈
          p.old.state.core.current.ordinary.equations) &&
        checkOriginalRosterTailCandidate493 p (a.names .lower) c))

theorem check_original_field_locator_exact496 (p : FullProblem) (a : RawWhereSpan494)
    (c : RawTailCandidateClaim493) :
    checkOriginalFieldLocator496 p a c = true ↔ OriginalFieldLocator496 p a c := by
  simp only [checkOriginalFieldLocator496,OriginalFieldLocator496,Bool.and_eq_true,
    original_where_span_argument_exact494,checkOriginalTailOrigin493_exact,
    decide_eq_true_eq,checkOriginalRosterTailCandidate493_exact]
  rfl

theorem original_correlated_shape_gives_its_field_locator496 {p : FullProblem} {a : RawWhereSpan494}
    {c : RawTailCandidateClaim493} (raw : OriginalWhereSpan496 p.old a)
    (atCandidate : OriginalRosterTailCandidate493 p (a.names .lower) c) :
    OriginalFieldLocator496 p a c :=
  ⟨raw.1,(raw.2.2.2.2 .actual).1,(raw.2.2.2.2 .actual).2.1,atCandidate⟩

theorem backed_conflicting_scalar_excludes_the_located_candidate496 {p : FullProblem}
    {a : RawWhereSpan494} {c : RawTailCandidateClaim493} (here : OriginalFieldLocator496 p a c)
    {t : Table} (attached : Attached p.old.state.core.current.ordinary t)
    (conflict : checkBackedScalarConflict496 p.old.state.core.current.ordinary t a.field.center = true) :
    ∃ d, CandidateTape485.OriginalRosterCell485 p c.index (c.ordinal,d) ∧
      ∀ (m : I72.Model), Fits p.old.state m → ∀ capture,
        ¬ CommonRoleOutermostResolver.All₂ (GeneralDeclarativeI65.DeepHead p.old.state.core capture)
          p.old.root.demand.arguments d.head := by
  obtain ⟨args,_,row,d,cell,shape⟩ := here
  obtain ⟨_,different,known⟩ := (check_backed_nonint_exact496 attached _).mp conflict
  exact ⟨d,cell,fun m fit =>
    actual_opposite_open_field_excludes_its_named_head494 args shape row (support attached)
      different known m fit⟩

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
