import Yulang.GeneralDeclarativeI65I74SourceSupplyFiniteProbe502
import Yulang.GeneralDeclarativeI65I74SourceSupplyAdapters502

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open G06Scope498
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeWitnessOrigins350 (visible)
open OpenTail414 (exactExpressionHead496 projectedAliasGraph496 projected_alias_graph_exact496)

deriving instance DecidableEq for OriginProbeStep502

structure StructuralClashWire502 where
  written : List RigidProbeWire502
  physical : List RigidProbeWire502

def readStructuralClashLocation502 (p : FullProblem) (key : G06ConflictKey498)
    (wire : StructuralClashWire502) : Option (List OriginProbeStep502 × Expr) := do
  let (ordinal,candidate) ← rosterCell485 p key.index
  if ordinal ≠ key.ordinal then none else do
    let pat ← candidate.head[key.headArgument]?
    let arg ← p.old.root.demand.arguments[key.headArgument]?
    if captureKey498 arg ≠ key.originalArgument then none else do
      let cur := p.old.state.core.current
      let code ← translate (authoredRegistry cur).constructors
        (interpretation cur.environment.source.snapshot) pat
      let (path,expected) ← runRigidProbe502 [] code wire.written
      let (actual,leaf) ← runRigidProbe502 cur.ordinary.equations (.variable arg.center) wire.physical
      match leaf with
      | .variable slot =>
        if actual = path ∧ slot = key.originalSite then some (path,expected) else none
      | _ => none

def checkStructuralClashWire502 {p : FullProblem}
    (s : SourceLedger502 p) (key : G06ConflictKey498) (wire : StructuralClashWire502) : Bool :=
  match readStructuralClashLocation502 p key wire with
  | none => false
  | some (_,expected) =>
    decide (exactExpressionHead496 expected = some key.expected) &&
      (decide (key.equation ∈ GeneralDeclarativeWitnessOrigins350.visible s.table) &&
       (projectedAliasGraph496 p.old.state.core.current.ordinary s.table key.originalSite key.equation.left &&
        (decide (exactExpressionHead496 key.equation.right = some key.found) &&
         decide (key.found ≠ key.expected))))

theorem a_structural_location_probe_reads_the_same_original_candidate_and_written_path502
    {p : FullProblem} {key : G06ConflictKey498} {wire : StructuralClashWire502}
    {path : List OriginProbeStep502} {expected : Expr}
    (ran : readStructuralClashLocation502 p key wire = some (path,expected)) :
    let cur := p.old.state.core.current
    ∃ candidate pat arg code,
      CandidateTape485.OriginalRosterCell485 p key.index (key.ordinal,candidate) ∧
      candidate.head[key.headArgument]? = some pat ∧
      p.old.root.demand.arguments[key.headArgument]? = some arg ∧
      captureKey498 arg = key.originalArgument ∧
      translate (authoredRegistry cur).constructors
        (interpretation cur.environment.source.snapshot) pat = some code ∧
      OriginProbe502 [] code path expected ∧
      OriginProbe502 cur.ordinary.equations (.variable arg.center) path (.variable key.originalSite) := by
  simp only [readStructuralClashLocation502,bind,Option.bind_eq_some_iff] at ran
  obtain ⟨⟨ordinal,candidate⟩,roster,ran⟩ := ran
  by_cases same : ordinal = key.ordinal
  · subst ordinal
    simp only [ne_eq,not_true_eq_false,ite_false,Option.bind_eq_some_iff] at ran
    obtain ⟨pat,headAt,arg,argAt,ran⟩ := ran
    by_cases named : captureKey498 arg = key.originalArgument
    · simp only [named,not_true_eq_false,ite_false,Option.bind_eq_some_iff] at ran
      obtain ⟨code,compiled,⟨written,endpoint⟩,source,⟨actual,leaf⟩,physical,ran⟩ := ran
      cases leaf <;> try contradiction
      case «variable» slot =>
        by_cases align : actual = written ∧ slot = key.originalSite
        · simp only [align] at ran
          obtain ⟨rfl,rfl⟩ := ran
          obtain ⟨rfl,rfl⟩ := align
          exact ⟨candidate,pat,arg,code,(roster_cell_reads_exactly_its_two_original_slots485 ..).mp roster,
            headAt,argAt,named,compiled,
            finite_rigid_probe_reads_only_its_actual_rows_and_subexpressions502 source,
            finite_rigid_probe_reads_only_its_actual_rows_and_subexpressions502 physical⟩
        · simp [align] at ran
    · simp [named] at ran
  · simp [same] at ran

theorem positive_structural_clash_is_exactly_the_original_finite_two_path_read502
    {p : FullProblem} (s : SourceLedger502 p) (key : G06ConflictKey498) :
    KnownClash502 s key ↔ ∃ wire, checkStructuralClashWire502 s key wire = true := by
  obtain ⟨attached⟩ := s.tableAttached
  have visibleRows (row) :
      row ∈ (GeneralDeclarativeOrigins321.restriction
        (GeneralDeclarativeWitnessOrigins350.support attached)).equations ↔
      row ∈ (GeneralDeclarativeOrigins321.restriction s.backed).equations :=
    (GeneralDeclarativeWitnessOrigins350.visible_iff attached row).trans (s.visible row)
  have sameAlias : projectedAliasGraph496 p.old.state.core.current.ordinary s.table
      key.originalSite key.equation.left = true ↔
      GeneralDeclarativeLowerKnown321.Alias (GeneralDeclarativeOrigins321.restriction s.backed)
        key.originalSite key.equation.left := by
    refine (projected_alias_graph_exact496 attached ..).trans ⟨?_,?_⟩
    · exact GeneralDeclarativeLowerKnown321.alias_mono rfl (fun row => (visibleRows row).mp)
    · exact GeneralDeclarativeLowerKnown321.alias_mono rfl (fun row => (visibleRows row).mpr)
  constructor
  · rintro ⟨d,pat,arg,code,expected,path,roster,headAt,argAt,keyNames,compiled,source,wants,
      location,backed,alias,found,distinct⟩
    obtain ⟨written,readWritten⟩ := every_independent_rigid_source_path_has_a_finite_ordinal_wire502 source
    obtain ⟨physical,readPhysical⟩ := every_independent_rigid_source_path_has_a_finite_ordinal_wire502 location
    refine ⟨⟨written,physical⟩,?_⟩
    have exactRoster := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr roster
    have loc : readStructuralClashLocation502 p key ⟨written,physical⟩ = some (path,expected) := by
      simp [readStructuralClashLocation502,exactRoster,headAt,argAt,keyNames,compiled,readWritten,readPhysical]
    simp [checkStructuralClashWire502,loc,wants,(s.visible _).mpr backed,sameAlias.mpr alias,found,distinct]
  · rintro ⟨wire,yes⟩
    cases read : readStructuralClashLocation502 p key wire with
    | none => simp [checkStructuralClashWire502,read] at yes
    | some pair =>
      obtain ⟨path,expected⟩ := pair
      simp only [checkStructuralClashWire502,read,Bool.and_eq_true,decide_eq_true_eq] at yes
      obtain ⟨d,pat,arg,code,roster,headAt,argAt,names,compiled,source,physical⟩ :=
        a_structural_location_probe_reads_the_same_original_candidate_and_written_path502 read
      exact ⟨d,pat,arg,code,expected,path,roster,headAt,argAt,names,compiled,source,yes.1,physical,
        (s.visible _).mp yes.2.1,sameAlias.mp yes.2.2.1,yes.2.2.2.1,yes.2.2.2.2⟩

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
