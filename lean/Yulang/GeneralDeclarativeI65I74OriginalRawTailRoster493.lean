import Yulang.GeneralDeclarativeI65I74OriginalRawTailReadiness493
import Yulang.GeneralDeclarativeI65I74OriginalRoster485

namespace Yulang.GeneralDeclarativeI65.I72.OpenTail414
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry Current)
open GeneralNominalCenteredHeadMatExpressions (application)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralSourceMetadataRoles291 (RoleSource)
open GeneralSourceMetadataFiniteLookup291 (get)
open GeneralDeclarativeWitnessModeCoverage357 (DeclarationCovered checkDecl declaration_exact)
open RetainedFull445 (FullProblem)
open CandidateTape485 (rosterCell485 OriginalRosterCell485 roster_cell_reads_exactly_its_two_original_slots485)
open GeneralDeclarativeOrigins321 (Supported)
open GeneralDeclarativeLowerKnown321 (Delayed)
open GeneralDeclarativeDemand320 (Demand)
open GeneralDeclarativeWhere319 (Capture)

structure RawTailCandidateClaim493 where
  index : Nat
  ordinal : Nat
  intName : Nat
  binder : Nat
  clause : Nat
  deriving DecidableEq

def checkOriginalTailRole493 (r : RoleSource) (role : Nat) : Bool :=
  GeneralSourceMetadataRoles291.check r &&
    (get role (GeneralSourceMetadataRoles291.index r)).isSome

theorem checkOriginalTailRole493_exact (r : RoleSource) (role : Nat) :
    checkOriginalTailRole493 r role = true ↔
      GeneralSourceMetadataRoles291.Valid r ∧ ∃ k ∈ r.rows, k.role = role := by
  simp only [checkOriginalTailRole493,Bool.and_eq_true,GeneralSourceMetadataRoles291.check_exact]
  constructor
  · rintro ⟨valid,ha⟩
    cases h : get role (GeneralSourceMetadataRoles291.index r) with
    | none => simp [h] at ha
    | some k =>
      obtain ⟨member,actual⟩ := GeneralSourceMetadataRoles291.indexed h
      exact ⟨valid,k,member,actual⟩
  · rintro ⟨valid,k,member,actual⟩
    refine ⟨valid,?_⟩
    have found := GeneralSourceMetadataRoles291.lookup_row valid member
    simp [(actual ▸ found : get role (GeneralSourceMetadataRoles291.index r) = some k)]

def originalTailActualInt493 (cur : Current) (nm : Nat) : Bool :=
  match application (authoredRegistry cur).constructors
      (interpretation cur.environment.source.snapshot) nm [] with
  | some (.primitive (.scalar .int) []) => true
  | _ => false

private theorem originalTailActualInt493_exact (cur : Current) (nm : Nat) :
    originalTailActualInt493 cur nm = true ↔
      application (authoredRegistry cur).constructors (interpretation cur.environment.source.snapshot) nm [] =
        some (.primitive (.scalar .int) []) := by
  unfold originalTailActualInt493
  split
  · simp_all
  · rename_i actual nope
    apply iff_of_false (by decide)
    exact nope

def TailCandidateLocalShape493 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) (d : Declaration) : Prop :=
  let curr := p.old.state.core.current
  let role := p.old.root.demand.role
  let roles := curr.environment.source.roles
  (GeneralSourceMetadataRoles291.Valid roles ∧ ∃ row ∈ roles.rows, row.role = role) ∧
  d.head = [openHead a.label c.intName c.binder] ∧
  d.requirements = [tailRequirement role c.binder c.clause] ∧
  d.associated = [] ∧ d.outputBinders = [] ∧
  DeclarationCovered curr.environment d ∧ RecordK2412.header412 curr d = true ∧
  application (authoredRegistry curr).constructors
    (interpretation curr.environment.source.snapshot) c.intName [] =
    some (.primitive (.scalar .int) [])

def checkTailCandidateLocalShape493 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) (d : Declaration) : Bool :=
  let curr := p.old.state.core.current
  let role := p.old.root.demand.role
  checkOriginalTailRole493 curr.environment.source.roles role &&
    (decide (d.head = [openHead a.label c.intName c.binder]) &&
     (decide (d.requirements = [tailRequirement role c.binder c.clause]) &&
      (d.associated.isEmpty && (d.outputBinders.isEmpty &&
       (checkDecl curr.environment d && (RecordK2412.header412 curr d &&
        originalTailActualInt493 curr c.intName))))))

theorem checkTailCandidateLocalShape493_exact (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) (d : Declaration) :
    checkTailCandidateLocalShape493 p a c d = true ↔ TailCandidateLocalShape493 p a c d := by
  simp only [checkTailCandidateLocalShape493,TailCandidateLocalShape493,
    Bool.and_eq_true,checkOriginalTailRole493_exact,decide_eq_true_eq,
    List.isEmpty_iff,declaration_exact,originalTailActualInt493_exact]

def OriginalRosterTailCandidate493 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) : Prop :=
  ∃ d, OriginalRosterCell485 p c.index (c.ordinal,d) ∧ TailCandidateLocalShape493 p a c d

def checkOriginalRosterTailCandidate493 (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) : Bool :=
  match rosterCell485 p c.index with
  | none => false
  | some (ord,d) => decide (ord = c.ordinal) && checkTailCandidateLocalShape493 p a c d

theorem checkOriginalRosterTailCandidate493_exact (p : FullProblem) (a : RawTailNames493)
    (c : RawTailCandidateClaim493) :
    checkOriginalRosterTailCandidate493 p a c = true ↔ OriginalRosterTailCandidate493 p a c := by
  unfold checkOriginalRosterTailCandidate493 OriginalRosterTailCandidate493
  have rel : (∃ d, OriginalRosterCell485 p c.index (c.ordinal,d) ∧ TailCandidateLocalShape493 p a c d) ↔
      (∃ d, rosterCell485 p c.index = some (c.ordinal,d) ∧ TailCandidateLocalShape493 p a c d) := by
    constructor
    · rintro ⟨d,h,t⟩
      exact ⟨d,(roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mpr h,t⟩
    · rintro ⟨d,h,t⟩
      exact ⟨d,(roster_cell_reads_exactly_its_two_original_slots485 _ _ _).mp h,t⟩
  rw [rel]
  cases read : rosterCell485 p c.index with
  | none => simp
  | some pair =>
    rcases pair with ⟨ord,d⟩
    simp only [Bool.and_eq_true,decide_eq_true_eq,checkTailCandidateLocalShape493_exact,
      Option.some.injEq,Prod.mk.injEq]
    exact ⟨fun ⟨h,shape⟩ => ⟨d,⟨h,rfl⟩,shape⟩,
      fun ⟨e,⟨h,same⟩,shape⟩ => ⟨h,same ▸ shape⟩⟩

def checkOriginalIsolatedTailCandidate493 (p : FullProblem) (w : OpenWire)
    (a : RawTailNames493) (c : RawTailCandidateClaim493) : Bool :=
  checkAliasIsolatedOriginalRawTail493 p.old w a && checkOriginalRosterTailCandidate493 p a c

theorem checkOriginalIsolatedTailCandidate493_exact (p : FullProblem) (w : OpenWire)
    (a : RawTailNames493) (c : RawTailCandidateClaim493) :
    checkOriginalIsolatedTailCandidate493 p w a c = true ↔
      ((OriginalRawTailFragment493 p.old w a ∧
          List410.checkExactEscape p.old.state.core.current.ordinary a.root w.rootEscape = true) ∧
        RawTailAliasRankSeparated493 p.old w a) ∧
      OriginalRosterTailCandidate493 p a c := by
  simp only [checkOriginalIsolatedTailCandidate493, Bool.and_eq_true,
    checkAliasIsolatedOriginalRawTail493_exact,checkOriginalRosterTailCandidate493_exact]

theorem checkedOriginalIsolatedTailCandidate493_sound {p : FullProblem} {w : OpenWire}
    {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true) :
    OriginalRawTailFragment493 p.old w a ∧ ¬ RootCycle p.old.state p.old.root ∧
      OriginalRawTailHasNoAliasedDefinition493 p.old a ∧ OriginalRosterTailCandidate493 p a c := by
  obtain ⟨tail,candidate⟩ := Bool.and_eq_true_iff.mp checked
  obtain ⟨raw,safe,isolated⟩ := checkedAliasIsolatedOriginalRawTail493_sound tail
  exact ⟨raw,safe,isolated,(checkOriginalRosterTailCandidate493_exact _ _ _).mp candidate⟩

theorem an_existing_X4_candidate_checks_at_its_original_roster_cell493 (p : FullProblem)
    (a : OpenInput p.old.state p.old.root) (seen : OpenCandidate a) (i ord : Nat)
    (original : OriginalRosterCell485 p i (ord,seen.decl)) :
    checkOriginalRosterTailCandidate493 p ⟨a.root,a.label,a.field,a.tail⟩
      ⟨i,ord,seen.intName,seen.binder,seen.clause⟩ = true := by
  refine (checkOriginalRosterTailCandidate493_exact ..).mpr ⟨seen.decl,original,?_⟩
  exact ⟨⟨seen.roleTable,seen.role⟩,seen.head,seen.requirements,seen.associated,
    seen.noOutputBinders,seen.covered,seen.header,seen.actualInt⟩

theorem checkedOriginalIsolatedTailCandidate493_delays_the_named_lower
    {p : FullProblem} {w : OpenWire} {a : RawTailNames493} {c : RawTailCandidateClaim493}
    (checked : checkOriginalIsolatedTailCandidate493 p w a c = true)
    {completed : Nat → Prop} (support : Supported p.old.state.core.current.ordinary completed)
    (d : Demand) (arg : Capture) (originalArg : arg ∈ d.arguments) (sameTail : arg.lower = a.tail) :
    Delayed support d :=
  checkedAliasIsolatedOriginalRawTail493_delays_demand_at_that_lower
    (Bool.and_eq_true_iff.mp checked).1 support d arg originalArg sameTail

end Yulang.GeneralDeclarativeI65.I72.OpenTail414
