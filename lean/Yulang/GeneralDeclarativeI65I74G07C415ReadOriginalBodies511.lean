import Yulang.GeneralDeclarativeI65I74G07C415ReadShapes511
import Yulang.GeneralDeclarativeI65I74RawStructuralCycle496

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open GeneralDeclarations (Declaration)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open GeneralDeclarativeGraphRows321 (observed)
open GeneralNominalCenteredHeadMatExpressions (application)
open GeneralSourceMetadataRows291 (interpretation)
open ClosedResidual415 (ClosedRows ClosedParent ClosedChild ExactCandidate readCandidate415 query415 childHead415)
open OpenTail414 (checkRawSiteCycle496 check_raw_site_cycle_exact496 openHead tailRequirement)

theorem existing_raw_site_test_is_clear_exactly_without_the_original_cycle511
    (s : GeneralDeclarativeHead320.State) (site : Nat) :
    checkRawSiteCycle496 s site = false ↔ ¬ AliasCycle s (observed s) site := by
  have e := check_raw_site_cycle_exact496 s site
  cases h : checkRawSiteCycle496 s site <;> simp_all

def singleVisibleOriginalCandidate511 (s : I72.State) (q : I72.Request) :
    Option (ExactCandidate s q) := do
  let j ← unfilterOrdinal395 (fun r : Declaration => r.role == q.demand.role)
    (authoredRegistry s.core.current).declarations 0
  readCandidate415 s q j

private theorem sameAuthoredIdCannotMove511 (rs : List Declaration)
    (unique : (rs.map Declaration.id).Nodup) (d : Declaration) (j k : Nat)
    (first : rs[j]? = some d) (second : rs[k]? = some d) : j = k := by
  have jIn : j < (rs.map Declaration.id).length := by
    simpa using (List.getElem?_eq_some_iff.mp first).1
  apply (List.Nodup.getElem?_inj jIn unique).mp
  simp [List.getElem?_map,first,second]

private theorem candidate_reader_keeps_requested_ordinal511 {s q j} {d : ExactCandidate s q}
    (found : readCandidate415 s q j = some d) : d.ordinal = j := by
  unfold readCandidate415 at found
  dsimp only at found
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  split at found <;> try contradiction
  cases Option.some.inj found
  rfl

theorem original_singleton_candidate_replays_the_old_physical_declaration_without_ordinal511
    {s q j} {d : ExactCandidate s q} (found : readCandidate415 s q j = some d) :
    singleVisibleOriginalCandidate511 s q = some d := by
  let rows := (authoredRegistry s.core.current).declarations
  let rule := fun r : Declaration => r.role == q.demand.role
  have visibleAt : (visible s.core q)[0]? = some d.decl := by rw [d.visibleOne]; rfl
  obtain ⟨actual,k,entry⟩ := unfilterOrdinal395_exact rule rows 0 visibleAt
  have physical := sameAuthoredIdCannotMove511 rows d.declarationIds d.decl actual d.ordinal entry d.authored
  have p : actual = j := physical.trans (candidate_reader_keeps_requested_ordinal511 found)
  subst actual
  simpa [singleVisibleOriginalCandidate511,k,p,rows,rule] using found

def readParentBodyFromSafeCandidate511 {s q} (a : ClosedRows s q) (c : ExactCandidate s q)
    (safe : ¬ AliasCycle s.core.current.ordinary (observed s.core.current.ordinary) a.intSlot) :
    Option (ClosedParent a) :=
  let cur := s.core.current
  match head : c.decl.head, req : c.decl.requirements with
  | [.record label (.app intName []) (.var binder)], [clause] =>
    if exact : label = a.x ∧ clause.role ≠ q.demand.role ∧
        clause = tailRequirement clause.role binder clause.id then
      match intAt : application (authoredRegistry cur).constructors
            (interpretation cur.environment.source.snapshot) intName [] with
      | some (.primitive (.scalar .int) []) =>
        some ⟨c,intName,binder,clause.role,clause.id,exact.2.1,
          by simpa [openHead,exact.1] using head,
          req.trans (congrArg (fun x => [x]) exact.2.2),intAt,safe⟩
      | _ => none
    else none
  | _,_ => none

def readChildBodyFromSafeCandidate511 {s q} {a : ClosedRows s q} (p : ClosedParent a)
    (c : ExactCandidate s (query415 q p.childRole a.residual))
    (safe : ¬ AliasCycle s.core.current.ordinary (observed s.core.current.ordinary) a.strSlot) :
    Option (ClosedChild p) :=
  let cur := s.core.current
  if noWhere : c.decl.requirements = [] then
    match head : c.decl.head with
    | [.record label (.var binder) (.app emptyName [])] =>
      if same : label = a.y then
        match emptyAt : application (authoredRegistry cur).constructors
            (interpretation cur.environment.source.snapshot) emptyName [] with
        | some (.primitive .emptyRecord []) =>
          some ⟨c,emptyName,binder,by simpa [childHead415,same] using head,noWhere,emptyAt,safe⟩
        | _ => none
      else none
    | _ => none
  else none

def discoverClosedParent511 {s q} (a : ClosedRows s q) : Option (ClosedParent a) := do
  let c ← singleVisibleOriginalCandidate511 s q
  let cur := s.core.current.ordinary
  if h : checkRawSiteCycle496 cur a.intSlot = false then
    readParentBodyFromSafeCandidate511 a c
      ((existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mp h)
  else none

def discoverClosedChild511 {s q} {a : ClosedRows s q} (p : ClosedParent a) :
    Option (ClosedChild p) := do
  let c ← singleVisibleOriginalCandidate511 s (query415 q p.childRole a.residual)
  let cur := s.core.current.ordinary
  if h : checkRawSiteCycle496 cur a.strSlot = false then
    readChildBodyFromSafeCandidate511 p c
      ((existing_raw_site_test_is_clear_exactly_without_the_original_cycle511 ..).mp h)
  else none

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
