import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OrdinaryNegative657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Opaque

/-- Capture the singleton record or capture its field, or fail above that
field. None of these tests inspect the function value in the field.
This is a proof fragment, not an inferred type or new language rule. -/
inductive OpaqueProbe (field : String) : Pat → Test → Prop where
  | captureRoot (name : String) : OpaqueProbe field (.var name) .captureOrMatch
  | captureField (name : String) : OpaqueProbe field (.record field (.var name)) .captureOrMatch
  | wrongField (name : String) (p : Pat) : name ≠ field → OpaqueProbe field (.record name p) .miss
  | nominalMiss (name : String) : OpaqueProbe field (.nominal name) .miss
  | listMiss (p : Pat) : OpaqueProbe field (.list p) .miss

theorem opaque_probe_written {field : String} {p : Pat} {t : Test}
    (fit : OpaqueProbe field p t) (payload : Shape) :
    WrittenVisit p (.record field payload) t := by
  cases fit with
  | captureRoot n => exact .capture n _
  | captureField n => exact .recordValue field (.capture n payload)
  | wrongField n p ne => exact .recordFieldMismatch n field p payload ne
  | nominalMiss n => exact .nominalNotRecord n field payload
  | listMiss p => exact .listNotRecord p field payload

theorem probe_does_not_inspect {field : String} {p : Pat} {test : Test}
    (fit : OpaqueProbe field p test) : strictTest test = false := by
  cases fit <;> rfl

theorem opaque_head_invariant (field : String) (vs : List HeadRead)
    (allSafe : ∀ h ∈ vs, ∃ t, OpaqueProbe field h.head.first t)
    (x y : Shape) :
    vs.any (firstStrict (.record field x)) = false ∧
    vs.filter (firstMatch (.record field x)) =
      vs.filter (firstMatch (.record field y)) := by
  induction vs with
  | nil => exact ⟨rfl,rfl⟩
  | cons h rest ih =>
    obtain ⟨t,safe⟩ := allSafe h (by simp)
    have xRead := written_visit_exact (opaque_probe_written safe x)
    have yRead := written_visit_exact (opaque_probe_written safe y)
    have strict : firstStrict (.record field x) h = false := by
      simpa only [firstStrict,xRead] using probe_does_not_inspect safe
    have matchEq : firstMatch (.record field x) h = firstMatch (.record field y) h := by
      simp only [firstMatch,xRead,yRead]
    have tailSafe := ih (fun h hr => allSafe h (List.mem_cons_of_mem _ hr))
    simp only [List.any_cons,strict,Bool.false_or,tailSafe.1,List.filter_cons,matchEq,tailSafe.2,and_self]

theorem opaque_plain_election_invariant657 (field : String) (vs : List HeadRead)
    (allSafe : ∀ h ∈ vs, ∃ t, OpaqueProbe field h.head.first t)
    (x y : Shape) :
    plainElection (.record field x) vs = plainElection (.record field y) vs := by
  have u := opaque_head_invariant field vs allSafe x y
  have v := opaque_head_invariant field vs allSafe y x
  simp [plainElection,rootInspection,u.1,v.1,u.2]

/-- With no where clauses and only non-inspecting head patterns, the
same independent judgment holds for every opaque field payload. -/
theorem opaque_closed_where_invariant657 (field : String) (vs : List HeadRead)
    (allSafe : ∀ h ∈ vs, ∃ t, OpaqueProbe field h.head.first t)
    (x y : Shape) (out : OriginalElection) :
    WhereElectionWritten (.record field x) (vs.map fun h => (h,[])) out ↔
      WhereElectionWritten (.record field y) (vs.map fun h => (h,[])) out := by
  rw [← where_election_exact,← where_election_exact]
  have stable (payload : Shape) :
      whereElection (.record field payload) (vs.map fun h => (h,[])) =
        plainElection (.record field payload) vs := by
    unfold whereElection
    have no : (vs.map fun h => (h,([] : List WhereAt))).any
        (fun p => seenWhereCycle p.1 (.record field payload) p.2) = false := by
      induction vs with
      | nil => rfl
      | cons h rest eq =>
        simp only [List.map_cons,List.any_cons,seenWhereCycle,List.any_nil,Bool.and_false,Bool.false_or]
        simpa only [seenWhereCycle] using eq (fun x hx => allSafe x (List.mem_cons_of_mem _ hx))
    simp [no, List.map_map, Function.comp_def]
  rw [stable,stable,opaque_plain_election_invariant657 field vs allSafe x y]

#print axioms opaque_probe_written
#print axioms opaque_plain_election_invariant657
#print axioms opaque_closed_where_invariant657
end C657Opaque
