import OpaqueReceiver657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C657Opaque

/-- Only queries that can be resolved without a payload view. An
inspection request is outside this executable fragment and is not a miss. -/
def readOpaqueProbe (label : String) : Pat → Option Bool
  | .var _ => some true
  | .nominal _ | .list _ => some false
  | .record f pat =>
    if f = label then
      match pat with | .var _ => some true | _ => none
    else some false

def testBit (b : Bool) : Test := if b then .captureOrMatch else .miss

private theorem probe_as_bit {label : String} {p : Pat} {t : Test}
    (w : OpaqueProbe label p t) :
    readOpaqueProbe label p = some (t == .captureOrMatch) := by
  cases w with
  | captureRoot n => rfl
  | captureField n => simp [readOpaqueProbe]
  | wrongField n p ne => simp [readOpaqueProbe,ne]
  | nominalMiss n => rfl
  | listMiss p => rfl

theorem read_probe_exact657 (label : String) (p : Pat) (b : Bool) :
    readOpaqueProbe label p = some b ↔ OpaqueProbe label p (testBit b) := by
  constructor
  · intro h
    cases p with
    | var x =>
      have eq : b = true := (Option.some.inj h).symm
      subst b
      exact .captureRoot x
    | nominal x =>
      have eq : b = false := (Option.some.inj h).symm
      subst b
      exact .nominalMiss x
    | list p =>
      have eq : b = false := (Option.some.inj h).symm
      subst b
      exact .listMiss p
    | record f pat =>
      by_cases eq : f = label
      · subst f
        simp only [readOpaqueProbe,ite_true] at h
        cases pat <;> try contradiction
        rename_i name
        have same : b = true := (Option.some.inj h).symm
        subst b
        exact .captureField name
      · have same : b = false := by simpa [readOpaqueProbe,eq] using h.symm
        subst b
        exact .wrongField f pat eq
  · intro w
    have ran := probe_as_bit w
    cases b <;> exact ran

def readOpaqueRoster (label : String) : List HeadRead → Option (List HeadRead)
  | [] => some []
  | h::hs => do
    let accepted ← readOpaqueProbe label h.head.first
    let rest ← readOpaqueRoster label hs
    return if accepted then h::rest else rest

inductive OpaqueRoster (label : String) : List HeadRead → List HeadRead → Prop where
  | nil : OpaqueRoster label [] []
  | keep (h : HeadRead) {hs out} : OpaqueProbe label h.head.first .captureOrMatch →
      OpaqueRoster label hs out → OpaqueRoster label (h::hs) (h::out)
  | miss (h : HeadRead) {hs out} : OpaqueProbe label h.head.first .miss →
      OpaqueRoster label hs out → OpaqueRoster label (h::hs) out

theorem read_roster_exact657 (label : String) (rows out : List HeadRead) :
    readOpaqueRoster label rows = some out ↔ OpaqueRoster label rows out := by
  constructor
  · induction rows generalizing out with
    | nil =>
      intro h; cases Option.some.inj h; exact .nil
    | cons h hs ih =>
      intro ran
      unfold readOpaqueRoster at ran
      obtain ⟨b,first,tail⟩ := Option.bind_eq_some_iff.mp ran
      obtain ⟨xs,rs,hx⟩ := Option.bind_eq_some_iff.mp tail
      have w := (read_probe_exact657 _ _ _).mp first
      cases b
      · cases Option.some.inj hx
        exact .miss h w (ih _ rs)
      · cases Option.some.inj hx
        exact .keep h w (ih _ rs)
  · intro w
    induction w with
    | nil => rfl
    | keep h test _ ih =>
      have first := (read_probe_exact657 label h.head.first true).mpr test
      simp [readOpaqueRoster,first,ih]
    | miss h test _ ih =>
      have first := (read_probe_exact657 label h.head.first false).mpr test
      simp [readOpaqueRoster,first,ih]

theorem roster_eligible_uniform657 {label : String} {rows xs : List HeadRead}
    (roster : OpaqueRoster label rows xs) (shape : Shape) :
    (rows.filter (firstMatch (.record label shape)) = xs) ∧
      rows.any (firstStrict (.record label shape)) = false := by
  induction roster with
  | nil => exact ⟨rfl,rfl⟩
  | keep h probe _ ih =>
    have wrote := written_visit_exact (opaque_probe_written probe shape)
    simp [firstMatch,firstStrict,wrote,strictTest,ih.1,ih.2]
  | miss h probe _ ih =>
    have wrote := written_visit_exact (opaque_probe_written probe shape)
    simp [firstMatch,firstStrict,wrote,strictTest,ih.1,ih.2]

def classifyOpaque : List HeadRead → OriginalElection
  | [] => .noMatch
  | [h] => .kept h
  | _::_::_ => .ambiguous

def runOpaqueElection (label : String) (rows : List HeadRead) : Option OriginalElection :=
  (readOpaqueRoster label rows).map classifyOpaque

/-- Both directions: result corresponds to the captured visible row
list and classifies it without giving any example payload to the reader. -/
theorem opaque_election_exact657 (label : String) (rows : List HeadRead) (r : OriginalElection) :
    runOpaqueElection label rows = some r ↔
      ∃ xs, OpaqueRoster label rows xs ∧ classifyOpaque xs = r := by
  simp [runOpaqueElection,Option.map_eq_some_iff,read_roster_exact657]

theorem opaque_result_agrees_with_every_payload657 (label : String) (rows : List HeadRead)
    (r : OriginalElection) (ran : runOpaqueElection label rows = some r) (payload : Shape) :
    ElectionPlainWritten (.record label payload) rows r := by
  obtain ⟨xs,w,same⟩ := (opaque_election_exact657 _ _ _).mp ran
  obtain ⟨eligible,no⟩ := roster_eligible_uniform657 w payload
  apply (plain_election_exact _ _ _).mp
  unfold plainElection
  rw [show (rootInspection (.record label payload) ||
    rows.any (firstStrict (.record label payload))) = false by
    rw [no]; rfl]
  simp only [Bool.false_eq_true,ite_false,eligible]
  cases xs with
  | nil => exact same
  | cons x xs => cases xs <;> exact same

#print axioms read_probe_exact657
#print axioms read_roster_exact657
#print axioms opaque_election_exact657
#print axioms opaque_result_agrees_with_every_payload657
end C657Opaque
