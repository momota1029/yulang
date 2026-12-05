import Yulang.GeneralDeclarativeI65I74SurfaceA2I127Proof640
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiNestedGround631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125ScopeProbe642

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def guest : Role2 :=
  {Nested631.viewer with declaration := {Nested631.viewer.declaration with name := "Guest"}}

def guestHead : Impl2 :=
  {Nested631.good with role := "Guest", body := some ("view",.string "guest")}

def inspectingHead : Impl2 :=
  {Nested631.good with heads := [.record "n" (.record "next" (.var "a")),.nominal "rose"]}

def singleMatch : Source2 :=
  {Nested631.file with rows := Nested631.file.rows.take 11 ++
    [.role Nested631.viewer,.role guest,.impl Nested631.good]}

def interRoleCycle : Source2 :=
  {singleMatch with rows := singleMatch.rows.take 13 ++ [.impl inspectingHead,.impl guestHead]}

def interRoleCycleSwapped : Source2 :=
  {singleMatch with rows := singleMatch.rows.take 11 ++
    [.role guest,.role Nested631.viewer,.impl guestHead,.impl inspectingHead]}

def bothSafe : Source2 :=
  {singleMatch with rows := singleMatch.rows.take 13 ++ [.impl Nested631.good,.impl guestHead]}

/-- Observational facts about each role, not a priority rule. The old checker
can supply a physical tape. Its single global election must not determine
whether distinct roles are first counted by names or by eligible seats. -/
structure RoleObservation where
  name : String
  eligibleRows : List Nat
  K2Rows : List Nat
  deriving DecidableEq, Repr

def observe (f : Source2) (tape : List Seat2) : List RoleObservation :=
  (List.range f.rows.length).filterMap fun i => do
    let .role r ← f.rows[i]? | none
    if r.declaration.method != f.consumer.method then none else
      let localTape := tape.filter (fun s => s.roleRow == i && eligible s.visits)
      return ⟨r.declaration.name, localTape.map Seat2.owner,
        (localTape.filter fun s =>
          !(positionalReturns s.visits).isEmpty || !s.whereReturns.isEmpty).map Seat2.owner⟩

def readFacts (bytes : ByteArray) (q : Nat) :
    Option (List RoleObservation × List (Nat × Site × Nat)) := do
  let f ← decodeTrial bytes
  let (_,w) ← run635 f q
  return (observe f w.visits, rootReturns w.inputs)

/-- Independent written relation for one ordinary seat owned by the
specified role row. It is deliberately not an inter-role election. -/
def WrittenRoleSeat (f : Source2) (l r : Shape) (roleRow declRow : Nat) : Prop :=
  ∃ d role a b u v, MultiHeadWritten f declRow d roleRow role ∧ d.heads = [a,b] ∧
    WrittenVisit a l u ∧ WrittenVisit b r v ∧ u ≠ .miss ∧ v ≠ .miss

theorem role_seat_exact642 (f : Source2) (l r : InputSite) (roleRow declRow : Nat) :
    (∃ s ∈ actualPairTape632 f l r,
      s.roleRow = roleRow ∧ s.owner = declRow ∧ eligible s.visits = true) ↔
      WrittenRoleSeat f l.shape r.shape roleRow declRow := by
  constructor
  · rintro ⟨s,seen,ri,di,ok⟩
    obtain ⟨d,rr,role,a,b,head,heads,_,ws,tests,_⟩ :=
      computed_seat_has_written_head (seat_tape_row633 seen)
    have noMiss := (eligible_two_tests s _ _ tests).mp ok
    rw [di, ← ws, ri] at head
    exact ⟨d,role,a,b,visit a l.shape,visit b r.shape,head,heads,
      executable_visit_written a l.shape,executable_visit_written b r.shape,noMiss.1,noMiss.2⟩
  · rintro ⟨d,role,a,b,u,v,head,heads,hu,hv,nu,nv⟩
    obtain ⟨s,h,owner,rr,tests,_⟩ := paired_visits_for_written_head l r head heads
    rw [written_visit_exact hu,written_visit_exact hv] at tests
    exact ⟨s,seat_tape_contains633 h,rr,owner,(eligible_two_tests s _ _ tests).mpr ⟨nu,nv⟩⟩

/-- A returning position remains tied to the same named role seat. This
factorization does not order it against another role's name ambiguity. -/
theorem role_head_return_exact642 (f : Source2) (l r : InputSite) (roleRow declRow : Nat) :
    (∃ s ∈ actualPairTape632 f l r,
      s.roleRow = roleRow ∧ s.owner = declRow ∧ positionalReturns s.visits ≠ []) ↔
      (WrittenRoleSeat f l.shape r.shape roleRow declRow ∧
        PairInspectsCycle f l.shape r.shape declRow) := by
  constructor
  · rintro ⟨s,seen,who,owner,hit⟩
    have ok := ((positional_returns_characterization s.visits).mp hit).1
    have h := seat_tape_row633 seen
    rw [owner] at h
    exact ⟨(role_seat_exact642 f l r roleRow declRow).mp ⟨s,seen,who,owner,ok⟩,
      (paired_head_k2_iff f l r declRow).mp ⟨s,h,hit⟩⟩
  · rintro ⟨own,k2⟩
    obtain ⟨s,seen,who,owner,_⟩ := (role_seat_exact642 f l r roleRow declRow).mpr own
    obtain ⟨t,ht,hit⟩ := (paired_head_k2_iff f l r declRow).mpr k2
    have hs := seat_tape_row633 seen
    rw [owner] at hs
    have eq : t = s := Option.some.inj (ht.symm.trans hs)
    subst t
    exact ⟨s,seen,who,owner,hit⟩

/-- Kernel-size control: use the actual authored sites and the same
inspector. The runtime separately replays those facts from the real
UTF-8 bytes through the inherited decoder and release. -/
def authoredFacts (f : Source2) : List RoleObservation × List (Nat × Site × Nat) :=
  let l := port f 0 (.record "n" (.cycle (SurfaceA1Goal570.returned f.recRow)))
  let r := port f 1 (.nominal "rose")
  (observe f (actualPairTape632 f l r), rootReturns [l,r])

theorem one_match_gap :
    authoredFacts singleMatch =
      ([⟨"Visit",[13],[]⟩,⟨"Guest",[],[]⟩],[]) := by decide

theorem separate_role_cycle :
    authoredFacts interRoleCycle =
      ([⟨"Visit",[13],[13]⟩,⟨"Guest",[14],[]⟩],[]) := by decide

theorem same_cycle_reordered :
    authoredFacts interRoleCycleSwapped =
      ([⟨"Guest",[13],[]⟩,⟨"Visit",[14],[14]⟩],[]) := by decide

theorem both_safe_contrast :
    authoredFacts bothSafe =
      ([⟨"Visit",[13],[]⟩,⟨"Guest",[14],[]⟩],[]) := by decide

theorem original_i127_bridge : ScopedWrittenAndPhysicalI127640 :=
  written_and_physical_i127_holds640

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125ScopeProbe642
