import Yulang.GeneralDeclarativeI65I74SurfaceS3RawHandoff578
import Yulang.GeneralDeclarativeI65I74SurfaceS3Replay578

set_option maxHeartbeats 12000000
set_option maxRecDepth 18000

/-! Focused nondegenerate child-location example at the seed input.
This computes the original child request at the seed and exhibits the
open-record-tail restriction of the old G06 reader on this literal
nominal-variable use. It does not certify a C561 authored input. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.SeedChild578
open SurfaceA1Goal570.Positive Seed577 RawHandoff578
open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400)
open InputCoordinates475 (rawAt)
open RetainedFull445 (FullProblem)
open G06Scope498 (G06Location498 G06OriginalSite498 readG06OriginalLocation498)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeHead320 (Equation)

/-- Read the child slot at the physical receiver emission, not at a
coincidentally equal ordinary equation later in the raw queue. -/
def bareListChildSlot (receiver : Nat) : Option Equation → Option Nat
  | some ⟨left,.nominal ctor [.variable child]⟩ =>
    if left = receiver ∧ ctor = listKey then some child else none
  | _ => none

def seedStage : Stage := originalStage

def seedProblem : FullProblem := atWrittenRoot typedPrefix seedStage 5

def itemSlot : Nat := (bareListChildSlot 42 (rawAt seedProblem).equations[0]?).get (by rfl)

theorem item_slot_is_from_original_receiver :
    (rawAt seedProblem).equations[0]? = some (RootRow 10) ∧
    bareListChildSlot 42 (rawAt seedProblem).equations[0]? = some itemSlot ∧ itemSlot = 43 :=
  ⟨rfl,rfl,rfl⟩

private def unused : Capture := ⟨0,0,0⟩

/-- Only the actual binder has a source slot. Compound/outgoing
placement is unused for this bare-variable, output-free where. -/
def seedFrame : AuthoredBodyFrame393 seedProblem.old.state.core seedProblem.old.root :=
  ⟨2,a2,rfl,by
     have h : GeneralDeclarativeI65.visible seedProblem.old.state.core seedProblem.old.root = [a2] := rfl
     rw [h]
     exact List.mem_cons_self,
    ⟨fun _ _ => unused,fun _ _ => 0⟩,
    fun binder => if binder = key 6 then ⟨itemSlot,itemSlot,itemSlot⟩ else unused⟩

def seedLocation : G06Location498 := ⟨0,0,key 6,0,0⟩

theorem original_where_byte_and_binder_match_the_source_stage :
    seedStage.whereSeeds = [⟨2,6,⟨269,287⟩,2,key 6⟩] ∧
    seedFrame.decl.requirements = [⟨269,key 2,[.var (key 6)],[]⟩] :=
  ⟨rfl,rfl⟩

theorem emitted_child_keeps_the_physical_argument :
    ∃ child : GeneralDeclarativeI65.Request,
      (frameWhereKids400 seedFrame)[0]? = some child ∧
      child.occurrence = [10,0] ∧ child.demand.role = key 2 ∧
      child.demand.outputs = [] ∧ child.demand.arguments = [⟨43,43,43⟩] := by
  refine ⟨_,rfl,?_⟩
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem bare_nominal_variable_is_not_an_open_record_tail :
    G06Scope498.checkNormalizedWhereOpenUse498 (.app listKey [.var (key 6)]) (.var (key 6)) (key 6) =
      false := rfl

/-- The reader sees the correct visible and authored ordinals. It
still cannot attest this real, nonempty nominal-variable child as a
G06 open-tail occurrence. Do not turn the false into a missing read. -/
theorem real_nominal_child_is_outside_the_existing_g06_reader :
    CandidateTape485.rosterCell485 seedProblem 0 = some (2,a2) ∧
      readG06OriginalLocation498 seedProblem seedFrame seedLocation = none :=
  ⟨rfl,rfl⟩


/-- This scope gap is independent of the concrete numeric binder, the
candidate index, and the rest of the authored frame. -/
theorem unary_nominal_head_cannot_supply_g06 {p : FullProblem}
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root)
    (loc : G06Location498) (ctor binder : Nat)
    (head : f.decl.head[loc.headArgument]? = some (.app ctor [.var binder])) :
    readG06OriginalLocation498 p f loc = none := by
  cases got : readG06OriginalLocation498 p f loc with
  | none => rfl
  | some a =>
    have same := G06Scope498.exact_location_does_not_modify_the_given_authored_frame498 got
    have hi : a.headArgument = loc.headArgument := congrArg G06Location498.headArgument same.2
    have atHead := a.headAt
    rw [same.1,hi] at atHead
    have pat : a.headPattern = .app ctor [.var binder] :=
      Option.some.inj (atHead.symm.trans head)
    have opened := a.openAt
    rw [pat] at opened
    have verified := (G06Scope498.check_open_binder_exact498 a.binder _).mpr opened
    change false = true at verified
    contradiction

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.SeedChild578
