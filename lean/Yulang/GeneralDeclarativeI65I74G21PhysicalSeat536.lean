import Yulang.GeneralDeclarativeI65I74G21WholeProjection536
import Yulang.GeneralDeclarativeI65I74OriginalRoster485

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open GeneralDeclarations (Declaration)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.RetainedFull445 (FullProblem)
open GeneralDeclarativeI65.I72.CandidateTape485

structure ProjectionSeatWire536 where
  visibleIndex : Nat
  rawIndex : Nat
  inputs : List InputKindCell

structure ProjectedSeat536 where
  visibleIndex : Nat
  rawIndex : Nat
  declaration : Declaration
  queries : List Expr

/-- Reuse the actual original state/request (not a re-keyed shadow copy). -/
def readProjectedSeat536 (p : FullProblem) (index : Nat)
    (w : ProjectionSeatWire536) : Option ProjectedSeat536 := do
  let (raw,d) ← rosterCell485 p index
  if w.visibleIndex = index ∧ w.rawIndex = raw then
    let out ← projectAllAuthoredInputs536 p.old.state.core p.old.root index w.inputs
    pure ⟨index,raw,d,out⟩
  else none

def ExactProjectedSeat536 (p : FullProblem) (index : Nat)
    (w : ProjectionSeatWire536) (out : ProjectedSeat536) : Prop :=
  out.visibleIndex = index ∧ w.visibleIndex = index ∧ w.rawIndex = out.rawIndex ∧
  OriginalRosterCell485 p index (out.rawIndex,out.declaration) ∧
  checkCandidateKindTape p.old.state.core p.old.root index w.inputs = true ∧
  All₂ (fun c e => AuthoredFlatProjection p.old.state.core p.old.root
    (c.wire index) c.kinds e) w.inputs out.queries

theorem projected_seat_reflects_the_two_actual_roster_coordinates536
    {p i w out} :
    readProjectedSeat536 p i w = some out ↔ ExactProjectedSeat536 p i w out := by
  constructor
  · intro h
    unfold readProjectedSeat536 at h
    cases owned : rosterCell485 p i with
    | none => simp [owned] at h
    | some cell =>
      rcases cell with ⟨raw,d⟩
      by_cases right : w.visibleIndex = i ∧ w.rawIndex = raw
      · cases projected : projectAllAuthoredInputs536 p.old.state.core p.old.root i w.inputs with
        | none => simp [owned,right,projected] at h
        | some ops =>
          have eq : (⟨i,raw,d,ops⟩ : ProjectedSeat536) = out :=
            Option.some.inj (by simpa [owned,right,projected] using h)
          subst out
          obtain ⟨kind,every⟩ :=
            project_all_inputs_exactly_retains_their_original_authorities536.mp projected
          exact ⟨rfl,right.1,right.2,
            (roster_cell_reads_exactly_its_two_original_slots485 ..).mp owned,kind,every⟩
      · simp [owned,right] at h
  · rcases out with ⟨vis,raw,d,ops⟩
    rintro ⟨here,addr,atRaw,owned,kind,every⟩
    change vis = i at here
    subst vis
    have read := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr owned
    have body := project_all_inputs_exactly_retains_their_original_authorities536.mpr ⟨kind,every⟩
    simp [readProjectedSeat536,read,addr,atRaw,body]

theorem read_projection_at_one_seat_cannot_be_reused_at_another536
    {p i w out} (read : readProjectedSeat536 p i w = some out)
    {j : Nat} (different : j ≠ i) :
    readProjectedSeat536 p j w = none := by
  have left := (projected_seat_reflects_the_two_actual_roster_coordinates536.mp read).2.1
  cases rhs : readProjectedSeat536 p j w with
  | none => rfl
  | some a =>
    have right := (projected_seat_reflects_the_two_actual_roster_coordinates536.mp rhs).2.1
    exact False.elim (different (right.symm.trans left))

theorem positive_seat_reconstructs_its_exact_original_child_and_demand536
    {p i w out} (read : readProjectedSeat536 p i w = some out)
    (j : Nat) {e : Expr} (atOutput : out.queries[j]? = some e) :
    ∃ (c : InputKindCell) (a : OriginalKindInput p.old.state.core p.old.root (c.wire i)),
      w.inputs[j]? = some c ∧ c.ordinal = j ∧ a.decl = out.declaration ∧
      out.declaration.head[j]? = some a.written ∧
      p.old.root.demand.arguments[j]? = some a.input ∧
      a.left.slot = a.input.lower ∧ a.right.slot = a.input.upper ∧
      a.left.issuer = p.old.root.occurrence ∧ a.right.issuer = p.old.root.occurrence := by
  obtain ⟨_,_,_,owned,kind,every⟩ :=
    projected_seat_reflects_the_two_actual_roster_coordinates536.mp read
  have compiled := project_all_inputs_exactly_retains_their_original_authorities536.mpr ⟨kind,every⟩
  obtain ⟨c,src,ordinal,⟨a,_,_,_,_,_,_,_⟩⟩ :=
    each_projected_input_is_at_its_own_argument_position536 compiled j atOutput
  have found : (visible485 p)[i]? = some a.decl := a.candidateAt
  have matchDecl : a.decl = out.declaration := Option.some.inj (found.symm.trans owned.1)
  have ab : (c.wire i).argumentOrdinal = j := ordinal
  refine ⟨c,a,src,ordinal,matchDecl,?_,?_,a.lowerSlot,a.upperSlot,a.lowerIssuer,a.upperIssuer⟩
  · simpa only [matchDecl,ab] using a.headAt
  · simpa only [ab] using a.requestAt

end Yulang.G21OriginalKind535
