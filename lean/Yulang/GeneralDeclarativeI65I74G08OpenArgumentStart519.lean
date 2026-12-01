import Yulang.GeneralDeclarativeI65I74G08OldPointReceiptBoundary518
import Yulang.GeneralDeclarativeI65I74OriginalArgumentStart486

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open RetainedFull445 (FullProblem)
open PreparedDeclarations463 (CheckedTable HeadAddress OriginalHead PrecheckedHead readOriginalHead
  tableContains each_original_head_position_replays)
open ObservationAlternatives473 (Positions oldPosition readTermAt)
open CandidateTape485
open GeneralNominalCenteredHeadMatExpressions (Expr)
open Producer479 (Site)

/-- The actual authored head and all three demand coordinates are kept.
Only the lower coordinate is used as the existing structural site. -/
structure OriginalOpenStart519 {n : Nat} (p : FullProblem)
    (gd : CheckedTable p.old.state.core.current) (pos : Positions n)
    (visibleOrdinal argument : Nat) (location : Fin n) where
  ordinal : Nat
  head : OriginalHead p.old
  prepared : head.declaration ∈ gd.rows
  cell : OriginalRosterCell485 p visibleOrdinal (ordinal,head.declaration)
  address : head.location = ⟨visibleOrdinal,argument⟩
  arity : head.declaration.head.length = p.old.root.demand.arguments.length
  root : oldPosition pos location = .logical head.capture.lower
  term : Expr
  exactTerm : readTermAt p.old.state.core pos location = some term

def OriginalOpenStart519.site {n p gd pos i a j}
    (s : @OriginalOpenStart519 n p gd pos i a j) : Site p.old.state.core pos :=
  ⟨j,s.head.original,s.head.code,s.term,s.exactTerm⟩

def readOriginalOpenStart519 {n : Nat} (p : FullProblem) (gd : CheckedTable p.old.state.core.current)
    (pos : Positions n) (i a : Nat) (coord : Fin n) :
    Option (OriginalOpenStart519 p gd pos i a coord) :=
  match owned : rosterCell485 p i with
  | none => none
  | some (ord,d) => do
    let head ← readOriginalHead p.old ⟨i,a⟩
    if addr : head.location = ⟨i,a⟩ then
      if same : head.declaration = d then
        if ready : tableContains gd head.declaration = true then
          if arity : head.declaration.head.length = p.old.root.demand.arguments.length then
            if root : oldPosition pos coord = .logical head.capture.lower then
              match found : readTermAt p.old.state.core pos coord with
              | none => none
              | some term =>
                some ⟨ord,head,of_decide_eq_true ready,
                  same.symm ▸ (roster_cell_reads_exactly_its_two_original_slots485 ..).mp owned,
                  addr,arity,root,term,found⟩
            else none
          else none
        else none
      else none
    else none

theorem every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519
    {n p gd pos i a j} (s : @OriginalOpenStart519 n p gd pos i a j) :
    readOriginalOpenStart519 p gd pos i a j = some s := by
  have seat := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr s.cell
  have authored := each_original_head_position_replays s.head
  rw [s.address] at authored
  have ready : tableContains gd s.head.declaration = true := decide_eq_true s.prepared
  unfold readOriginalOpenStart519
  split
  · rename_i missing
    rw [seat] at missing
    cases missing
  · rename_i ord d read
    cases Option.some.inj (read.symm.trans seat)
    simp only [authored,bind,Option.bind,s.address,dite_true,ready,s.arity,s.root]
    split
    · rename_i absent
      rw [s.exactTerm] at absent
      cases absent
    · rename_i term termAt
      have same := Option.some.inj (termAt.symm.trans s.exactTerm)
      subst term
      cases s
      rfl

def forgetOldPointStart519 {n p gd pos i a j}
    (s : @OriginalArgumentStart486 n p gd pos i a j) : OriginalOpenStart519 p gd pos i a j :=
  ⟨s.ordinal,s.head.orig,s.head.stored,s.cell,s.address,s.exactArity,s.root,s.term,s.actualTerm⟩

def oldPointOfOpenStart519 {n p gd pos i a j}
    (s : @OriginalOpenStart519 n p gd pos i a j)
    (point : s.head.capture.lower = s.head.capture.center ∧ s.head.capture.center = s.head.capture.upper) :
    OriginalArgumentStart486 p gd pos i a j :=
  ⟨s.ordinal,⟨s.head,s.prepared,point⟩,s.cell,s.address,s.arity,s.root,s.term,s.exactTerm⟩

theorem the_open_site_is_definitionally_the_same_structural_site_on_an_old_point519
    {n p gd pos i a j} (s : @OriginalArgumentStart486 n p gd pos i a j) :
    (forgetOldPointStart519 s).site = s.site := rfl

theorem original_point_and_open_start_replay_are_exact_in_both_directions519
    {n p gd pos i a j} (s : @OriginalOpenStart519 n p gd pos i a j)
    (point : s.head.capture.lower = s.head.capture.center ∧ s.head.capture.center = s.head.capture.upper) :
    readOriginalArgumentStart486 p gd pos i a j = some (oldPointOfOpenStart519 s point) ∧
    readOriginalOpenStart519 p gd pos i a j = some s ∧
    forgetOldPointStart519 (oldPointOfOpenStart519 s point) = s :=
  ⟨independently_checked_arg_start_replays_at_exact_original_roster_and_demand_coordinate486 _,
   every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 s,rfl⟩

theorem a_successful_old_point_start_translates_to_the_same_actual_source_and_site519
    {n p gd pos i a j} (s : @OriginalArgumentStart486 n p gd pos i a j) :
    readOriginalOpenStart519 p gd pos i a j = some (forgetOldPointStart519 s) ∧
    (forgetOldPointStart519 s).site = s.site ∧
    oldPointOfOpenStart519 (forgetOldPointStart519 s) s.head.point = s :=
  ⟨every_independent_original_open_start_reads_back_without_changing_its_three_coordinates519 _,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
