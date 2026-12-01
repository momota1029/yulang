import Yulang.GeneralDeclarativeI65I74G09FiniteGroupedInput522
import Yulang.GeneralDeclarativeI65I74G08FixedGuardedBoundary521

set_option maxHeartbeats 47000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open SourceSupport502 (SourceLedger502)
open WholeMerge517
open GeneralDeclarativeI65 (AuthoredBodyFrame393 RigidCandidateMiss PendingCandidate)
open GeneralDeclarationPatterns (Pattern normalize)

private theorem g09GroupAtTapeIndex522
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis start reports} (t : OrderedFrozenGroups521 s f vis start reports)
    (j : Nat) {r : FrozenGroupReport521} (read : reports[j]? = some r) :
    Nonempty (G08GroupAtFrame521 s f vis (start+j) r) := by
  induction t generalizing j with
  | nil => simp at read
  | @cons i first rest here tail ih =>
    cases j with
    | zero =>
      have same : first = r := by simpa using read
      subst r
      exact ⟨here⟩
    | succ j =>
      rw [show i+j.succ = i+1+j by omega]
      exact ih j (by simpa using read)

private theorem plain_sources_are_not_bare_applications522 (tag : Nat) (tree : PlainTagTree517)
    (ctor : Nat) (params : List Pattern) :
    authoredPlainTagTree517 tag tree ≠ .app ctor params := by
  cases tree <;> intro no <;> cases no

private theorem an_actual_group_does_not_have_a_bare_written_application_at_the_same_slot522
    {p : FullProblem} {s : SourceLedger502 p} {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    {vis i r} (a : G08GroupAtFrame521 s f vis i r) (ctor : Nat) (params : List Pattern) :
    f.decl.head[i]? ≠ some (.app ctor params) := by
  intro app
  cases a with
  | plain v arg j same =>
    rw [same.2.1,←arg,j.headAt] at app
    exact plain_sources_are_not_bare_applications522 _ _ ctor params (Option.some.inj app)
  | nominal v arg j same =>
    rw [same.2.1,←arg,j.headAt] at app
    have written := Option.some.inj app
    have bad := j.normalized
    rw [written] at bad
    simp [normalize] at bad

/-- A genuine grouped head cannot be demoted to either old bare
application lane. This discrimination is syntactic and independent
of any model, body checker, or output. -/
theorem the_same_grouped_candidate_cannot_be_a_bare_rigid_miss_or_a_bare_waiting_application522
    {p : FullProblem} {s : SourceLedger502 p} {vis raw d} (g : GroupedG09Match522 s vis raw d) :
    (¬ Nonempty (RigidCandidateMiss p.old.state.core p.old.root d)) ∧
    (¬ Nonempty (PendingCandidate p.old.state.core p.old.root d)) := by
  have disjoint (i : Nat) (ctor : Nat) (ps : List Pattern) (atSlot : i < p.old.root.demand.arguments.length)
      (read : d.head[i]? = some (.app ctor ps)) : False := by
    have within : i < g.reports.length := g.actualCount.symm ▸ atSlot
    obtain ⟨a⟩ := g09GroupAtTapeIndex522 g.tape i (List.getElem?_eq_getElem within)
    have seen : g.frame.decl.head[i]? = some (.app ctor ps) := g.original.2.symm ▸ read
    exact an_actual_group_does_not_have_a_bare_written_application_at_the_same_slot522
      ((Nat.zero_add i) ▸ a) ctor ps seen
  constructor
  · rintro ⟨m⟩
    exact disjoint m.index m.name m.written (List.getElem?_eq_some_iff.mp m.exactInput).1 m.exactHead
  · rintro ⟨w⟩
    obtain ⟨ctor,ps,head⟩ := w.written
    exact disjoint w.index ctor ps (List.getElem?_eq_some_iff.mp w.input).1 (head ▸ w.source)

theorem no_guarded_negative_is_supported_at_the_same_actual_grouped_candidate_in_any_old_fit522
    {p : FullProblem} {s : SourceLedger502 p} {vis raw d} (g : GroupedG09Match522 s vis raw d)
    (m : I72.Model) (fit : Fits p.old.state m) : ¬ Nonempty (GuardedOuterRival520 s vis raw d) := by
  rintro ⟨negative⟩
  have arg := (List.getElem?_eq_some_iff.mp negative.outer.exactArg).1
  exact none_of_the_positions_in_the_original_complete_frozen_tape_can_also_hold_a_guarded_negative521
    g.tape g.actualCount negative.sameSlot.1 (negative.sameSlot.2.trans g.original.1.symm) arg m fit negative.guarded

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
