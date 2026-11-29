import Yulang.GeneralDeclarativeI65I74G08OpenAuthorityMeaning519
import Yulang.GeneralDeclarativeI65I74G08PlainOnlyStructuralGate518

set_option maxHeartbeats 24000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517
open CandidateTape485
open GeneralDeclarationPatterns (Pattern)
open WrittenPattern460 (Address)
open WrittenPattern460.PhysicalOrigin (Pose)
open AuthoredInspectQuery456 (compileQuery compile_query_exact)
open LiteralVisits473 (ReadStep StepWire)
open Producer479 (Site Hop Trail)

theorem every_physically_written_child_of_a_plain_tag_group_is_just_a_binder519
    (tag : Nat) (tree : PlainTagTree517) {a : Address} {poses : List Pose} {child : Pattern}
    (written : WrittenPattern460.PhysicalOrigin.Origin (authoredPlainTagTree517 tag tree) a poses child) :
    ∃ n, child = .var n := by
  induction tree generalizing a poses child with
  | binder n =>
    cases written
    exact ⟨n,rfl⟩
  | merge lhs rhs left right =>
    cases written with
    | left _ fromLeft => exact left fromLeft
    | right _ fromRight => exact right fromRight

theorem a_plain_tag_group_has_no_literal_step_that_can_inspect_one_of_its_binders519
    {s : GeneralDeclarativeI65.State} (tag : Nat) (tree : PlainTagTree517)
    (query raw : GeneralNominalCenteredHeadMatExpressions.Expr) (w : StepWire) :
    ¬ Nonempty (ReadStep s w (authoredPlainTagTree517 tag tree) query raw) := by
  rintro ⟨step⟩
  obtain ⟨name,only⟩ := every_physically_written_child_of_a_plain_tag_group_is_just_a_binder519
    tag tree step.writtenFrom
  have found := (compile_query_exact ..).mpr step.exactCompile
  rw [only] at found
  have binderTerm : GeneralNominalCenteredHeadMatExpressions.Expr.variable name = step.childQuery := Option.some.inj found
  have impossible := step.childInspected
  rw [←binderTerm] at impossible
  cases impossible

theorem an_original_whole_plain_site_has_no_proper_legacy_structural_hop519
    {n s pos} (start : @Site n s pos) (tag : Nat) (tree : PlainTagTree517)
    (written : start.pattern = authoredPlainTagTree517 tag tree) :
    finiteExistingHops486 start = [] := by
  cases run : finiteExistingHops486 start with
  | nil => rfl
  | cons one rest =>
    have m : one ∈ finiteExistingHops486 start := by rw [run]; exact List.mem_cons_self
    obtain ⟨move⟩ := finite_hops_are_exact_existing_written_visits486.mp m
    have exact : Nonempty (ReadStep s one.1 (authoredPlainTagTree517 tag tree) start.query start.term) :=
      ⟨written ▸ move.typed⟩
    exact False.elim (a_plain_tag_group_has_no_literal_step_that_can_inspect_one_of_its_binders519
      tag tree start.query start.term one.1 exact)

theorem an_original_whole_plain_site_cannot_invent_a_required_signed_path_into_a_union_arm519
    {n s pos} (start : @Site n s pos) (tag : Nat) (tree : PlainTagTree517)
    (written : start.pattern = authoredPlainTagTree517 tag tree)
    (rel : List (Fin n × Fin n)) (arg : Nat) (Allowed : CandidateVisitKey485 n → Prop)
    (key : CandidateVisitKey485 n) : ¬ IndependentScopedVisit487 rel arg start Allowed key := by
  rintro ⟨⟨moves,points,last,bit⟩,trail,nonempty,_,_⟩
  cases trail with
  | stop => exact nonempty rfl
  | step hop _ _ _ =>
    have each := finite_hops_are_exact_existing_written_visits486.mpr ⟨hop⟩
    rw [an_original_whole_plain_site_has_no_proper_legacy_structural_hop519 start tag tree written] at each
    cases each

theorem a_whole_plain_candidate_has_no_proper_signed_return_at_any_of_its_original_arguments519
    {p : RetainedFull445.FullProblem} {n : Nat}
    (gd : PreparedDeclarations463.CheckedTable p.old.state.core.current)
    (pos : ObservationAlternatives473.Positions n) (rel : List (Fin n × Fin n)) (coords : List (Fin n))
    (Allowed : Nat → CandidateVisitKey485 n → Prop)
    (i ord : Nat) (d : GeneralDeclarations.Declaration) (source : OriginalRosterCell485 p i (ord,d))
    (every : ∀ (j : Nat) (pat : Pattern), d.head[j]? = some pat →
      ∃ tag tree, pat = authoredPlainTagTree517 tag tree) :
    ¬ IndependentOpenReturn519 p gd pos rel coords Allowed i := by
  rintro ⟨o,decl,declared,k,⟨arg,whereAt,_,origin,visited⟩,_⟩
  have earlier := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr source
  have here := (roster_cell_reads_exactly_its_two_original_slots485 ..).mpr origin.cell
  have same : origin.head.declaration = d := congrArg Prod.snd (Option.some.inj (here.symm.trans earlier))
  have atArg := origin.head.actualHead
  rw [origin.address,same] at atArg
  obtain ⟨tag,tree,written⟩ := every (0+arg) _ atArg
  exact an_original_whole_plain_site_cannot_invent_a_required_signed_path_into_a_union_arm519
    origin.site tag tree written rel (0+arg) (Allowed o) k visited

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
