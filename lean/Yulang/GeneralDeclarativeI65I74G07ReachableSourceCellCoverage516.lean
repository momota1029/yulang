import Yulang.GeneralDeclarativeI65I74G07AcceptedPostwriteRowsAnchor516
import Yulang.GeneralDeclarativeI65I74G07FiniteFramePostFitIdentity516

set_option maxHeartbeats 18000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)
open SourceSupport502 (OriginalRequest502 SourceLedger502 SourceSupply507)

mutual
theorem the_original_selected_tree_visits_only_the_root_and_actual_where_requests516
    {p q d} (t : OriginalSelectedTree508 p q d)
    (original : OriginalRequest502 p.old.state p.old.root q) :
    ∀ row ∈ originalEventPreorder509 t, OriginalRequest502 p.old.state p.old.root row.1 := by
  cases t with
  | node e selected kids =>
    intro row hit
    rcases List.mem_cons.mp hit with rfl|later
    · exact original
    · exact the_actual_where_forest_visits_only_original_requests516 kids
        (fun child written => .whereChild original e.frame written) row later

theorem the_actual_where_forest_visits_only_original_requests516
    {p qs ds} (f : OriginalSelectedForest508 p qs ds)
    (all : ∀ child ∈ qs, OriginalRequest502 p.old.state p.old.root child) :
    ∀ row ∈ originalForestEventPreorder509 f, OriginalRequest502 p.old.state p.old.root row.1 := by
  cases f with
  | nil => intro row hit; exact False.elim (List.not_mem_nil hit)
  | cons first tail =>
    intro row hit
    rcases List.mem_append.mp hit with l|r
    · exact the_original_selected_tree_visits_only_the_root_and_actual_where_requests516 first
        (all _ List.mem_cons_self) row l
    · exact the_actual_where_forest_visits_only_original_requests516 tail
        (fun child h => all child (List.mem_cons_of_mem _ h)) row r
end

def SourceCellReadAtAnOriginalSlot516 {p : FullProblem} (read : ReadActualEvents509 p)
    (row : PhysicalEvent509 p) : Prop :=
  ∃ slot, read row.1 slot = some row.2

mutual
theorem addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516
    {p q d} (read : ReadActualEvents509 p) (t : OriginalSelectedTree508 p q d) :
    OriginalTreeAddressed509 read t ↔
      ∀ row ∈ originalEventPreorder509 t, SourceCellReadAtAnOriginalSlot516 read row := by
  cases t with
  | node e selected kids =>
    constructor
    · rintro ⟨head,rest⟩ row hit
      rcases List.mem_cons.mp hit with rfl|later
      · exact head
      · exact (addressed_forest_iff_every_original_cell_can_be_read_at_some_slot516 read kids).mp rest row later
    · intro all
      exact ⟨all _ List.mem_cons_self,
        (addressed_forest_iff_every_original_cell_can_be_read_at_some_slot516 read kids).mpr
          (fun row hit => all row (List.mem_cons_of_mem _ hit))⟩

theorem addressed_forest_iff_every_original_cell_can_be_read_at_some_slot516
    {p qs ds} (read : ReadActualEvents509 p) (f : OriginalSelectedForest508 p qs ds) :
    OriginalForestAddressed509 read f ↔
      ∀ row ∈ originalForestEventPreorder509 f, SourceCellReadAtAnOriginalSlot516 read row := by
  cases f with
  | nil =>
    exact ⟨fun _ _ hit => False.elim (List.not_mem_nil hit), fun _ => True.intro⟩
  | cons head tail =>
    constructor
    · rintro ⟨h,t⟩ row hit
      rcases List.mem_append.mp hit with first|later
      · exact (addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 read head).mp h row first
      · exact (addressed_forest_iff_every_original_cell_can_be_read_at_some_slot516 read tail).mp t row later
    · intro all
      exact ⟨(addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 read head).mpr
          (fun row hit => all row (List.mem_append_left _ hit)),
        (addressed_forest_iff_every_original_cell_can_be_read_at_some_slot516 read tail).mpr
          (fun row hit => all row (List.mem_append_right _ hit))⟩
end

theorem unchanged_selected_wire_exists_iff_at_least_one_exact_original_anchor_has_its_cells516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (k : G07Key508) (lo hi : EndpointShape508) (uKey : G07UseKey508) (r : Checker408.Result) :
    (∃ w, checkPostwriteFlat516 s read (.inr (.selected k lo hi uKey r)) (.inr w) = true) ↔
    ∃ a : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      ∀ row ∈ originalEventPreorder509 a.tree, SourceCellReadAtAnOriginalSlot516 read row := by
  constructor
  · rintro ⟨w,run⟩
    have get : (proposeFlatWrites509 s read k lo hi uKey r w).isSome = true := by
      cases raw : rawRootBit508 p
      · simpa [checkPostwriteFlat516,raw] using run
      · simp [checkPostwriteFlat516,raw] at run
    obtain ⟨rows,ok⟩ := Option.isSome_iff_exists.mp get
    obtain ⟨a,atTree,_,_⟩ :=
      successful_proposal_returns_the_very_rows_of_an_addressed_exact_original_anchor516 s read k lo hi uKey r w rows ok
    exact ⟨a,(addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 read a.tree).mp atTree⟩
  · rintro ⟨a,readAll⟩
    exact any_addressed_exact_report_anchor_is_sufficient_for_an_unchanged_wire516 s read k lo hi uKey r a
      ((addressed_tree_iff_every_original_cell_can_be_read_at_some_slot516 read a.tree).mpr readAll)

/-- Sufficiency for the fixed goal: a representative from the same exact
source report. This is not a requirement to enumerate all actual proof terms. -/
def CoversFiniteOriginalAnchors516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p) : Prop :=
  ∀ k lo hi uKey r, ExactResidualReport508 p s (.selected k lo hi uKey r) →
    ∃ a : OriginalSelectedWriteAnchor515 s k lo hi uKey r,
      ∀ row ∈ originalEventPreorder509 (restoreFiniteOriginalReportAnchor516 a).tree,
        OriginalRequest502 p.old.state p.old.root row.1 →
        SourceCellReadAtAnOriginalSlot516 read row

theorem coverage_of_one_finite_original_anchor_per_report_suffices516
    {p : FullProblem} (s : SourceLedger502 p) (read : ReadActualEvents509 p)
    (actual : CoversFiniteOriginalAnchors516 s read) :
    CoversOriginalSelectedReports516 s read := by
  intro k lo hi uKey r before
  obtain ⟨a,bySlot⟩ := actual k lo hi uKey r before
  let finite := restoreFiniteOriginalReportAnchor516 a
  have all : ∀ row ∈ originalEventPreorder509 finite.tree, SourceCellReadAtAnOriginalSlot516 read row :=
    fun row hit => bySlot row hit
      (the_original_selected_tree_visits_only_the_root_and_actual_where_requests516 finite.tree .root row hit)
  have accepted := (unchanged_selected_wire_exists_iff_at_least_one_exact_original_anchor_has_its_cells516 ..).mpr
    ⟨finite,all⟩
  exact (selected_postwrite_wire_checks_exactly_the_prewrite_addressed_proposals516 ..).mp accepted

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
