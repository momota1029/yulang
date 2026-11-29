import Yulang.GeneralDeclarativeI65I74G07SplitActualSlots517

set_option maxHeartbeats 16000000
namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open RetainedFull445 (FullProblem)

/-- The two columns are indexed independently by the same original full
request and slot. A missing column is not supplied from another slot. -/
def physicalTableAt517 {α : I72.Request → Type} (rows : List (Sigma α))
    (q : I72.Request) (i : Nat) : Option (α q) :=
  letI := requestEq509
  match rows[i]? with
  | none => none
  | some ⟨old,data⟩ => if yes : old = q then some (yes ▸ data) else none

theorem physical_table_reads_just_that_original_full_request_and_slot517
    {α : I72.Request → Type} (rows : List (Sigma α)) (q : I72.Request)
    (i : Nat) (data : α q) :
    physicalTableAt517 rows q i = some data ↔ rows[i]? = some ⟨q,data⟩ := by
  letI := requestEq509
  cases read : rows[i]? with
  | none => simp [physicalTableAt517,read]
  | some row =>
    obtain ⟨q₀,data₀⟩ := row
    by_cases same : q₀ = q
    · subst q₀
      simp [physicalTableAt517,read]
    · constructor
      · intro impossible
        simp [physicalTableAt517,read,same] at impossible
      · intro other
        exact False.elim (same (congrArg Sigma.fst (Option.some.inj other)))

abbrev HeadColumn517 (p : FullProblem) := List (Sigma (OriginalHeadHeader517 p))
abbrev BodyColumn517 := List (Sigma (fun _ : I72.Request => List Nat))

def makeSplitInputs517 {p : FullProblem} (left : HeadColumn517 p) (right : BodyColumn517) :
    SeparateOriginalInputs517 p :=
  ⟨physicalTableAt517 left,physicalTableAt517 right⟩

theorem two_columns_must_share_the_full_request_and_physical_address517
    {p : FullProblem} (left : HeadColumn517 p) (right : BodyColumn517)
    (q : I72.Request) (i : Nat) (e : ActualEventCell509 p q) :
    readFromSeparateInputs517 (makeSplitInputs517 left right) q i = some e ↔
      ∃ h : OriginalHeadHeader517 p q, ∃ words : List Nat,
        left[i]? = some ⟨q,h⟩ ∧ right[i]? = some ⟨q,words⟩ ∧ loadSplitCell517 h words = some e := by
  constructor
  · intro yes
    obtain ⟨h,hread,rest⟩ := Option.bind_eq_some_iff.mp yes
    obtain ⟨w,wread,done⟩ := Option.bind_eq_some_iff.mp rest
    exact ⟨h,w,(physical_table_reads_just_that_original_full_request_and_slot517 ..).mp hread,
      (physical_table_reads_just_that_original_full_request_and_slot517 ..).mp wread,done⟩
  · rintro ⟨h,w,atHead,atBody,run⟩
    have hr := (physical_table_reads_just_that_original_full_request_and_slot517 ..).mpr atHead
    have br := (physical_table_reads_just_that_original_full_request_and_slot517 ..).mpr atBody
    simp [readFromSeparateInputs517,makeSplitInputs517,hr,br,run]

def columnsOfPhysicalCells517 {p : FullProblem} (rows : List (PhysicalEvent509 p)) :
    HeadColumn517 p × BodyColumn517 :=
  (rows.map (fun row => ⟨row.1,cellHeader517 row.2⟩),
   rows.map (fun row => ⟨row.1,bodyWordsOf517 row.2.1.frame⟩))

theorem finite_columns_replay_each_given_cell_without_any_computed_output_in_the_columns517
    {p : FullProblem} (rows : List (PhysicalEvent509 p)) (i : Nat) (row : PhysicalEvent509 p)
    (hit : rows[i]? = some row) :
    readFromSeparateInputs517 (makeSplitInputs517 (columnsOfPhysicalCells517 rows).1
      (columnsOfPhysicalCells517 rows).2) row.1 i = some (restoredPhysicalCell517 row.2) := by
  apply (two_columns_must_share_the_full_request_and_physical_address517 ..).mpr
  refine ⟨cellHeader517 row.2,bodyWordsOf517 row.2.1.frame,?_,?_,?_⟩
  · simp [columnsOfPhysicalCells517,List.getElem?_map,hit]
  · simp [columnsOfPhysicalCells517,List.getElem?_map,hit]
  · exact separate_original_head_and_words_replay_exactly_the_normalized_original_cell517 row.2

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
