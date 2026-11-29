import Yulang.GeneralDeclarativeI65I74G09SiblingEpoch523

set_option maxHeartbeats 34000000
namespace Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
open RetainedFull445 (FullProblem)
open ResidualScope508

/-- Independent catalogue agreement on the actual source event at
each request. Wire encodings and candidate witnesses may differ.
No such agreement is assumed from an ambiguous result. -/
def CoherentSiblingEventCatalogue523 {p : FullProblem} (read : ReadActualEvents509 p) : Prop :=
  ∀ (q : I72.Request) (left right : Nat) (a b : ActualEventCell509 p q),
    read q left = some a → read q right = some b → a.1 = b.1

mutual
theorem independently_addressed_sibling_trees_have_the_same_physical_rows523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (agreement : CoherentSiblingEventCatalogue523 read)
    {q : I72.Request} {d e} (a : OriginalSelectedTree508 p q d) (b : OriginalSelectedTree508 p q e)
    (atA : OriginalTreeAddressed509 read a) (atB : OriginalTreeAddressed509 read b) :
    originalTreeRows509 a = originalTreeRows509 b := by
  cases a with
  | node x selA childrenA =>
    cases b with
    | node y selB childrenB =>
      obtain ⟨⟨i,hitA⟩,childrenAtA⟩ := atA
      obtain ⟨⟨j,hitB⟩,childrenAtB⟩ := atB
      have eq : x = y := agreement q i j ⟨x,selA⟩ ⟨y,selB⟩ hitA hitB
      subst y
      change originalEventRows509 x ++ originalForestRows509 childrenA =
        originalEventRows509 x ++ originalForestRows509 childrenB
      exact congrArg (originalEventRows509 x ++ ·)
        (independently_addressed_sibling_forests_have_the_same_physical_rows523
          agreement childrenA childrenB childrenAtA childrenAtB)

theorem independently_addressed_sibling_forests_have_the_same_physical_rows523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (agreement : CoherentSiblingEventCatalogue523 read)
    {qs : List I72.Request} {ds es} (a : OriginalSelectedForest508 p qs ds)
    (b : OriginalSelectedForest508 p qs es)
    (atA : OriginalForestAddressed509 read a) (atB : OriginalForestAddressed509 read b) :
    originalForestRows509 a = originalForestRows509 b := by
  cases a with
  | nil => cases b; rfl
  | cons firstA lastA =>
    cases b with
    | cons firstB lastB =>
      change originalTreeRows509 firstA ++ originalForestRows509 lastA =
        originalTreeRows509 firstB ++ originalForestRows509 lastB
      rw [independently_addressed_sibling_trees_have_the_same_physical_rows523 agreement firstA firstB atA.1 atB.1,
        independently_addressed_sibling_forests_have_the_same_physical_rows523 agreement lastA lastB atA.2 atB.2]
end

theorem all_original_sibling_wires_read_the_same_batch_under_independent_event_agreement523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (agreement : CoherentSiblingEventCatalogue523 read) {owner : I72.Request} {ownerSlot idx}
    {left right : List (RetainedEquation p.state.base)}
    (a : OriginalG09SiblingRows523 read owner ownerSlot idx left)
    (b : OriginalG09SiblingRows523 read owner ownerSlot idx right) : left = right := by
  obtain ⟨o,hitA,_,_,aForest,aAt,rfl⟩ := a
  obtain ⟨u,hitB,_,_,bForest,bAt,rfl⟩ := b
  have h : o = u := Option.some.inj (hitA.symm.trans hitB)
  subst u
  exact independently_addressed_sibling_forests_have_the_same_physical_rows523 agreement aForest bForest aAt bAt

theorem no_other_valid_wire_can_hide_a_novel_sibling_write_under_event_agreement523
    {p : FullProblem} {read : ReadActualEvents509 p}
    (agreement : CoherentSiblingEventCatalogue523 read) {owner : I72.Request} {ownerSlot idx}
    {a b : ForestCode509} {left right : List (RetainedEquation p.state.base)}
    (ha : readG09SiblingRows523 read owner ownerSlot idx a = some left)
    (hb : readG09SiblingRows523 read owner ownerSlot idx b = some right) :
    novelG09Rows523 p left = novelG09Rows523 p right := by
  exact congrArg (novelG09Rows523 p)
    (all_original_sibling_wires_read_the_same_batch_under_independent_event_agreement523 agreement
      (a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523 read _ _ _ _ _ ha)
      (a_read_g09_sibling_pass_has_all_other_literal_children_and_exact_original_rows523 read _ _ _ _ _ hb))


/-- A finite sufficient audit of an independent event catalogue. Passing
is not required by the language; multiple equivalent witnesses may
still agree on their actual event and need not be audited by this test. -/
def checkDistinctActualSiblingRequests523 {p : FullProblem} (table : List (PhysicalEvent509 p)) : Bool :=
  letI := requestEq509
  decide ((table.map Sigma.fst).Nodup)

theorem a_distinct_actual_sibling_request_table_agrees_on_its_events523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (pass : checkDistinctActualSiblingRequests523 table = true) :
    CoherentSiblingEventCatalogue523 (readOriginalEventTable509 table) := by
  letI := requestEq509
  have ids : (table.map Sigma.fst).Nodup := of_decide_eq_true pass
  intro q left right a b ha hb
  have ha' := (physical_event_table_replays_its_whole_same_request_and_no_other509 table q left a).mp ha
  have hb' := (physical_event_table_replays_its_whole_same_request_and_no_other509 table q right b).mp hb
  have la : (table.map Sigma.fst)[left]? = some q := by simp [List.getElem?_map,ha']
  have lb : (table.map Sigma.fst)[right]? = some q := by simp [List.getElem?_map,hb']
  have inside : left < (table.map Sigma.fst).length := (List.getElem?_eq_some_iff.mp la).choose
  have index := ids.eq_of_getElem?_eq inside (la.trans lb.symm)
  subst right
  exact congrArg (fun x : ActualEventCell509 p q => x.1)
    (Option.some.inj (ha.symm.trans hb))

theorem a_checked_physical_catalogue_does_not_let_wire_choice_change_finalization523
    {p : FullProblem} (table : List (PhysicalEvent509 p))
    (pass : checkDistinctActualSiblingRequests523 table = true)
    {owner : I72.Request} {ownerSlot idx} {a b : ForestCode509}
    {left right : List (RetainedEquation p.state.base)}
    (ha : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot idx a = some left)
    (hb : readG09SiblingRows523 (readOriginalEventTable509 table) owner ownerSlot idx b = some right)
    (atFileEnd : Bool) :
    g09EpochFromRetainedRows523 p atFileEnd left = g09EpochFromRetainedRows523 p atFileEnd right := by
  unfold g09EpochFromRetainedRows523
  rw [no_other_valid_wire_can_hide_a_novel_sibling_write_under_event_agreement523
    (a_distinct_actual_sibling_request_table_agrees_on_its_events523 table pass) ha hb]

end Yulang.GeneralDeclarativeI65.I72.MergedAmbiguity522
