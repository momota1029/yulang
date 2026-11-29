import Yulang.GeneralDeclarativeI65I74G08ActualWholeRows517
import Yulang.GeneralDeclarativeI65I74G07SplitSourceBoundary517

set_option maxHeartbeats 19000000
namespace Yulang.GeneralDeclarativeI65.I72.WholeMerge517

open GeneralDeclarationPatterns (Pattern)
open GeneralDeclarations (Declaration)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralDeclarativePriority321 (RootRecurs)
open RetainedFull445 (FullProblem)
open ResidualScope508 (G07OriginalSplitSourceProducer517 G07Goal515
  closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517)
open OpenTail414 (checkRawDemandCycle496 check_raw_demand_cycle_exact496)

abbrev WholeCaptureWord517 := Nat × Nat × Nat
def literalWholeCaptureWord517 (c : Capture) : WholeCaptureWord517 :=
  (c.lower,c.center,c.upper)

structure PlainMergeReadWire517 where
  rawDeclaration : Nat
  rows : WholeTagRowWire517
  claimed : List (Nat × WholeCaptureWord517)

def writtenCopies517 (tree : PlainTagTree517) (whole : Capture) : List (Nat × WholeCaptureWord517) :=
  (capturesOfWholePlainTagTree517 tree whole).map fun e => (e.1,literalWholeCaptureWord517 e.2)

structure ExactPlainWholeRead517 (s : I72.State) (q : I72.Request)
    (tag : Nat) (w : PlainMergeReadWire517) where
  place : PhysicalTaggedWhole517 s q w.rows tag
  declared : Declaration
  atDecl : (authoredRegistry s.core.current).declarations[w.rawDeclaration]? = some declared
  role : declared.role = q.demand.role
  tree : PlainTagTree517
  actualGroup : declared.head[w.rows.argument]? = some (authoredPlainTagTree517 tag tree)
  merged : 2 ≤ tree.binders.length
  literalCaptures : w.claimed = writtenCopies517 tree place.payload
  safe : ¬ RootRecurs s.core.current.ordinary q.demand

def readExactPlainWhole517 (s : I72.State) (q : I72.Request) (tag : Nat) (w : PlainMergeReadWire517) :
    Option (ExactPlainWholeRead517 s q tag w) := do
  if safe : checkRawDemandCycle496 s.core.current.ordinary q.demand = false then
    let place ← readPhysicalTaggedWhole517 s q w.rows tag
    let ⟨d,atD⟩ ← originalListCell517 (authoredRegistry s.core.current).declarations w.rawDeclaration
    if role : d.role = q.demand.role then
      let ⟨p,atP⟩ ← originalListCell517 d.head w.rows.argument
      if present : (readPlainTagTree517 tag p).isSome then
        let tree := (readPlainTagTree517 tag p).get present
        if exact : 2 ≤ tree.binders.length ∧ w.claimed = writtenCopies517 tree place.payload then
          let yes := any_read_plain_group_is_the_exact_written_plain_same_tag_pattern517 tag (Option.some_get present).symm
          some ⟨place,d,atD,role,tree,atP.trans (congrArg some yes),exact.1,exact.2,
            fun cycle => Bool.noConfusion (safe.symm.trans ((check_raw_demand_cycle_exact496 ..).mpr cycle))⟩
        else none
      else none
    else none
  else none

theorem exact_plain_group_and_actual_whole_rows_replay_at_their_original_position517
    {s q tag w} (a : ExactPlainWholeRead517 s q tag w) :
    readExactPlainWhole517 s q tag w = some a := by
  rcases a with ⟨place,decl,atDecl,role,tree,atGroup,merged,claims,safe⟩
  have noRaw : checkRawDemandCycle496 s.core.current.ordinary q.demand = false := by
    apply Bool.eq_false_iff.mpr
    exact fun h => safe ((check_raw_demand_cycle_exact496 ..).mp h)
  have pSeen := reading_a_plain_group_returns_its_original_tag_bracketing_and_all_binders517 tag tree
  have isSome : (readPlainTagTree517 tag (authoredPlainTagTree517 tag tree)).isSome = true := by simp [pSeen]
  have getSeen : (readPlainTagTree517 tag (authoredPlainTagTree517 tag tree)).get isSome = tree :=
    Option.some.inj ((Option.some_get isSome).trans pSeen)
  simp [readExactPlainWhole517,noRaw,replay_reads_back_the_entire_independent_literal_merge_site517 place,
    original_list_cell_reifies_its_exact_position517 _ _ _ atDecl,role,
    original_list_cell_reifies_its_exact_position517 _ _ _ atGroup,
    isSome,getSeen,merged,claims]


def checkWholePlain517 (s : I72.State) (q : I72.Request) (tag : Nat) (wire : PlainMergeReadWire517) : Bool :=
  (readExactPlainWhole517 s q tag wire).isSome

theorem checker_validates_exact_plain_group_and_same_whole_capture_iff517
    (s : I72.State) (q : I72.Request) (tag : Nat) (wire : PlainMergeReadWire517) :
    checkWholePlain517 s q tag wire = true ↔ Nonempty (ExactPlainWholeRead517 s q tag wire) := by
  constructor
  · intro yes
    obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp yes
    exact ⟨a⟩
  · rintro ⟨a⟩
    simp [checkWholePlain517,exact_plain_group_and_actual_whole_rows_replay_at_their_original_position517 a]

theorem exact_plain_whole_capture_rejects_a_raw_root_cycle_before_reading_any_merge517
    {s : I72.State} {q : I72.Request} (tag : Nat) (wire : PlainMergeReadWire517)
    (cycle : RootRecurs s.core.current.ordinary q.demand) :
    checkWholePlain517 s q tag wire = false := by
  have raw := (check_raw_demand_cycle_exact496 ..).mpr cycle
  simp [checkWholePlain517,readExactPlainWhole517,raw]

theorem any_accepted_plain_group_has_one_and_the_same_original_whole_slot_at_each_occurrence517
    {s q tag wire} (ran : checkWholePlain517 s q tag wire = true) :
    ∃ a : ExactPlainWholeRead517 s q tag wire, ∀ (i n : Nat) (code : WholeCaptureWord517),
      wire.claimed[i]? = some (n,code) ↔
        a.tree.binders[i]? = some n ∧ code = literalWholeCaptureWord517 a.place.payload := by
  obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp ran
  refine ⟨a,fun i n code => ?_⟩
  rw [a.literalCaptures]
  unfold writtenCopies517 capturesOfWholePlainTagTree517
  rw [List.map_map,List.getElem?_map]
  cases h : a.tree.binders[i]? with
  | none => simp
  | some k => simp [eq_comm]

/-- Local capture does not assume G07. This explicit assumption is used
only if composing it with existence of the preceding checker. -/
theorem retain_previous_G07_as_an_explicit_premise_when_composing_G08_readback517
    (source : G07OriginalSplitSourceProducer517)
    {s q tag wire} (ran : checkWholePlain517 s q tag wire = true) :
    G07Goal515 ∧ Nonempty (ExactPlainWholeRead517 s q tag wire) := by
  obtain ⟨a,_⟩ := Option.isSome_iff_exists.mp ran
  exact ⟨closing_the_original_split_source_producer_closes_the_unchanged_frozen_G07_goal517 source,⟨a⟩⟩

end Yulang.GeneralDeclarativeI65.I72.WholeMerge517
