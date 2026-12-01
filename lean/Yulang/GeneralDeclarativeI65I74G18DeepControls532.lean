import Yulang.GeneralDeclarativeI65I74G18DeepFixture532

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 14000
set_option maxHeartbeats 3000000
namespace Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
open GeneralDeclarativeI65
open CommonNominalFullCarrier (Ty nominal subtype_refl Equivalent)
open OriginalHandoff530 (traceRows530 rowWrite530)
open RetainedFull445 (eventRow)
open GeneralDeclarativeWitnessDeclaredState357 (point)
open GeneralNominalCenteredHeadMatExpressions (Expr)

abbrev pre : FullState := liftState s
noncomputable def port : OriginalPort532 pre consumer actualLeaf :=
  ⟨⟨0,by decide⟩,point 53,rfl,rfl,by decide,by decide,
    ⟨90,[],rfl,⟨rfl,[],rfl⟩,rfl⟩,canonicalRetention532 pre actualLeaf⟩

theorem deep_authored_output_is_checked_at_two_real_where_coordinates532 :
    readCompletedOutput532 producer [0,0] 0 = some actualLeaf ∧
    actualLeaf.row.occurrence = [70,0,0] ∧
    actualLeaf.row.declarationOrdinal = 2 ∧
    actualLeaf.row.outputOrdinal.val = 0 ∧
    canonicalOutputIndex532 pre actualLeaf = 2 ∧
    (completedPost532 pre producer).retained[2]? = some actualLeaf.row := by
  refine ⟨original_completed_path_and_output_are_complete_for_the_reader532 actualLeaf,
    rfl,rfl,rfl,rfl,?_⟩
  exact canonical_index_selects_the_original_typed_output_not_an_equal_duplicate532 pre actualLeaf

theorem depth_two_output_cannot_be_taken_from_its_parent_or_a_missing_branch532 :
    (readCompletedOutput532 producer [0] 0).map (·.row.occurrence) = some [70,0] ∧
    (readCompletedOutput532 producer [1,0] 0).isNone = true ∧
    (readCompletedOutput532 producer [0,0] 1).isNone = true := by
  decide +kernel

def boxTy : Ty := nominal 90 []
def inputTy : Ty := nominal 22 [.inl (.base .int)]
def fitting : Model :=
  ⟨fun n => ((if n = 10 then nominal 22 [.inl inputTy] else if n = 11 then inputTy else if n ∈ [51,52,53] then boxTy else .base .int),Common.rowEmpty),
    fun _ => none,fun _ => none⟩

theorem fitsLiteralDeep532 : Fits s fitting := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro _ h; cases h
  · intro _ h; cases h
  · intro e h
    change e ∈ [rootHeadRow,midHeadRow] at h
    simp only [List.mem_cons,List.not_mem_nil,or_false] at h
    rcases h with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ h; cases h
  · intro _ h; cases h

theorem deep_successor_fits_without_inventing_native_syntax_of_the_receiver532 :
    FitsFull (completedPost532 pre producer) fitting ∧ fitting.nativeSyntax 53 = none := by
  refine ⟨⟨fitsLiteralDeep532,?_⟩,rfl⟩
  intro r h
  change r ∈ [eventRow rootEvent r0,eventRow midEvent m0,eventRow leafEvent l0] at h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl <;> exact ⟨boxTy,rfl,⟨subtype_refl _,subtype_refl _⟩⟩

noncomputable def current : ReleaseRecord532 := port.record 7
noncomputable def stale : ReleaseRecord532 := port.record 6

theorem deep_original_where_port_is_not_authorized_by_retention_or_a_previous_epoch532 :
    readOriginalPort532 port 7 [current] current = .reopened ∧
    readOriginalPort532 port 7 [] current = .noCurrentRelease ∧
    readOriginalPort532 port 7 [stale] current = .noCurrentRelease ∧
    readOriginalPort532 port 7 [current] stale = .noCurrentRelease := by
  decide +kernel

theorem deep_current_grant_reads_the_actual_B6_value_in_a_nonempty_postwrite_model532 :
    ∃ v : Ty, actualLeaf.row.output.receipt.actualEquation fitting = some (53,v) ∧
      Equivalent (fitting.assignment 53).1 v := by
  obtain ⟨v,_,_,val,eq⟩ := exact_released_B6_output_means_the_original_receiver_in_post_models532
    port fitting deep_successor_fits_without_inventing_native_syntax_of_the_receiver532.1
  exact ⟨v,val,eq⟩

def genuineCycle : GeneralDeclarativeHead320.State :=
  ⟨⟨[],[]⟩,[⟨53,.nominal 20 [.variable 53]⟩]⟩

theorem positive_grant_does_not_erase_a_real_raw_cycle_at_the_receiver532 :
    OpenTail414.checkRawDemandCycle496 genuineCycle consumer.demand = true ∧
    readReleased532 (OpenTail414.checkRawDemandCycle496 genuineCycle consumer.demand)
      (some current) [current] current = .rawRootK2 := by
  decide +kernel

end Yulang.GeneralDeclarativeI65.I72.CompletedRelease532.DeepFixture
