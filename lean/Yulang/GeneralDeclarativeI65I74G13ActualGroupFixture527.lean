import Yulang.GeneralDeclarativeI65I74G13ActualPostfit527
import Yulang.GeneralDeclarativeI65I74G11CompoundModel525

set_option maxHeartbeats 30000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527.Fixture

open GeneralDeclarations (Declaration)
open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeWitnessSparseVariance357 (Source compile)
open GeneralDeclarativeWitnessConstructorModes357 (Environment)
open GeneralSourceMetadataBareBundle291 (InputBundle)
open CommonNominalFullCarrier (Ty Subtype Equivalent subtype_refl common_union_is_join)
open RetainedFull445 (FullProblem liftProblem)
open GeneralDictionaryInspectionHeads215 (tagged_scalar tag_subtype)

def actualGroupDecl527 : Declaration :=
  ⟨75,7,[.var 8,.var 9,.var 8,.var 8,.var 9],[],[],[]⟩
def actualGroupBinders527 : List Nat := [8,9,8,8,9]
def actualGroupSource527 : Source 0 0 0 := ⟨[],Fin.elim0,Fin.elim0⟩
def actualGroupBundle527 : InputBundle :=
  ⟨⟨.absent,[]⟩,⟨.absent,[]⟩,⟨0,[⟨7,5,[]⟩]⟩,[actualGroupDecl527]⟩
def actualGroupEnv527 : Environment :=
  ⟨0,0,0,actualGroupSource527,(compile actualGroupSource527).get (by decide +kernel),
    (GeneralSourceMetadataBareBundle291.compile actualGroupBundle527).get (by decide +kernel)⟩
def actualGroupArgs527 : List Capture :=
  [⟨50,11,90⟩,⟨50,21,90⟩,⟨50,12,90⟩,⟨50,13,90⟩,⟨50,22,90⟩]
def actualGroupReq527 : Request := ⟨[753,1],⟨7,actualGroupArgs527,[]⟩⟩
def actualGroupEdges527 : List (Nat × Nat) :=
  [(50,11),(11,90),(50,21),(21,90),(50,12),(12,90),(50,13),(13,90),(50,22),(22,90)]
def actualGroupCore527 : GeneralDeclarativeI65.State :=
  ⟨⟨actualGroupEnv527,⟨⟨[],actualGroupEdges527⟩,[]⟩,[]⟩,[],[],[]⟩
def actualGroupState527 : I72.State := ⟨actualGroupCore527,⟨fun _ _ _ _ => none⟩⟩
def actualGroupProblem527 : FullProblem := liftProblem ⟨actualGroupState527,actualGroupReq527⟩
def actualGroupRow527 : RepeatedRow403 actualGroupReq527 actualGroupDecl527 :=
  ⟨actualGroupBinders527,rfl,rfl⟩
def actualGroupFrame527 : AuthoredBodyFrame393 actualGroupCore527 actualGroupReq527 :=
  ⟨0,actualGroupDecl527,rfl,by decide +kernel,OriginalExplicit525.Fixture.compoundFrame525.placement,
    selectedInput403 actualGroupReq527 actualGroupRow527⟩

def upperGroupType527 : Ty := .union (.base .bool) (.base .int)
def actualGroupTy527 (wrong : Bool) (n : Nat) : Ty :=
  if n = 50 then .bottom else if n = 90 then upperGroupType527 else
  if n = 21 ∨ n = 22 ∨ (n = 13 ∧ wrong = true) then .base .int else .base .bool
def actualGroupModel527 (wrong : Bool) : Model :=
  {WholeMerge517.Fixture.mergeFixtureModel517 with
    assignment := fun n => (actualGroupTy527 wrong n,Common.rowEmpty)}

private theorem bottom_below_groups527 (t : Ty) : Subtype .bottom t := by
  intro h
  apply (CommonNominalFullDemand.producerLe_iff_probe _ _).mpr
  intro rank env obs _
  exact CommonNominalFullDemand.probeAt_bottom rank obs

private theorem bool_to_upper527 : Subtype (.base .bool) upperGroupType527 :=
  ((common_union_is_join (.base .bool) (.base .int) upperGroupType527).mp (subtype_refl _)).1
private theorem int_to_upper527 : Subtype (.base .int) upperGroupType527 :=
  ((common_union_is_join (.base .bool) (.base .int) upperGroupType527).mp (subtype_refl _)).2

theorem both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527
    (wrong : Bool) :
    FitsFull actualGroupProblem527.state (actualGroupModel527 wrong) := by
  apply (fits_iff_fitsFull_liftState actualGroupState527 _).mp
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro x h
    change x ∈ ([] : List (PresenceNormalForm.Atom Nat)) at h
    cases h
  · intro x found
    change x ∈ actualGroupEdges527 at found
    simp only [actualGroupEdges527,List.mem_cons,List.not_mem_nil,or_false] at found
    rcases found with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact bottom_below_groups527 _
    · exact bool_to_upper527
    · exact bottom_below_groups527 _
    · exact int_to_upper527
    · exact bottom_below_groups527 _
    · exact bool_to_upper527
    · exact bottom_below_groups527 _
    · cases wrong
      · exact bool_to_upper527
      · exact int_to_upper527
    · exact bottom_below_groups527 _
    · exact int_to_upper527
  · intro x h
    cases h
  · intro x h
    cases h
  · intro x h
    cases h

def actualGroupFirstTie527 : CenterReceipt527 := ⟨8,0,2,11,12⟩
def actualGroupSecondTie527 : CenterReceipt527 := ⟨8,0,3,11,13⟩
def actualGroupOtherTie527 : CenterReceipt527 := ⟨9,1,4,21,22⟩
def actualGroupReport527 :=
  [actualGroupFirstTie527,actualGroupSecondTie527,actualGroupOtherTie527]

theorem a_real_five_argument_declaration_keeps_both_groups_in_the_report_at_its_actual_source527 :
    checkOrderedCenterTape527 Capture.center actualGroupRow527.binders actualGroupReq527.demand.arguments
      actualGroupReport527 = true ∧
    checkOrderedCenterTape527 Capture.center actualGroupRow527.binders actualGroupReq527.demand.arguments
      [actualGroupFirstTie527,actualGroupOtherTie527] = false := by
  decide +kernel

theorem the_real_third_center_can_fit_all_other_ordinary_equalities_but_not_the_complete_g13_tape527 :
    FitsWithCenterTape527 actualGroupProblem527 [actualGroupFirstTie527,actualGroupOtherTie527]
      (actualGroupModel527 true) ∧
    ¬ FitsWithCenterTape527 actualGroupProblem527 actualGroupReport527 (actualGroupModel527 true) ∧
    FitsWithCenterTape527 actualGroupProblem527 actualGroupReport527 (actualGroupModel527 false) := by
  unfold FitsWithCenterTape527
  simp only [GeneralDeclarativeEntailment320.model_append]
  refine ⟨⟨both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527 true,
      (both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527 true).1.1.1,?_⟩,?_,
    ⟨both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527 false,
      (both_concrete_center_assignments_fit_the_same_actual_endpoint_constraints_before_ties527 false).1.1.1,?_⟩⟩
  · intro eq here
    change eq ∈ [actualGroupFirstTie527.equation,actualGroupOtherTie527.equation] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩
  · intro all
    have issue := all.2.2 actualGroupSecondTie527.equation (by simp [actualGroupReport527])
    have wrong : Equivalent (.base .int) (.base .bool) := issue
    cases tag_subtype (tagged_scalar .int) (tagged_scalar .bool) wrong.1
  · intro eq here
    change eq ∈ [actualGroupFirstTie527.equation,actualGroupSecondTie527.equation,actualGroupOtherTie527.equation] at here
    simp only [List.mem_cons,List.not_mem_nil,or_false] at here
    rcases here with rfl|rfl|rfl <;> exact ⟨subtype_refl _,subtype_refl _⟩

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527.Fixture
