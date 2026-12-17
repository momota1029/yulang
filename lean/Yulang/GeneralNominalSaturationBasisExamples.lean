import Yulang.GeneralNominalSaturationSearch
import Yulang.GeneralNominalSaturationCycle
import Yulang.GeneralDictionaryRecursiveObstruction

/-! The same recursive declaration on a decreasing input and on a nominal
self argument. A separate example emits a fresh output and an actual
associated equation. -/
namespace Yulang.GeneralNominalSaturationBasisExamples

open GeneralDeclarations GeneralDeclarationPatterns GeneralDeclarationExamples
open GeneralNominalSaturationSearch
open GeneralNominalSaturationState GeneralNominalSaturationSteps

abbrev box : Declaration := ⟨8,0,[.app 1 [.var 0]],[],[],[]⟩

theorem box_checked : DeclarationChecked constructors roles box := by
  constructor
  · simp [Declaration.Signature, roles, bareRole]
  · simp [Declaration.Identified,Declaration.outputNames]
  · simp [Declaration.Produced]
  · simp [Declaration.OutputOnly,Declaration.outputNames]
  · simp [Declaration.Scoped,Declaration.inputNames,Declaration.outputNames,normalizeArgs,normalize,
      variablesArgs,Pattern.variables]
  · simp [Declaration.ConstructorScoped,ArgsWellScoped,WellScoped,constructors]
  all_goals intro _ member; cases member

abbrev registry : Registry := ⟨constructors,roles,[display,box]⟩

theorem checked : Checked registry := by
  refine ⟨by decide +kernel,?_⟩
  intro d member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact display_checked
  · exact box_checked

abbrev boxDescriptor : GeneralNominalState.Descriptor 2 := ⟨1,⟨[.type],1⟩,[.type (1,1)],rfl⟩

abbrev state : GeneralNominalState.State where
  base := GeneralNominalExamples.base false
  view := GeneralNominalExamples.view false
  constructors := constructors
  nominals := fun x => some (if x = 0 then GeneralNominalExamples.listDescriptor else boxDescriptor)
  catalogue := by
    intro slot d observed
    have same := Option.some.inj observed
    subst d
    split <;> rfl
  bodies_opaque := by
    intro slot d observed
    simp [GeneralNominalExamples.view]

abbrev context : GeneralNominalRecursiveCandidates.Context :=
  ⟨state,⟨fun _ => none,fun _ => true,by intros; rfl⟩⟩

abbrev root := GeneralNominalExamples.displayRoot

/-- The List clause calls the same role on Box. The Box implementation
has no clauses, so a certificate of depth one suffices. -/
theorem descent : certify checked context 1 root = true ∧ certify checked context 0 root = false := by
  decide +kernel

abbrev withOutput : Registry :=
  ⟨constructors,roles,[wrap,GeneralDictionaryRecursiveObstruction.declaration]⟩

theorem output_checked : Checked withOutput := by
  refine ⟨by decide +kernel,?_⟩
  intro d member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · exact wrap_checked
  · exact GeneralDictionaryRecursiveObstruction.declaration_checked

/-- The self argument is harmless for this registry. The role changes
and the new role's named output has a terminal implementation. -/
theorem output_termination :
    Acc (fun t s => Step withOutput GeneralNominalExamples.wrapRoot s t)
      (initial GeneralNominalProgressObstruction.context GeneralNominalExamples.wrapRoot) := by
  have accepted : certify output_checked GeneralNominalProgressObstruction.context 1
      GeneralNominalExamples.wrapRoot = true := by decide +kernel
  exact (sound accepted).2.1

/-- Ordinary declaration descent still holds for the very same display
clause. On the self argument no finite table at any depth can certify it. -/
theorem conflict (id : Nat) :
    (∀ lo hi, Roles.argsSize (counted (substArgs lo displayChild.arguments)) +
        Roles.argsSize (counted (substArgs hi displayChild.arguments)) <
      Roles.argsSize (counted (substArgs lo display.head)) +
        Roles.argsSize (counted (substArgs hi display.head))) ∧
    ∀ table, GeneralNominalSaturationTable.check GeneralNominalProgressObstruction.registry_checked
      (c := GeneralNominalProgressObstruction.context) (GeneralNominalProgressObstruction.root id) table = false := by
  refine ⟨GeneralNominalSaturationProgress.finite_interval_paterson display_checked displayChild (.head _),?_⟩
  intro table
  apply Bool.eq_false_iff.mpr
  intro accepted
  exact GeneralNominalSaturationCycle.not_accessible id (GeneralNominalSaturationBasis.accessible accepted)

end Yulang.GeneralNominalSaturationBasisExamples
