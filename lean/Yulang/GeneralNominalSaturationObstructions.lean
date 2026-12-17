import Yulang.GeneralNominalSaturationReflection
import Yulang.GeneralDictionaryRecursiveObstructionEvidence

/-!
# Limits of the declaration-only certificate

Overlapping checked declarations may stop immediately with no coherent
choice. Conversely, a unique checked declaration can be installed by a
genuine update while a requested output equation still lives only in the
journal. These are separate failures of the hypotheses of Final.
-/
namespace Yulang.GeneralNominalSaturationObstructions

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationJournal
open GeneralNominalSaturationEvidence
open GeneralDeclarationExamples (roles constructors)
open GeneralNominalDemandMerging (pointSite)
open GeneralNominalRecursiveCandidates (Prepared Survivor BranchModels arguments report generated)
open GeneralDictionaryRecursiveEvidence (Instance)
open GeneralNominalExamples (model state_models)
open CommonNominalFullCarrier (subtype_refl)

namespace Overlap

abbrev declaration (key : Nat) : Declaration :=
  { GeneralDictionaryRecursiveObstruction.declaration with id := key }

abbrev registry : Registry := ⟨constructors,roles,[declaration 40,declaration 41]⟩
abbrev context := GeneralNominalExamples.context true
abbrev root := GeneralDictionaryRecursiveObstruction.root
abbrev start := initial context root

theorem checked_decl (key : Nat) : DeclarationChecked constructors roles (declaration key) := by
  obtain ⟨sig,ident,prod,out,scope,constructors,counts,paterson,conservative,stable⟩ :=
    GeneralDictionaryRecursiveObstruction.declaration_checked
  exact ⟨sig,ident,prod,out,scope,constructors,counts,paterson,conservative,stable⟩

theorem checked : Checked registry := by
  refine ⟨by decide +kernel,?_⟩
  intro candidate member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl <;> exact checked_decl _

private theorem query (key : Nat) :
    GeneralNominalInspection.queries context.state context.interpretation (declaration key) =
      [.nominal 0 [.variables [0]]] :=
  GeneralDictionaryRecursiveObstruction.query_exact

private theorem schema (key : Nat) :
    generated registry context root (declaration key) (checked_decl key) [(0,0)] =
      { tests := [(.source 1,.scalar .int)] } := by
  unfold generated GeneralNominalMaterialization.requests GeneralCanonicalChildOrder.canonicalEmit
  simp only [GeneralCanonicalChildOrder.canonicalDeclaration,GeneralCanonicalChildOrder.canonicalRequirements,
    List.mergeSort_nil]
  simp [GeneralNominalMaterialization.rootRequests,GeneralDeclarationDemands.emitAll,
    GeneralNominalMaterialization.generated,GeneralNominalMaterialization.schema,
    GeneralNominalMaterialization.Schema.append,GeneralDeclarationPatterns.normalize,
    GeneralDeclarationPatterns.normalizeArgs,GeneralNominalInspection.translate,GeneralNominalExamples.interpretation]

private theorem branch (key : Nat) :
    BranchModels registry context root (declaration key) (checked_decl key) [(0,0)] model := by
  have privateModel := GeneralNominalUnaryCaptureFacts.private_models context registry root
    (declaration key) 0 GeneralNominalExamples.listDescriptor rfl 0 rfl (1,1) rfl
    (query key) model (state_models true)
  refine ⟨privateModel.1,privateModel.2,?_⟩
  rw [schema]
  refine ⟨?_,?_,?_,?_⟩
  · intro test member
    have same := List.mem_singleton.mp member
    subst test
    refine ⟨⟨_,.source 1⟩,?_⟩
    intro actual observed
    cases observed
    exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ member; cases member
  · intro _ member; cases member
  · intro _ member; cases member

private theorem prepared (key : Nat) :
    Prepared registry context root (declaration key) (checked_decl key) := by
  refine ⟨GeneralDictionaryRecursiveObstruction.metadata,
    GeneralDictionaryRecursiveObstruction.linked,
    GeneralNominalUnaryCaptureFacts.initial_fresh _ _ _ (by decide +kernel),
    [(0,0)],by decide +kernel,?_,?_,model,branch key⟩
  · rw [GeneralNominalUnaryCaptureFacts.report_exact _ _ 0
      GeneralNominalExamples.listDescriptor rfl 0 (1,1) rfl (query key)]
    exact ⟨rfl,rfl,rfl⟩
  · refine ⟨?_,by rw [schema]⟩
    intro output member
    have same := List.mem_singleton.mp member
    subst output
    exact ⟨GeneralDictionaryRecursiveObstruction.equation,by simp,rfl⟩

private theorem survivor (key : Nat) (visible : declaration key ∈ registry.declarations) :
    Survivor registry context root key [] := by
  refine ⟨?_,_,visible,checked_decl key,rfl,rfl,[(0,0)],by decide +kernel,prepared key,?_⟩
  · rintro ⟨index,unknown⟩
    exact unknown ⟨0,rfl,Or.inr ⟨GeneralNominalExamples.listDescriptor,rfl⟩⟩
  · unfold GeneralNominalAllocation.children GeneralDictionaryEmissionPlans.children
      GeneralCanonicalChildOrder.canonicalEmit
    simp only [GeneralCanonicalChildOrder.canonicalDeclaration,GeneralCanonicalChildOrder.canonicalRequirements,
      List.mergeSort_nil]
    rfl

private theorem instanceRule (key : Nat) (visible : declaration key ∈ registry.declarations) :
    Instance registry context model root key [] :=
  GeneralDictionaryRecursiveEvidence.survivor_instance_of_branch registry checked context model root key []
    (survivor key visible) _ visible (checked_decl key) rfl [(0,0)] (by decide +kernel) (branch key)

/-- Both keys are backed by actual source instances in the same model,
even at one unmerged occurrence. -/
theorem incoherent {s : State roles} (path : Reachable registry context root s) :
    ¬ Coherent registry s.sites := by
  obtain ⟨site,member,same⟩ := (reachable_journal path).2.2
  intro all
  have equal := all model site member site member (.refl _) context context 40 41 [] []
  rw [same] at equal
  exact (by decide : (40 : Nat) ≠ 41) (equal (instanceRule 40 (by simp)) (instanceRule 41 (by simp)))

theorem halted : ∀ next, ¬ Step registry root start next := by
  rintro next ⟨focus,seen,update⟩
  cases update with
  | enqueue focus _ absent =>
    obtain ⟨site,member,same⟩ := generated_recorded (registry := registry) (context := context) .refl seen
    exact absent site member same
  | install packet _ enabled _ =>
    have selected := enabled.2.2.2.2.2.2.2.1
    have same := List.mem_singleton.mp enabled.2.2.1
    rw [same] at selected
    cases selected with
    | selected _ unique =>
      have first := (unique.2 _ _ (survivor 40 (by simp))).1
      have last := (unique.2 _ _ (survivor 41 (by simp))).1
      exact (by decide : (40 : Nat) ≠ 41) (first.trans last.symm)
  | merge first last one two _ novel =>
    have same := (List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm
    subst last
    exact novel (.refl _)
  | refresh _ _ _ source member unknown _ =>
    apply unknown
    change source ∈ GeneralNominalState.sources (GeneralNominalExamples.state true) at member
    simp [GeneralNominalState.sources,List.ofFn_succ] at member
    rcases (show source = 0 ∨ source = 1 from by omega) with rfl | rfl
    · exact ⟨(0 : Fin 2),rfl,Or.inr ⟨GeneralNominalExamples.listDescriptor,rfl⟩⟩
    · exact ⟨(1 : Fin 2),rfl,Or.inl (by intro impossible; cases impossible)⟩

/-- Even a finite basis adds nothing here. No transition is possible. -/
def empty_basis : GeneralNominalSaturationProgress.FiniteBasis registry root start where
  facts := []
  covers := by
    intro s t path
    induction path generalizing t with
    | refl => intro step; exact (halted _ step).elim
    | tail _ step ih =>
      obtain ⟨_,impossible,_⟩ := ih _ step
      cases impossible

theorem no_final :
    Checked registry ∧ Stable registry start root ∧ Models start model ∧ Reflected start ∧
      ¬ ∃ state, Final registry context root state :=
  ⟨checked,halted_stable halted,(initial_models ..).mpr (state_models true),
    (by intro _ member; cases member),fun ⟨_,final⟩ => incoherent final.path final.coherent⟩

end Overlap

namespace Output

open GeneralDictionaryRecursiveObstruction

abbrev packet : Packet roles :=
  ⟨registry,context,pointSite root,declaration,declaration_checked,[(0,0)]⟩

abbrev before := initial context root
abbrev after := install before packet (pointEmitted packet)

theorem step : Step registry root before after := by
  have children : packet.children = [] := by
    unfold Packet.children GeneralNominalAllocation.children GeneralDictionaryEmissionPlans.children
      GeneralCanonicalChildOrder.canonicalEmit
    simp only [GeneralCanonicalChildOrder.canonicalDeclaration,GeneralCanonicalChildOrder.canonicalRequirements,
      packet,List.mergeSort_nil]
    rfl
  refine ⟨root,.root,.install packet (pointEmitted packet) ?_ ?_⟩
  · refine ⟨rfl,rfl,.head _,.head _,rfl,by decide +kernel,prepared,?_,?_,?_,
      model,(initial_models ..).mpr (state_models false),good_branch⟩
    · rw [children]
      exact selected
    · intro _ member; cases member
    · intro other member _
      have same := List.mem_singleton.mp member
      subst other
      exact .refl _
  · intro committed
    exact bad_not_branch (committed.1 badModel ((initial_models ..).mpr bad_original_model))

theorem path : Reachable registry context root after := .tail .refl step

/-- The surviving model and the spurious context model are distinct. The
actual journal after installation excludes the latter by construction. -/
theorem gap :
    Checked registry ∧ Reachable registry context root after ∧ Coherent registry after.sites ∧
    Models after model ∧ GeneralNominalState.Models after.context.state badModel ∧
    ¬ Models after badModel ∧ ¬ Reflected after := by
  have spurious := bad_private_projection.1
  have excluded : ¬ Models after badModel :=
    fun valid => bad_not_branch (valid.2.1 packet (.head _))
  refine ⟨registry_checked,path,coherent_of_unique_role registry_checked path ?_,
    (install_models before packet _ rfl model).mpr
      ⟨(initial_models ..).mpr (state_models false),good_branch⟩,
    spurious,excluded,fun reflected => excluded ((complete_iff path).mpr reflected badModel spurious)⟩
  intro d one e two _
  exact congrArg Declaration.id ((List.mem_singleton.mp one).trans (List.mem_singleton.mp two).symm)

/-- In this reachable state the missing condition is exactly the declared
scalar equation. Neither the head nor the child list is in doubt. -/
theorem reflection_iff :
    Reflected after ↔ ∀ m, GeneralNominalState.Models after.context.state m →
      CommonNominalFullCarrier.Equivalent (m 1).1 (.base .int) := by
  rw [← complete_iff path]
  constructor
  · intro complete m valid
    exact ((branch_iff_output m).mp ((complete m valid).2.1 packet (.head _))).2
  · intro output m valid
    have source := GeneralNominalRefinements.models
      (GeneralNominalRefinements.installed registry context root declaration [(0,0)]) m valid
    exact (install_models before packet _ rfl m).mpr
      ⟨(initial_models ..).mpr source,(branch_iff_output m).mpr ⟨source,output m valid⟩⟩

open GeneralNominalSaturationReflection (Checks Tracks Head)

/-- The new certificate distinguishes this gap from a context which
actually records the requested scalar, with the original packet unchanged. -/
theorem output_checks :
    ¬ Direct packet ∧ ¬ Checks after.context.state packet ∧
    Checks (GeneralNominalExamples.state true) packet := by
  refine ⟨?_,?_,?_⟩
  · intro direct
    have empty := direct.1
    change generated registry context root declaration declaration_checked [(0,0)] = {} at empty
    rw [schema_calculated] at empty
    cases empty
  · intro verified
    apply gap.2.2.2.2.2.2
    apply GeneralNominalSaturationReflection.reflected
    intro p member
    have same : p = packet := List.mem_singleton.mp member
    subst p
    exact verified
  · unfold Checks
    dsimp only [packet,pointSite]
    rw [schema_calculated,report_calculated]
    have projection : Tracks (GeneralNominalExamples.state true) (.nominal (.source 0) 0 0) 1 :=
      .argument (s := GeneralNominalExamples.state true) (slot := (0 : Fin 2)) (descriptor := GeneralNominalExamples.listDescriptor)
        (index := 0) (point := (1 : Fin 2)) (.source _) rfl rfl
    refine ⟨fun _ => 1,?_,?_,?_,?_,?_,?_⟩
    · intro test member
      have same := List.mem_singleton.mp member
      subst test
      exact ⟨.source _,Head.scalar (s := GeneralNominalExamples.state true) (base := .int) (slot := (1 : Fin 2)) rfl⟩
    · intro anchor member
      have same := List.mem_singleton.mp member
      subst anchor
      exact ⟨projection,.refl _,.refl _⟩
    · intro a one b two _ ref observed
      have f := List.mem_singleton.mp one
      have l := List.mem_singleton.mp two
      subst a
      subst b
      have same := Option.some.inj observed
      subst ref
      exact ⟨projection,⟨.refl _,.refl _⟩,fun _ _ => ⟨.refl _,.refl _⟩⟩
    · intro _ member; cases member
    · intro _ member; cases member
    · intro _ member; cases member

end Output

end Yulang.GeneralNominalSaturationObstructions
