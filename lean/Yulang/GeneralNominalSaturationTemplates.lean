import Yulang.GeneralNominalSaturationInvariants
import Yulang.GeneralNominalUnaryCaptureFacts

/-!
# Comparing candidate packets across nominal refreshes

For a unary nominal head and a recorded point argument, the old slot
numbers may change. Their source names, the binder, the declaration, and
all output equations suffice to recover the actual children and to
represent the residual constraints by a packet over the initial snapshot.
-/
namespace Yulang.GeneralNominalSaturationTemplates

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants
open GeneralSourceDictionaries (Occurrence)
open GeneralNominalDemandMerging (pointSite)
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalRecursiveCandidates (Context arguments report generated)
open GeneralNominalUnaryCaptureFacts (captured report_exact)
open GeneralNominalInspection (queries)

structure Pair (c : Context) where
  input : Fin c.state.base.slots
  child : Fin c.state.base.slots

variable {c t u : Context} {r : Registry} {roles : Roles.RoleDecls}

def Pair.Matches (a : Pair c) (name : Nat) : Prop :=
  ∃ descriptor, c.state.nominals a.input = some descriptor ∧
    descriptor.arguments = [.type (a.child,a.child)] ∧ descriptor.declaration.name = name

def Pair.inputId (a : Pair c) := c.state.base.source a.input
def Pair.childId (a : Pair c) := c.state.base.source a.child

structure Extends (c t : Context) : Prop where
  seed : t.state.seed = c.state.seed
  catalog : t.state.constructors = c.state.constructors
  interpretation : t.interpretation = c.interpretation
  models : ∀ model, GeneralNominalState.Models t.state model → GeneralNominalState.Models c.state model
  lift : ∀ a : Pair c, ∀ name, a.Matches name →
    ∃ b : Pair t, b.Matches name ∧ b.inputId = a.inputId ∧ b.childId = a.childId

theorem Extends.trans (left : Extends c t) (right : Extends t u) : Extends c u := by
  refine ⟨right.seed.trans left.seed,right.catalog.trans left.catalog,
    right.interpretation.trans left.interpretation,fun m h => left.models m (right.models m h),?_⟩
  intro a name matched
  obtain ⟨b,recorded,first,second⟩ := left.lift a name matched
  obtain ⟨d,kept,input,child⟩ := right.lift b name recorded
  exact ⟨d,kept,input.trans first,child.trans second⟩

theorem of_refinement (refinement : GeneralNominalRefinements.Refines c.state t.state)
    (same : t.interpretation = c.interpretation) : Extends c t := by
  refine ⟨refinement.seed,refinement.constructors,same,GeneralNominalRefinements.models refinement,?_⟩
  rintro a name ⟨descriptor,recorded,params,rfl⟩
  refine ⟨⟨refinement.base.embed a.input,refinement.base.embed a.child⟩,
    ⟨_,refinement.nominals _ _ recorded,?_,rfl⟩,refinement.base.source _,refinement.base.source _⟩
  simp [GeneralNominalRefinements.renameDescriptor,params,GeneralNominalRefinements.renameParameter]

theorem reachable {s : State roles} {root : Occurrence roles} (path : Reachable r c root s) :
    Extends c s.context := by
  induction path with
  | refl => exact of_refinement (GeneralNominalRefinements.refl _) rfl
  | tail _ update ih =>
    obtain ⟨_,_,action⟩ := update
    apply ih.trans
    cases action with
    | enqueue _ _ _ => exact of_refinement (GeneralNominalRefinements.refl _) rfl
    | merge _ _ _ _ _ _ => exact of_refinement (GeneralNominalRefinements.extended _ _ _) rfl
    | refresh _ _ certificate _ _ _ _ => exact of_refinement certificate.refines certificate.interpretation
    | install packet _ enabled _ =>
      rw [← enabled.2.1]
      exact of_refinement (GeneralNominalRefinements.installed packet.registry packet.context
        packet.site.occurrence packet.declaration packet.bounds) rfl

def packet (q : Occurrence roles) (a : Pair c) (d : Declaration)
    (checked : DeclarationChecked r.constructors roles d) : Packet roles :=
  ⟨r,c,pointSite q,d,checked,[(a.input,a.input)]⟩

variable {a : Pair c} {b : Pair t} {q : Occurrence roles} {d : Declaration}
  {name binder : Nat}

def Unary (c : Context) (d : Declaration) (name binder : Nat) : Prop :=
  queries c.state c.interpretation d = [.nominal name [.variables [binder]]] ∧
    d.inputNames = [binder]

theorem Unary.transfer (head : Unary c d name binder) (growth : Extends c t) :
    Unary t d name binder := by
  refine ⟨?_,head.2⟩
  unfold queries
  rw [growth.catalog,growth.interpretation]
  exact head.1

theorem located (a : Pair c) (point : List.ofFn q.demand.arguments = [(a.inputId,a.inputId)]) :
    arguments c q = some [(a.input,a.input)] := by
  have found := (GeneralDictionaryBinderLocations.sourceSlot_exact _ a.inputId a.input).mpr rfl
  unfold arguments GeneralNominalCandidates.arguments
  rw [point]
  simp [GeneralCandidateBoundaryParts.locate,found]

theorem exact_name (observed : a.Matches name)
    (query : queries c.state c.interpretation d = [.nominal other [.variables [binder]]])
    (done : GeneralNominalRecursiveInspection.Finished (report c d [(a.input,a.input)])) :
    name = other := by
  obtain ⟨descriptor,recorded,_,rfl⟩ := observed
  by_cases equal : descriptor.declaration.name = other
  · exact equal
  · have impossible := done.2.1
    simp [report,query,GeneralNominalRecursiveInspection.inspectMany,
      GeneralNominalRecursiveInspection.inspect,GeneralNominalRecursiveInspection.Report.append,
      GeneralNominalRecursiveInspection.Report.visit,recorded,equal] at impossible

private theorem computed (observed : a.Matches name) (head : Unary c d name binder) :
    report c d [(a.input,a.input)] =
      captured c.state a.input name binder (a.child,a.child) := by
  obtain ⟨descriptor,recorded,params,rfl⟩ := observed
  exact report_exact c d a.input descriptor recorded binder _ params head.1

private theorem bound (observed : a.Matches name) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) :
    (packet (r := r) q a d valid).bindings = [(binder,(a.childId,a.childId))] := by
  unfold Packet.bindings
  simp only [packet,computed observed head]
  rfl

private theorem allocation_eq (growth : Extends c t) (r : Registry) (inv key : Nat) :
    GeneralNominalAllocation.allocation (roles := roles) t.state r inv key =
      GeneralNominalAllocation.allocation c.state r inv key := by
  funext clause
  simp only [GeneralNominalAllocation.allocation,GeneralNominalAllocation.source,growth.seed]

theorem children (growth : Extends c t) (left : a.Matches name) (right : b.Matches name)
    (child : b.childId = a.childId) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) :
    (packet (r := r) q b d valid).children = (packet (r := r) q a d valid).children := by
  unfold Packet.children
  rw [bound right (head.transfer growth),bound left head,child]
  simp only [packet,GeneralNominalAllocation.children,GeneralNominalAllocation.frame,
    GeneralNominalAllocation.capture,allocation_eq growth,
    GeneralNominalAllocation.source,growth.seed]

private def Residual (p : Packet roles) (model : Assignment) : Prop :=
  GeneralNominalMaterialization.Models p.context.state p.declaration
    (GeneralNominalAllocation.capture p.context.state p.registry p.site.occurrence.identity
      p.declaration.id p.bindings)
    (report p.context p.declaration p.bounds)
    (generated p.registry p.context p.site.occurrence p.declaration p.checked p.bounds) model

private theorem holds_iff (observed : a.Matches name) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) (model : Assignment) :
    (packet (r := r) q a d valid).Holds model ↔ GeneralNominalState.Models c.state model ∧
      Residual (packet (r := r) q a d valid) model := by
  constructor
  · intro held
    exact ⟨(GeneralNominalRecursiveCandidates.branch_interval_sound _ _ _ _ _ _ _ held).1,held.2.2⟩
  · rintro ⟨old,extra⟩
    obtain ⟨descriptor,recorded,params,rfl⟩ := observed
    have privateModel := GeneralNominalUnaryCaptureFacts.private_models c r q d a.input descriptor
      recorded binder head.2 (a.child,a.child) params head.1 model old
    exact ⟨privateModel.1,privateModel.2,extra⟩

private theorem schema (growth : Extends c t) (left : a.Matches name) (right : b.Matches name)
    (child : b.childId = a.childId) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) :
    generated r t q d valid [(b.input,b.input)] = generated r c q d valid [(a.input,a.input)] := by
  unfold generated
  rw [computed left head,computed right (head.transfer growth)]
  unfold Pair.childId at child
  simp only [GeneralNominalRecursiveInspection.bindings,captured,List.map_cons,List.map_nil,child,
    GeneralNominalMaterialization.requests,GeneralNominalAllocation.capture,allocation_eq growth,
    GeneralNominalAllocation.source,growth.seed,GeneralNominalMaterialization.generated,
    growth.catalog,growth.interpretation]

/-- The complete requests are retained, including compound where terms
and named outputs. The frozen packet describes the extra conditions on
top of the current source constraints. -/
theorem holds (growth : Extends c t) (left : a.Matches name) (right : b.Matches name)
    (input : b.inputId = a.inputId) (child : b.childId = a.childId) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) (model : Assignment)
    (current : GeneralNominalState.Models t.state model) :
    (packet (r := r) q b d valid).Holds model ↔ (packet (r := r) q a d valid).Holds model := by
  rw [holds_iff right (head.transfer growth),holds_iff left head,and_iff_right current,
    and_iff_right (growth.models _ current)]
  unfold Residual
  rw [bound right (head.transfer growth),bound left head,child]
  dsimp only [packet,pointSite]
  rw [schema (r := r) growth left right child head valid q,computed left head,computed right (head.transfer growth)]
  unfold Pair.childId at child
  unfold Pair.inputId at input
  simp only [GeneralNominalMaterialization.Models,GeneralNominalAllocation.capture,
    GeneralNominalAllocation.source,growth.seed,captured,input,List.mem_singleton,forall_eq]

/-- Installation adds only the names reserved at this invocation and
mentions input/child names already present in the base. -/
theorem sources (observed : a.Matches name) (head : Unary c d name binder)
    (valid : DeclarationChecked r.constructors roles d) (q : Occurrence roles) (id : Nat)
    (member : id ∈ GeneralNominalState.sources (packet (r := r) q a d valid).privateContext.state) :
    id ∈ GeneralNominalState.sources c.state ∨ id ∈ GeneralNominalAllocation.reserved c.state r q.identity := by
  have slot (x : Fin c.state.base.slots) : c.state.base.source x ∈ GeneralNominalState.sources c.state :=
    List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨x,rfl⟩)))
  by_cases old : id ∈ GeneralNominalState.sources c.state
  · exact .inl old
  have ne (x : Fin c.state.base.slots) : id ≠ c.state.base.source x := fun eq => old (eq.symm ▸ slot x)
  refine .inr ?_
  change id ∈ GeneralNominalState.sources
    (GeneralNominalRecursiveCandidates.privateState r c q d [(a.input,a.input)]) at member
  unfold GeneralNominalRecursiveCandidates.privateState at member
  rw [computed observed head] at member
  simp only [GeneralNominalState.sources,GeneralNominalState.extend,GeneralNominalAllocation.propagate,
    List.append_nil,List.flatMap_append,List.mem_append] at member old
  rcases member with (base | (prior | reserved)) | ((before | cross) | checks)
  · exact (old (.inl (.inl base))).elim
  · exact (old (.inl (.inr prior))).elim
  · exact reserved
  · exact (old (.inr before)).elim
  · simp [head.2,GeneralNominalAllocation.cross,GeneralNominalAllocation.merges,
      GeneralNominalAllocation.occurrences,GeneralNominalRecursiveInspection.bindings,captured,
      GeneralNominalState.atomSources,GeneralNominalState.typeSources,ne] at cross
  · simp [GeneralNominalRecursiveInspection.selfChecks,captured,GeneralNominalState.atomSources,
      GeneralNominalState.typeSources,ne] at checks

end Yulang.GeneralNominalSaturationTemplates
