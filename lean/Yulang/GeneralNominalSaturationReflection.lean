import Yulang.GeneralNominalSaturationSeparation

/-!
# Reading projection and materialization obligations from final syntax

A certificate follows named observations through any finite number of
nominal descriptors with point arguments. It checks both the old captures
and the requested results against source identities in the final context.
Inequalities can use existing interval and ordinary edges, including edges
added since the packet was recorded.
-/
namespace Yulang.GeneralNominalSaturationReflection

open GeneralDeclarations GeneralNominalSaturationState GeneralNominalSaturationSteps
open GeneralNominalSaturationInvariants GeneralNominalSaturationJournal
open GeneralNominalSaturationEvidence GeneralNominalSaturationSeparation
open GeneralNominalCommonBridge (Assignment)
open GeneralNominalRecursiveInspection (Origin Observes Test)
open GeneralNominalMaterialization (Use)
open CommonNominalFullCarrier (Equivalent Subtype subtype_refl subtype_trans)

variable {s : GeneralNominalState.State} {model : Assignment}
  {roles : Roles.RoleDecls} {registry : Registry} {context : GeneralNominalCandidates.Context}
  {state : State roles} {root : GeneralSourceDictionaries.Occurrence roles}

inductive Edge (s : GeneralNominalState.State) : Nat → Nat → Prop where
  | refl (i) : Edge s i i
  | ordinary : .tyLe (.var i) (.var j) ∈ s.ordinary → Edge s i j
  | interval : (a,b) ∈ s.base.intervals → Edge s (s.base.source a) (s.base.source b)
  | trans : Edge s i j → Edge s j k → Edge s i k

theorem Edge.sound (valid : GeneralNominalState.Models s model) (path : Edge s i j) :
    Subtype (model i).1 (model j).1 := by
  induction path with
  | refl => exact subtype_refl _
  | ordinary found => exact valid.2.2 _ found
  | interval found => exact valid.1.2.2 _ found
  | trans _ _ one two => exact subtype_trans one two

/-- Only names, slot lookups and indices occur in this certificate. -/
inductive Tracks (s : GeneralNominalState.State) : Origin → Nat → Prop where
  | source (i) : Tracks s (.source i) i
  | argument {ref slot descriptor index point} :
      Tracks s ref (s.base.source slot) → s.nominals slot = some descriptor →
      descriptor.arguments[index]? = some (.type (point,point)) →
      Tracks s (.nominal ref descriptor.declaration.name index) (s.base.source point)

private theorem chain {a b c} (one : Equivalent a b) (two : Equivalent b c) : Equivalent a c :=
  ⟨subtype_trans one.1 two.1,subtype_trans two.2 one.2⟩

private theorem flip {a b} (one : Equivalent a b) : Equivalent b a := ⟨one.2,one.1⟩

theorem Tracks.sound (valid : GeneralNominalState.Models s model) (tracked : Tracks s ref i) :
    (∃ actual, Observes model ref actual) ∧
      ∀ actual, Observes model ref actual → Equivalent actual (model i).1 := by
  induction tracked with
  | source i =>
    refine ⟨⟨_,.source i⟩,?_⟩
    intro actual seen
    cases seen
    exact ⟨subtype_refl _,subtype_refl _⟩
  | @argument ref slot descriptor index point _ recorded found ih =>
    have projection := GeneralNominalRecursiveInspection.nominal_argument_bounds s model valid
      slot descriptor recorded index (point,point) found
    obtain ⟨parent,observed⟩ := ih.1
    constructor
    · obtain ⟨value,visible⟩ := projection.1
      cases visible with
      | nominal original same item =>
        cases original
        exact ⟨value,.nominal observed (chain (ih.2 _ observed) same) item⟩
    · intro actual seen
      cases seen with
      | nominal original same item =>
        have fits := projection.2 actual (.nominal (.source _) (chain (flip (ih.2 _ original)) same) item)
        exact ⟨fits.2,fits.1⟩

/-- A scalar can be certified by the final normalized head or by both
directions of an ordinary equation. Nominal tests inspect no body. -/
inductive Head (s : GeneralNominalState.State) : Nat → Test → Prop where
  | scalar {slot base} : s.view.heads slot = .scalar base → Head s (s.base.source slot) (.scalar base)
  | equation {i base} : .tyLe (.var i) (.base base) ∈ s.ordinary →
      .tyLe (.base base) (.var i) ∈ s.ordinary → Head s i (.scalar base)
  | nominal {slot descriptor} : s.nominals slot = some descriptor →
      Head s (s.base.source slot) (.nominal descriptor.declaration.name descriptor.arguments.length)

theorem Head.sound (valid : GeneralNominalState.Models s model) (head : Head s i test)
    (same : Equivalent actual (model i).1) : test.Holds actual := by
  cases head with
  | scalar found =>
    exact chain same (GeneralNominalState.normalized_models _ _ valid _ (.base _) (by rw [found]; rfl))
  | equation one two => exact chain same ⟨valid.2.2 _ one,valid.2.2 _ two⟩
  | @nominal slot descriptor recorded =>
    obtain ⟨values,fits,denotes⟩ := valid.2.1 _ _ recorded
    refine ⟨values,?_,chain same denotes⟩
    clear denotes
    generalize descriptor.arguments = parameters at fits ⊢
    induction fits with
    | nil => rfl
    | cons _ _ ih => exact congrArg Nat.succ ih

def EqualAt (s : GeneralNominalState.State) (i j : Nat) : Prop := Edge s i j ∧ Edge s j i

def Binding (s : GeneralNominalState.State) (decl : Declaration) (capture : GeneralDeclarationDemands.Capture)
    (entry : Use) (i : Nat) : Prop :=
  if entry.name ∈ decl.outputNames then EqualAt s i (capture.outputs entry.name)
  else match entry.mode with
    | .lower => EqualAt s i (capture.inputs entry.name).1
    | .upper => EqualAt s i (capture.inputs entry.name).2
    | .actual => Edge s (capture.inputs entry.name).1 i ∧ Edge s i (capture.inputs entry.name).2

private theorem equal_at (valid : GeneralNominalState.Models s model)
    (eq : EqualAt s i j) : Equivalent (model i).1 (model j).1 :=
  ⟨eq.1.sound valid,eq.2.sound valid⟩

theorem Binding.sound {decl : Declaration} {capture : GeneralDeclarationDemands.Capture} {entry : Use}
    (valid : GeneralNominalState.Models s model) (bound : Binding s decl capture entry i)
    (same : Equivalent actual (model i).1) :
    GeneralNominalMaterialization.VariableHolds decl capture model entry.name entry.mode actual := by
  unfold Binding at bound
  unfold GeneralNominalMaterialization.VariableHolds
  split at bound <;> rename_i choice <;> simp only [choice,↓reduceIte]
  · exact chain same (equal_at valid bound)
  · cases h : entry.mode <;> rw [h] at bound
    · exact chain same (equal_at valid bound)
    · exact chain same (equal_at valid bound)
    · exact ⟨subtype_trans (bound.1.sound valid) same.2,subtype_trans same.1 (bound.2.sound valid)⟩

private def FitsBounds (s : GeneralNominalState.State) (old : GeneralNominalState.State)
    (i : Nat) (b : GeneralNominalInspection.Bounds old) : Prop :=
  Edge s (old.base.source b.1) i ∧ Edge s i (old.base.source b.2)

/-- The table is consulted only at paths appearing in the actual reports
and requests. Every such lookup is checked against the final context. -/
def Checks (s : GeneralNominalState.State) (packet : Packet roles) : Prop :=
  let old := packet.context.state
  let report := GeneralNominalRecursiveCandidates.report packet.context packet.declaration packet.bounds
  let capture := GeneralNominalAllocation.capture old packet.registry packet.site.occurrence.identity
    packet.declaration.id packet.bindings
  let schema := GeneralNominalRecursiveCandidates.generated packet.registry packet.context
    packet.site.occurrence packet.declaration packet.checked packet.bounds
  ∃ table : Origin → Nat,
    (∀ test ∈ report.tests ++ schema.tests, Tracks s test.1 (table test.1) ∧
      Head s (table test.1) test.2) ∧
    (∀ a ∈ report.anchors, Tracks s a.1 (table a.1) ∧ FitsBounds s old (table a.1) a.2) ∧
    (∀ first ∈ report.captures, ∀ last ∈ report.captures, first.name = last.name →
      ∀ ref, first.origin = some ref → Tracks s ref (table ref) ∧
        FitsBounds s old (table ref) last.bounds ∧
        ∀ other, last.origin = some other → EqualAt s (table ref) (table other)) ∧
    (∀ entry ∈ schema.variables, Tracks s entry.origin (table entry.origin) ∧
      Binding s packet.declaration capture entry (table entry.origin)) ∧
    (∀ x ∈ schema.variables, ∀ y ∈ schema.variables, x.name = y.name → x.mode = .actual →
      y.mode = .actual → EqualAt s (table x.origin) (table y.origin)) ∧
    (∀ x ∈ schema.variables, ∀ y ∈ report.captures, x.name = y.name → x.mode = .actual →
      ∀ ref, y.origin = some ref → EqualAt s (table x.origin) (table ref))

private theorem fits_of_edges {old : GeneralNominalState.State}
    {bounds : GeneralNominalInspection.Bounds old} (valid : GeneralNominalState.Models s model)
    (tracked : Tracks s ref i) (boundsOK : FitsBounds s old i bounds) :
    ∀ value, Observes model ref value → GeneralNominalRecursiveInspection.Fits old model bounds value := by
  intro value seen
  have same := (tracked.sound valid).2 _ seen
  exact ⟨subtype_trans (boundsOK.1.sound valid) same.2,subtype_trans same.1 (boundsOK.2.sound valid)⟩

private theorem agrees (valid : GeneralNominalState.Models s model)
    (left : Tracks s ref i) (right : Tracks s other j) (equal : EqualAt s i j)
    (a b) (one : Observes model ref a) (two : Observes model other b) : Equivalent a b :=
  chain ((left.sound valid).2 _ one) (chain (equal_at valid equal) (flip ((right.sound valid).2 _ two)))

/-- This certificate needs no model oracle and works even if the history
contains requests whose observations were not already forced at installation. -/
theorem reflected (verified : ∀ packet ∈ state.packets, Checks state.context.state packet) :
    Reflected state := by
  intro packet present model valid
  obtain ⟨_,tests,anchors,captures,uses,common,shared⟩ := verified packet present
  refine ⟨⟨?_,?_,?_,?_⟩,?_,?_,?_,?_⟩
  · intro anchor member
    obtain ⟨tracked,fits⟩ := anchors anchor member
    exact ⟨(tracked.sound valid).1,fits_of_edges valid tracked fits⟩
  · intro test member value seen
    obtain ⟨tracked,head⟩ := tests test (List.mem_append_left _ member)
    exact head.sound valid ((tracked.sound valid).2 _ seen)
  · intro first one last two name ref origin
    obtain ⟨tracked,fits,_⟩ := captures first one last two name ref origin
    exact fits_of_edges valid tracked fits
  · intro first one last two name ref other origin another
    obtain ⟨tracked,_,equal⟩ := captures first one last two name ref origin
    exact agrees valid tracked (captures last two last two rfl other another).1 (equal other another)
  · intro test member
    obtain ⟨tracked,head⟩ := tests test (List.mem_append_right _ member)
    exact ⟨(tracked.sound valid).1,fun _ seen => head.sound valid ((tracked.sound valid).2 _ seen)⟩
  · intro entry member
    obtain ⟨tracked,bound⟩ := uses entry member
    exact ⟨(tracked.sound valid).1,fun _ seen => bound.sound valid ((tracked.sound valid).2 _ seen)⟩
  · intro x one y two name actual actual'
    exact agrees valid (uses x one).1 (uses y two).1 (common x one y two name actual actual')
  · intro x one y two name actual ref origin
    exact agrees valid (uses x one).1 (captures y two y two rfl ref origin).1
      (shared x one y two name actual ref origin)

/-- Multiple implementations per role and nonempty associated requests
are allowed. The only dynamic inputs are the execution and its halt. -/
theorem final_of_checks (checked : Checked registry) (path : Reachable registry context root state)
    (halted : ∀ after, ¬ Step registry root state after)
    (separated : Separated registry) (named : Named state.sites)
    (verified : ∀ packet ∈ state.packets, Checks state.context.state packet) :
    Final registry context root state :=
  ⟨checked,path,halted,reflected verified,coherent checked path separated named⟩

end Yulang.GeneralNominalSaturationReflection
