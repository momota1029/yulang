import Yulang.GeneralDeclarativeI65I74SurfaceA2I134OriginalRowDecision659

open Yulang
open C659
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C660
abbrev Val := RegularVal635
abbrev State := RegularInferenceModel.State Unit
abbrev regularLabel := Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.labelKey

/-- Use a guarded block, not a fresh opaque atom for a cycle. This
interpretation is only for the certified single labelled back-edge. -/
def itemState (g : I121.FreshGraph) : State :=
  .block [.record g.field (.inl 0) .emptyRecord] 0

def regularRecord (label : String) (g : I121.FreshGraph) : Val :=
  .record (regularLabel label) (itemState g) .emptyRecord

def hasWrittenBackEdge (g : I121.FreshGraph) : Prop :=
  (⟨g.actualItem,g.actualItem,some g.field⟩ : I121.Edge) ∈ g.edges

instance (g : I121.FreshGraph) : Decidable (hasWrittenBackEdge g) := by
  unfold hasWrittenBackEdge
  infer_instance

theorem item_unfolds_as_same_record (g : I121.FreshGraph) :
    RegularInferenceModel.graph Unit (itemState g) =
      .record g.field (itemState g) .emptyRecord := rfl

def sourceRecordView (g : I121.FreshGraph) (s : Shape) : Option Val :=
  match s with
  | .record label (.cycle id) =>
    if id = g.actualItem ∧ hasWrittenBackEdge g then some (regularRecord label g) else none
  | _ => none

theorem source_record_view_exact660 (g : I121.FreshGraph) (s : Shape) (v : Val) :
    sourceRecordView g s = some v ↔
      ∃ l, s = .record l (.cycle g.actualItem) ∧ hasWrittenBackEdge g ∧ v = regularRecord l g := by
  constructor
  · intro h
    cases s with
    | nominal _ => simp [sourceRecordView] at h
    | list _ => simp [sourceRecordView] at h
    | cycle _ => simp [sourceRecordView] at h
    | record label inner =>
      cases inner with
      | nominal _ => simp [sourceRecordView] at h
      | list _ => simp [sourceRecordView] at h
      | record _ _ => simp [sourceRecordView] at h
      | cycle n =>
        by_cases guard : n = g.actualItem ∧ hasWrittenBackEdge g
        · have eq : regularRecord label g = v := by simpa [sourceRecordView,guard] using h
          exact ⟨label,by rw [guard.1],guard.2,eq.symm⟩
        · simp [sourceRecordView,guard] at h
  · rintro ⟨l,rfl,has,rfl⟩
    simp [sourceRecordView,has]

/-- Restrict the demand to the single written field and one variable.
That variable is instantiated by the actual captured item at [0]. -/
def demandRecordView (g : I121.FreshGraph) (s : Shape) (h : HeadRead) : Option Val :=
  match h.head.first with
  | .record label (.var binder) =>
    match capForWhere h s with
    | [cap] =>
      if cap.name = binder ∧ cap.path = [0] then sourceRecordView g (.record label cap.shape)
      else none
    | _ => none
  | _ => none

theorem matching_capture_recovers_regular_view660 (g : I121.FreshGraph) (h : HeadRead)
    (label binder : String) (w : h.head.first = .record label (.var binder))
    (back : hasWrittenBackEdge g) :
    let s := Shape.record label (.cycle g.actualItem)
    sourceRecordView g s = some (regularRecord label g) ∧
      demandRecordView g s h = some (regularRecord label g) := by
  simp [sourceRecordView,demandRecordView,capForWhere,w,captured,back]

theorem independent_prelude_back_edge660 {files : List OriginalFile}
    {q : OriginalOccurrence} {p : PreludePacket} (auth : PreludeOriginWritten files q p) :
    hasWrittenBackEdge p.graph := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,g⟩ := auth
  obtain ⟨_,_,_,item,_,fld,_,_,_,_,edges⟩ := g.2.2.2
  unfold hasWrittenBackEdge
  rw [item,fld,edges]
  exact List.mem_cons_of_mem _ List.mem_cons_self

#print axioms item_unfolds_as_same_record
#print axioms source_record_view_exact660
#print axioms matching_capture_recovers_regular_view660
#print axioms independent_prelude_back_edge660
end C660

open C660
open Yulang
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C660

theorem wrong_capture_label_rejected660 (g : I121.FreshGraph) (h : HeadRead)
    (actual written binder : String) (w : h.head.first = .record written (.var binder))
    (different : written ≠ actual) :
    demandRecordView g (.record actual (.cycle g.actualItem)) h = none := by
  simp [demandRecordView,capForWhere,captured,w,different]

theorem wrong_cycle_number_rejected660 (g : I121.FreshGraph) (label : String) (n : Nat)
    (h : n ≠ g.actualItem) :
    sourceRecordView g (.record label (.cycle n)) = none := by
  simp [sourceRecordView,h]

theorem absent_labelled_back_edge_rejected660 (g : I121.FreshGraph) (label : String)
    (h : ¬ hasWrittenBackEdge g) :
    sourceRecordView g (.record label (.cycle g.actualItem)) = none := by
  simp [sourceRecordView,h]

/-- The local construction is not a constant map to an arbitrary
regular value: distinct source labels at this layer give distinct
record constructors. This is a syntactic witness, not a claim about
language-wide label resolution. -/
theorem different_written_label_gives_different_view660 (g : I121.FreshGraph)
    {x y : String} (different : regularLabel x ≠ regularLabel y) :
    regularRecord x g ≠ regularRecord y g := by
  intro equal
  exact different ((RegularValueTypes.Layer.record.inj equal).1)

#print axioms wrong_capture_label_rejected660
#print axioms wrong_cycle_number_rejected660
#print axioms absent_labelled_back_edge_rejected660
#print axioms different_written_label_gives_different_view660
end C660

open Yulang
open C659 C660
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119

namespace C660

/-- A required-field observation of finite layers, including lattice cuts.
Bottom vacuously meets every such requirement; top meets none. -/
def requiresField {Row : Type} (l : Nat) : StructuralBase.Ty Row → Prop
  | .bottom => True
  | .union a b => requiresField l a ∧ requiresField l b
  | .inter a b => requiresField l a ∨ requiresField l b
  | .record n v tail => ((StructuralBase.Ty.record n v tail).lookup l).isSome = true
  | _ => False

theorem requires_record_lookup {Row : Type} {t : StructuralBase.Ty Row}
    (h : StructuralBase.IsRecord t) (l : Nat) :
    requiresField l t ↔ (t.lookup l).isSome = true := by
  cases h <;> simp [requiresField,StructuralBase.Ty.lookup]

theorem subtype_preserves_field_demand {Row : Type} {le : Row → Row → Prop}
    {a b : StructuralBase.Ty Row} (h : StructuralBase.Subtype le a b) (l : Nat) :
    requiresField l b → requiresField l a := by
  induction h with
  | refl _ => exact id
  | trans _ _ a b => exact a ∘ b
  | bottom _ => exact fun _ => trivial
  | top _ => exact False.elim
  | unionLeft _ _ => exact And.left
  | unionRight _ _ => exact And.right
  | unionElim _ _ a b => exact fun w => ⟨a w,b w⟩
  | interLeft _ _ => exact Or.inl
  | interRight _ _ => exact Or.inr
  | interIntro _ _ a b => exact fun w => w.elim a b
  | pair _ _ _ _ => exact False.elim
  | variant _ _ => exact False.elim
  | arrow _ _ _ _ _ _ => exact False.elim
  | record src tgt width _ _ =>
    intro req
    obtain ⟨value,found⟩ := Option.isSome_iff_exists.mp ((requires_record_lookup tgt l).mp req)
    obtain ⟨other,actual⟩ := width l value found
    exact (requires_record_lookup src l).mpr (Option.isSome_iff_exists.mpr ⟨other,actual⟩)

/-- At finite depth zero the outer record fields are still visible.
Different outer labels cannot be equated by any recursive unfolding
of their children or by a lattice cut. -/
theorem regular_record_label_not_equivalent660 (g : I121.FreshGraph)
    {x y : String} (different : regularLabel x ≠ regularLabel y) :
    ¬ RegularInferenceModel.Equivalent (Row := Unit) (fun _ _ => True) (regularRecord x g) (regularRecord y g) := by
  intro equal
  have h := equal.1 0
  change StructuralBase.Subtype (fun _ _ : Unit => True)
    (.record (regularLabel x) .bottom .emptyRecord)
    (.record (regularLabel y) .bottom .emptyRecord) at h
  have b : requiresField (regularLabel y)
      (.record (regularLabel y) .bottom .emptyRecord : StructuralBase.Ty Unit) := by
    simp [requiresField]
  have a := subtype_preserves_field_demand h (regularLabel y) b
  simp [requiresField,StructuralBase.Ty.lookup,Ne.symm different] at a

#print axioms subtype_preserves_field_demand
#print axioms regular_record_label_not_equivalent660
end C660
