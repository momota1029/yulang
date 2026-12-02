import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePrincipalGoal582

/-! An independent reference comparison for the unary record fragment.
No assertion here connects the executable solver or a source tape to
this type, and the frozen solver goal is not proved in its freeze round. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open Yulang.RegularValueTypes (Graph Layer observe NodeSubtype)
open Yulang.RigidValueLayers (rigidLayer)

private theorem one_field_covariant (label : Nat) {v w : StructuralBase.Ty Unit}
    (below : StructuralBase.Subtype rowLe v w) :
    StructuralBase.Subtype rowLe (.record label v .emptyRecord) (.record label w .emptyRecord) := by
  apply StructuralBase.Subtype.record (.field .empty) (.field .empty)
  · intro k expected known
    by_cases e : k = label
    · exact ⟨v,by simp [StructuralBase.Ty.lookup,e]⟩
    · simp [StructuralBase.Ty.lookup,e] at known
  · intro k actual expected hasV hasW
    by_cases e : k = label
    · simp [StructuralBase.Ty.lookup,e] at hasV hasW
      simpa [←hasV,←hasW] using below
    · simp [StructuralBase.Ty.lookup,e] at hasV

theorem explicit_loop_satisfies_unmodified_component (a : ValueComponent) :
    RegularNestedModels.Models rowLe a.graph originalEdges (explicitLoop a.nextLabel)
      (fun _ => ()) := by
  constructor
  · intro node rigid
    have n : node = rhsNode := by
      by_cases same : node = rhsNode
      · exact same
      · exact False.elim (rigid (by simp [ValueComponent.graph,same]))
    subst node
    exact ⟨Yulang.RegularValueTypes.subtype_refl _,Yulang.RegularValueTypes.subtype_refl _⟩
  · intro edge _
    exact Yulang.RegularValueTypes.node_subtype_refl _

theorem explicit_loop_is_below_every_admissible_return (a : ValueComponent)
    {A : Type} (h : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges h v) :
    Across (explicitLoop a.nextLabel) () h (v retNode) := by
  have law : ∀ depth, StructuralBase.Subtype rowLe
      (.record a.nextLabel (observe h depth (v retNode)) .emptyRecord)
      ((h (v retNode)).eval (observe h depth)) := by
    intro d
    have rigid : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
    have reverse := (fit.1 rhsNode rigid).2 d
    have bound := fit.2 (rhsNode,retNode) (by simp [originalEdges]) d
    have typed :
        StructuralBase.Subtype rowLe
          (.record a.nextLabel (observe h d (v retNode)) .emptyRecord)
          ((h (v rhsNode)).eval (observe h d)) := by
      simpa [Yulang.RegularValueTypes.At,ValueComponent.graph,rigidLayer,Layer.map,Layer.eval,NestedValueSolver.recordType]
        using reverse
    exact .trans typed bound
  intro depth
  induction depth with
  | zero => exact law 0
  | succ n ih =>
    apply StructuralBase.Subtype.trans _ (law (n+1))
    change StructuralBase.Subtype rowLe
      (.record a.nextLabel (observe (explicitLoop a.nextLabel) (n+1) ()) .emptyRecord)
      (.record a.nextLabel (observe h (n+1) (v retNode)) .emptyRecord)
    exact one_field_covariant _ ih

theorem explicit_loop_is_below_every_admissible_item (a : ValueComponent)
    {A : Type} (h : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges h v) :
    Across (explicitLoop a.nextLabel) () h (v itemNode) := by
  intro depth
  exact .trans (explicit_loop_is_below_every_admissible_return a h v fit depth)
    (fit.2 (retNode,itemNode) (by simp [originalEdges]) depth)

/-- The lossy "any" assignment is still a legitimate model of the
raw component. It is not an independently selected principal answer. -/
def anyReturnGraph (label : Nat) : Graph Unit Bool
  | false => .top
  | true => .record label false .emptyRecord

def anyReturnVal (n : Fin 3) : Bool := decide (n = rhsNode)

theorem lossy_return_still_satisfies_unchanged_edges (a : ValueComponent) :
    RegularNestedModels.Models rowLe a.graph originalEdges (anyReturnGraph a.nextLabel)
      anyReturnVal := by
  constructor
  · intro node rigid
    have n : node = rhsNode := by
      by_cases same : node = rhsNode
      · exact same
      · exact False.elim (rigid (by simp [ValueComponent.graph,same]))
    subst node
    exact ⟨Yulang.RegularValueTypes.subtype_refl _,Yulang.RegularValueTypes.subtype_refl _⟩
  · intro edge mem depth
    simp only [originalEdges,List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact .top _
    · exact .refl _
    · exact .refl _

theorem lossy_any_is_not_below_the_valid_recursive_item (a : ValueComponent) :
    ¬ Across (anyReturnGraph a.nextLabel) (anyReturnVal itemNode)
      (explicitLoop a.nextLabel) () := by
  intro bad
  have h := bad 0
  exact StructuralBase.top_not_record (.field .empty) h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
