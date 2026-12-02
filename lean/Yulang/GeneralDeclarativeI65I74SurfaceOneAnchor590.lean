import Yulang.GeneralDeclarativeI65I74SurfaceJointInstances590

/-! An independent normal form for admissibility of a raw recursive
value assignment. One arbitrary regular return type, not a chosen
solver model, is the anchor. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace Joint590

open RegularValueTypes
open Yulang.RigidValueLayers (rigidLayer)

def ReturnClosed (label : Nat) {A : Type} (g : Graph Unit A) (a : A) : Prop :=
  Subtype g rowLe (.record label a .emptyRecord) (g a)

def anchoredGraph (label : Nat) {A : Type} (g : Graph Unit A) (a : A) :
    Graph Unit (A ⊕ Unit)
  | .inl v => (g v).map Sum.inl
  | .inr _ => .record label (.inl a) .emptyRecord

def anchoredPlacement {A : Type} (a : A) (n : Fin 3) : A ⊕ Unit :=
  if n = rhsNode then .inr () else .inl a

theorem anchored_lift_does_not_change_observations (label : Nat) {A : Type}
    (g : Graph Unit A) (a : A) (d : Nat) (v : A) :
    observe (anchoredGraph label g a) d (.inl v) = observe g d v :=
  observe_morphism (anchoredGraph label g a) Sum.inl (fun _ => rfl) d v

theorem one_anchor_yields_a_raw_model_iff_it_absorbs_the_written_record
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : A) :
    RegularNestedModels.Models rowLe a.graph originalEdges
      (anchoredGraph a.nextLabel g v) (anchoredPlacement v) ↔ ReturnClosed a.nextLabel g v := by
  have hret : anchoredPlacement v retNode = .inl v := by
    simp [anchoredPlacement,show retNode ≠ rhsNode by decide]
  have hrhs : anchoredPlacement v rhsNode = .inr () := by simp [anchoredPlacement]
  have hitem : anchoredPlacement v itemNode = .inl v := by
    simp [anchoredPlacement,show itemNode ≠ rhsNode by decide]
  have low : NodeSubtype (anchoredGraph a.nextLabel g v) rowLe (.inr ()) (.inl v) ↔
      ReturnClosed a.nextLabel g v := by
    unfold NodeSubtype ReturnClosed
    change Subtype (anchoredGraph a.nextLabel g v) rowLe
      ((Layer.record a.nextLabel v Layer.emptyRecord).map Sum.inl) ((g v).map Sum.inl) ↔ _
    exact subtype_morphism (anchoredGraph a.nextLabel g v) Sum.inl (fun _ => rfl) _ _
  constructor
  · intro fit
    have h := fit.2 (rhsNode,retNode) (List.mem_cons_self)
    exact low.mp (by simpa only [hret,hrhs] using h)
  · intro h
    constructor
    · intro i rigid
      have hn : i = rhsNode := by
        by_cases e : i = rhsNode
        · exact e
        · exact False.elim (rigid (by simp [ValueComponent.graph,e]))
      subst i
      exact ⟨subtype_refl _,subtype_refl _⟩
    · intro edge mem
      simp only [originalEdges,List.mem_cons,List.not_mem_nil,or_false] at mem
      rcases mem with rfl|rfl|rfl
      · simpa only [hret,hrhs] using low.mpr h
      · rw [hret,hitem]
        exact node_subtype_refl _
      · rw [hret,hitem]
        exact node_subtype_refl _

theorem every_raw_return_absorbs_the_written_record
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges g v) :
    ReturnClosed a.nextLabel g (v retNode) := by
  have rigid : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
  have original := (fit.1 rhsNode rigid).2
  have shaped : Subtype g rowLe (.record a.nextLabel (v retNode) .emptyRecord) (g (v rhsNode)) :=
    original
  exact subtype_trans shaped (fit.2 (rhsNode,retNode) List.mem_cons_self)

theorem every_valid_original_valuation_has_a_joint_one_anchor_representation
    (a : ValueComponent) {A : Type} (g : Graph Unit A) (v : Fin 3 → A)
    (fit : RegularNestedModels.Models rowLe a.graph originalEdges g v) (n : Fin 3) :
    Across g (v n) (anchoredGraph a.nextLabel g (v retNode)) (anchoredPlacement (v retNode) n) ∧
    Across (anchoredGraph a.nextLabel g (v retNode)) (anchoredPlacement (v retNode) n) g (v n) := by
  have same (d : Nat) : observe (anchoredGraph a.nextLabel g (v retNode)) d (.inl (v retNode)) =
      observe g d (v retNode) :=
    anchored_lift_does_not_change_observations _ _ _ _ _
  have hr (d : Nat) : ((anchoredGraph a.nextLabel g (v retNode)) (.inl (v retNode))).eval
      (observe (anchoredGraph a.nextLabel g (v retNode)) d) = (g (v retNode)).eval (observe g d) :=
    same (d+1)
  have all : n = retNode ∨ n = rhsNode ∨ n = itemNode := by
    have p := n.isLt
    have k : n.val = 0 ∨ n.val = 1 ∨ n.val = 2 := by omega
    exact k.imp Fin.ext (fun x => x.imp Fin.ext Fin.ext)
  rcases all with rfl|rfl|rfl
  · constructor <;> intro d <;> rw [show anchoredPlacement (v retNode) retNode = .inl (v retNode) from rfl,hr]
    all_goals exact .refl _
  · have rigid : a.graph rhsNode ≠ .var := by simp [ValueComponent.graph]
    obtain ⟨a₀,a₁⟩ := fit.1 rhsNode rigid
    constructor <;> intro d
    · have z := a₀ d
      change StructuralBase.Subtype rowLe ((g (v rhsNode)).eval (observe g d))
        (.record a.nextLabel (observe g d (v retNode)) .emptyRecord) at z
      simpa only [anchoredPlacement,ite_true,anchoredGraph,Layer.eval,same] using z
    · have z := a₁ d
      change StructuralBase.Subtype rowLe (.record a.nextLabel (observe g d (v retNode)) .emptyRecord)
        ((g (v rhsNode)).eval (observe g d)) at z
      simpa only [anchoredPlacement,ite_true,anchoredGraph,Layer.eval,same] using z
  · have ir := fit.2 (itemNode,retNode) (by simp [originalEdges])
    have ri := fit.2 (retNode,itemNode) (by simp [originalEdges])
    constructor <;> intro d
    · rw [show anchoredPlacement (v retNode) itemNode = .inl (v retNode) from rfl,hr]
      exact ir d
    · rw [show anchoredPlacement (v retNode) itemNode = .inl (v retNode) from rfl,hr]
      exact ri d

end Joint590
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
