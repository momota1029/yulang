import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveCache583
import Yulang.GeneralDeclarativeI65I74SurfaceRecursiveLeastObservation582

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
open RegularValueTypes

def labelLayer (label : Nat) : Layer Unit (Fin 3 ⊕ Unit) :=
  .record label (.inl retNode) .emptyRecord

def layerOfReturn (label : Nat) : Layer Unit (Fin 3 ⊕ Unit) :=
  .union (.union (labelLayer label) (.union (labelLayer label) .bottom))
    (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom))

def fromKnownCache (a : ValueComponent) : Scheme := ⟨a.graph,expectedCache,itemNode⟩

theorem known_cache_return_layer (a : ValueComponent) :
  bottomInstantiation (fromKnownCache a) (.inl retNode) = layerOfReturn a.nextLabel := by
  rfl

theorem known_cache_item_layer (a : ValueComponent) :
  bottomInstantiation (fromKnownCache a) (.inl itemNode) = layerOfReturn a.nextLabel := by
  rfl

theorem known_cache_rhs_layer (a : ValueComponent) :
  bottomInstantiation (fromKnownCache a) (.inl rhsNode) = labelLayer a.nextLabel := by
  rfl

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582


namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582

open RegularValueTypes

private theorem field_mono (label : Nat) {v w : StructuralBase.Ty Unit}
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

private def redundant (r : StructuralBase.Ty Unit) : StructuralBase.Ty Unit :=
  .union (.union r (.union r .bottom))
    (.union (.inter .bottom .top) (.union (.inter .bottom .top) .bottom))

private theorem redundant_below (r : StructuralBase.Ty Unit) :
    StructuralBase.Subtype rowLe (redundant r) r := by
  have h : StructuralBase.Subtype rowLe (.inter .bottom .top) r :=
    .trans (.interLeft _ _) (.bottom _)
  exact .unionElim (.unionElim (.refl _) (.unionElim (.refl _) (.bottom _)))
    (.unionElim h (.unionElim h (.bottom _)))

private theorem below_redundant (r : StructuralBase.Ty Unit) :
    StructuralBase.Subtype rowLe r (redundant r) :=
  .trans (.unionLeft _ _) (.unionLeft _ _)

private theorem compare_layer (a : ValueComponent) (depth : Nat)
    (forward : StructuralBase.Subtype rowLe
      (observe (bottomInstantiation (fromKnownCache a)) depth (.inl retNode))
      (observe (explicitLoop a.nextLabel) depth ()))
    (reverse : StructuralBase.Subtype rowLe
      (observe (explicitLoop a.nextLabel) depth ())
      (observe (bottomInstantiation (fromKnownCache a)) depth (.inl retNode))) :
    let l := (layerOfReturn a.nextLabel).eval (observe (bottomInstantiation (fromKnownCache a)) depth)
    let r := (explicitLoop a.nextLabel ()).eval (observe (explicitLoop a.nextLabel) depth)
    StructuralBase.Subtype rowLe l r ∧ StructuralBase.Subtype rowLe r l := by
  dsimp only [layerOfReturn,labelLayer,explicitLoop,Layer.eval]
  exact ⟨.trans (redundant_below _) (field_mono _ forward),
    .trans (field_mono _ reverse) (below_redundant _)⟩

theorem coalesced_return_and_loop_agree_at_all_depths (a : ValueComponent) :
    ∀ depth,
    StructuralBase.Subtype rowLe
      (observe (bottomInstantiation (fromKnownCache a)) depth (.inl retNode))
      (observe (explicitLoop a.nextLabel) depth ()) ∧
    StructuralBase.Subtype rowLe
      (observe (explicitLoop a.nextLabel) depth ())
      (observe (bottomInstantiation (fromKnownCache a)) depth (.inl retNode)) := by
  intro depth
  induction depth with
  | zero => exact ⟨.refl _,.refl _⟩
  | succ d ih =>
    simp only [observe,known_cache_return_layer]
    exact compare_layer a d ih.1 ih.2

theorem coalesced_item_observes_exactly_the_independent_loop (a : ValueComponent) :
    Across (bottomInstantiation (fromKnownCache a)) (.inl itemNode) (explicitLoop a.nextLabel) () ∧
      Across (explicitLoop a.nextLabel) () (bottomInstantiation (fromKnownCache a)) (.inl itemNode) := by
  have h : ∀ d, _ := fun d =>
    let ih := coalesced_return_and_loop_agree_at_all_depths a d
    compare_layer a d ih.1 ih.2
  exact ⟨fun d => by simpa only [known_cache_item_layer] using (h d).1,
    fun d => by simpa only [known_cache_item_layer] using (h d).2⟩

theorem actual_solver_gives_the_regular_principal_solution (a : ValueComponent) :
    RegularSolution a (fromKnownCache a) := by
  have solver : RegularSchemeInference.infer rowCheck a.graph originalEdges itemNode =
      some (fromKnownCache a) := by
    rw [RegularSchemeInference.infer,cache_is_independent_of_physical_labels]
    rfl
  have cycle := coalesced_item_observes_exactly_the_independent_loop a
  refine ⟨solver,?_,?_,cycle⟩
  · exact RegularSchemeInference.infer_sound rowCheck rowLe (fun _ _ _ => True.intro)
      a.graph originalEdges itemNode solver (fun _ : Unit => .bottom) (fun _ => .bottom)
  · intro A g val fit depth
    exact .trans (cycle.1 depth) (explicit_loop_is_below_every_admissible_item a g val fit depth)

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
