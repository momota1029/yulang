import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Run601

/-! The actual finite §10.21 run has two physically different ingress
layouts. Remember the local entry and its raw source ports before
packing into the semantic type. This is not a receipt of inspection. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
open SurfaceA1Goal570 (RecBinder labelKey rhsType returned itemType)
open S4
open CommonNominalFullCarrier (Ty)

inductive FieldLayout where
  | unaliased (i : Nat)
  | aliased (i q : Nat)
  deriving DecidableEq, Repr

def FieldLayout.ports : FieldLayout → List Nat
  | .unaliased i => [returned i,rhsType i]
  | .aliased i q => [returned i,rhsType i,itemType q]

def FieldLayout.entry : FieldLayout → Nat
  | .unaliased _ => 0
  | .aliased _ _ => 2

def FieldLayout.orderedEdges : FieldLayout → List (Nat × Nat)
  | .unaliased i => [(rhsType i,returned i)]
  | .aliased i q => [(rhsType i,returned i),(returned i,itemType q),(itemType q,returned i)]

def FieldLayout.body (layout : FieldLayout) (l : Nat) (p : Ty) : List Kernel.NLayer :=
  match layout with
  | .unaliased _ => Kernel.twoBody l p
  | .aliased _ _ => Kernel.threeBody l p .bottom

def layoutFor (s : Scheme) (i : Nat) : FieldLayout :=
  if activeAt s i then .aliased i s.originalPrefix.callOwner else .unaliased i

def FieldLayout.packed (layout : FieldLayout) (l : Nat) (p : Ty) : Ty :=
  Kernel.pack (layout.body l p) layout.entry

theorem physical_layout_has_unique_original_ports (layout : FieldLayout) :
    layout.ports.Nodup := by
  cases layout <;> simp [FieldLayout.ports,returned,rhsType,itemType] <;> omega

theorem packed_type_equality_does_not_distinguish_original_return_and_call_item
    (i q l : Nat) (p : Ty) :
    (FieldLayout.aliased i q).ports[0]? = some (returned i) ∧
    (FieldLayout.aliased i q).ports[2]? = some (itemType q) ∧
    returned i ≠ itemType q ∧
    Kernel.pack ((FieldLayout.aliased i q).body l p) 0 =
      Kernel.pack ((FieldLayout.aliased i q).body l p) 2 := by
  refine ⟨rfl,rfl,?_,Kernel.actual_three_packed_return_and_item_share_the_layer l p .bottom⟩
  simp [returned,itemType] <;> omega

private theorem unaliased_layout_exact
    {s : Scheme} {i : Nat} {r : RecBinder}
    (base : (rhsType i,returned i) ∈ s.originalPrefix.edges)
    (inactive : activeAt s i = false) (p : Ty) :
    runFieldReturn s i r p = some ((layoutFor s i).packed (labelKey r.field) p) ∧
    ∀ e ∈ (layoutFor s i).orderedEdges, e ∈ s.originalPrefix.edges := by
  have solved :=
    (Kernel.actual_solver_emits_literal_packed_templates (labelKey r.field)
      (fun _ => p) (fun _ => .bottom)).1
  exact ⟨by simpa [runFieldReturn,base,inactive,layoutFor,FieldLayout.packed,
      FieldLayout.body,FieldLayout.entry] using solved,
    by simpa [layoutFor,inactive,FieldLayout.orderedEdges] using base⟩

private theorem aliased_layout_exact
    {s : Scheme} {i : Nat} {r : RecBinder}
    (base : (rhsType i,returned i) ∈ s.originalPrefix.edges)
    (active : activeAt s i = true)
    (edges : (returned i,itemType s.originalPrefix.callOwner) ∈ s.originalPrefix.edges ∧
      (itemType s.originalPrefix.callOwner,returned i) ∈ s.originalPrefix.edges) (p : Ty) :
    runFieldReturn s i r p = some ((layoutFor s i).packed (labelKey r.field) p) ∧
    ∀ e ∈ (layoutFor s i).orderedEdges, e ∈ s.originalPrefix.edges := by
  have solved :=
    (Kernel.actual_solver_emits_literal_packed_templates (labelKey r.field)
      (fun _ => .bottom) (fun j => if j = 0 then p else .bottom)).2
  exact ⟨by simpa [runFieldReturn,base,active,edges,layoutFor,FieldLayout.packed,
      FieldLayout.body,FieldLayout.entry] using solved,
    by simp [layoutFor,active,FieldLayout.orderedEdges,base,edges]⟩

theorem actual_authored_field_run_replays_its_stamped_layout_and_raw_edges
    {f : File} {q : Nat} {c : Call} {s : Scheme} {i : Nat} {r : RecBinder}
    (pre : S2.ExactPrefix f q c s.originalPrefix) (choice : ExactItemRead f q c s.item)
    (orig : OriginRec f i r) (p : Ty) :
    runFieldReturn s i r p = some ((layoutFor s i).packed (labelKey r.field) p) ∧
    ∀ e ∈ (layoutFor s i).orderedEdges, e ∈ s.originalPrefix.edges := by
  have base := (pre.2.2.2.2.1 (rhsType i,returned i)).mpr (Or.inl ⟨i,r,orig,rfl⟩)
  cases ci : s.item with
  | named j n t => exact unaliased_layout_exact base (by simp [activeAt,ci]) p
  | recursive j rr =>
    by_cases atChosen : i = j
    · subst j
      rw [ci] at choice
      obtain ⟨written,earlier,a,op⟩ := choice
      have one := rec_at_position_has_a_unique_binder orig written
      subst rr
      have eq₁ := (pre.2.2.2.2.1 (returned i,itemType q)).mpr
        (Or.inr ⟨i,r,r.name,a,earlier,orig,op,rfl,Or.inl rfl⟩)
      have eq₂ := (pre.2.2.2.2.1 (itemType q,returned i)).mpr
        (Or.inr ⟨i,r,r.name,a,earlier,orig,op,rfl,Or.inr rfl⟩)
      exact aliased_layout_exact base (by simp [activeAt,ci]) (by rw [pre.1]; exact ⟨eq₁,eq₂⟩) p
    · exact unaliased_layout_exact base (by simp [activeAt,ci,atChosen]) p

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S5
