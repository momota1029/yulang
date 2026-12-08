import Yulang.I145RowGraphRelationC697

/-! Any concrete Common parameter, including a nested regular block or a
legacy graph, can be transported through a row map. The proof constructs
an actual finite graph, not a semantic oracle or an infinite type. -/
namespace Yulang.I145.C697.RowSymmetry

open Common (Row)
open CommonSyntax (Layer State Graph ofOldLayer)

abbrev G : Graph Row (State Row) := CommonSyntax.graph Row
abbrev Old := RegularInferenceModel.State Row
def old : Graph Row Old := fun s => ofOldLayer (RegularInferenceModel.graph Row s)

theorem oldLayer_mapped (l : RegularValueTypes.Layer Row α) (f : α → β) :
    ofOldLayer (l.map f) = (ofOldLayer l).map f := by
  induction l <;> simp [RegularValueTypes.Layer.map,Layer.map,ofOldLayer, *]

theorem old_block_graph (body : List (RegularValueTypes.Layer Row (Nat ⊕ Old))) (i : Nat) :
    old (.block body i) = ((body.map ofOldLayer)[i]?.getD .bottom).map
      (Sum.elim (RegularInferenceModel.State.block body) id) := by
  unfold old RegularInferenceModel.graph
  rw [oldLayer_mapped,List.getElem?_map]
  cases same : body[i]? <;> rfl

theorem transport_old (f : Row → Row) (s : Old) :
    ∃ t : State Row, GraphPair f old G s t := by
  let R := GraphPair f old G
  apply RegularInferenceModel.State.rec
    (motive_1 := fun s => ∃ t : State Row, R s t)
    (motive_2 := fun l => ∃ r : Layer Row (State Row), Moves f R (ofOldLayer l) r)
    (motive_3 := fun xs => ∃ ys : List (Layer Row (Nat ⊕ State Row)),
      Parallel (Moves f (RefPair R)) (xs.map ofOldLayer) ys)
    (motive_4 := fun l => ∃ r : Layer Row (Nat ⊕ State Row), Moves f (RefPair R) (ofOldLayer l) r)
    (motive_5 := fun a => ∃ b : Nat ⊕ State Row, RefPair R a b)
  case node =>
    intro a h
    obtain ⟨b,view⟩ := h
    exact ⟨.node b,node_link old G _ _ rfl rfl view⟩
  case block =>
    intro body root h
    obtain ⟨moved,link⟩ := h
    exact ⟨.block moved root,block_link old G (.block body) (.block moved)
      _ _ (old_block_graph body) (fun _ => rfl) link root⟩
  all_goals
    intros
    first
    | exact ⟨_,.base _⟩
    | exact ⟨_,.bottom⟩
    | exact ⟨_,.top⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.union one two⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.inter one two⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.pair one two⟩
    | exact ⟨_,.emptyRecord⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.record _ one two⟩
    | rename_i h₁
      obtain ⟨_,one⟩ := h₁
      exact ⟨_,.variant _ one⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.arrow _ _ one two⟩
    | exact ⟨_,.nil⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.cons one two⟩
    | exact ⟨_,.ordinal _⟩
    | rename_i h₁
      obtain ⟨_,one⟩ := h₁
      exact ⟨_,.external one⟩

theorem transport_state (f : Row → Row) (s : State Row) :
    ∃ t : State Row, GraphPair f G G s t := by
  let R := GraphPair f G G
  apply CommonSyntax.State.rec
    (motive_1 := fun s => ∃ t : State Row, R s t)
    (motive_2 := fun l => ∃ r : Layer Row (State Row), Moves f R l r)
    (motive_3 := fun xs => ∃ ys : List (Layer Row (Nat ⊕ State Row)),
      Parallel (Moves f (RefPair R)) xs ys)
    (motive_4 := fun l => ∃ r : Layer Row (Nat ⊕ State Row), Moves f (RefPair R) l r)
    (motive_5 := fun a => ∃ b : Nat ⊕ State Row, RefPair R a b)
  case node =>
    intro a h
    obtain ⟨b,view⟩ := h
    exact ⟨.node b,node_link G G _ _ rfl rfl view⟩
  case block =>
    intro body root h
    obtain ⟨moved,link⟩ := h
    exact ⟨.block moved root,block_link G G (.block body) (.block moved)
      _ _ (fun _ => rfl) (fun _ => rfl) link root⟩
  case legacy =>
    intro a
    obtain ⟨b,h⟩ := transport_old f a
    refine ⟨b,fun d => ?_⟩
    rw [CommonSyntax.observe_morphism old G State.legacy (fun _ => rfl)]
    exact h d
  all_goals
    intros
    first
    | exact ⟨_,.base _⟩
    | exact ⟨_,.bottom⟩
    | exact ⟨_,.top⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.union one two⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.inter one two⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.pair one two⟩
    | exact ⟨_,.emptyRecord⟩
    | exact ⟨_,.exactEmpty⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.record _ one two⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.recordDefault _ one two⟩
    | rename_i h₁
      obtain ⟨_,one⟩ := h₁
      exact ⟨_,.variant _ one⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.arrow _ _ one two⟩
    | rename_i h₁
      obtain ⟨_,one⟩ := h₁
      exact ⟨_,.mask _ one⟩
    | exact ⟨_,.nil⟩
    | rename_i h₁ h₂
      obtain ⟨_,one⟩ := h₁
      obtain ⟨_,two⟩ := h₂
      exact ⟨_,.cons one two⟩
    | exact ⟨_,.ordinal _⟩
    | rename_i h₁
      obtain ⟨_,one⟩ := h₁
      exact ⟨_,.external one⟩

def TyPair (f : Row → Row) (a b : Common.Ty) : Prop :=
  ∀ depth, Common.observeTy depth b = finite f (Common.observeTy depth a)

theorem transport_type (f : Row → Row) (a : Common.Ty) :
    ∃ b : Common.Ty, TyPair f a b := by
  obtain ⟨t,same⟩ := transport_state f (.node a)
  exact ⟨G t,fun d => same (d+1)⟩

theorem subtype_pair (f : Row → Row) (inv : ∀ r, f (f r) = r)
    (order : ∀ a b, Common.rowLe (f a) (f b) ↔ Common.rowLe a b)
    {a a' b b' : Common.Ty} (first : TyPair f a a') (last : TyPair f b b') :
    Common.Subtype a' b' ↔ Common.Subtype a b := by
  constructor <;> intro h d
  · have moved := h d
    change CommonFinite.ProducerLe Common.rowLe (Common.observeTy d a') (Common.observeTy d b') at moved
    rw [first d,last d] at moved
    exact (CommonFinite.producerLe_iff_probe _ _).mpr (fun rank =>
      (producer_pair f inv order rank _ _).mp ((CommonFinite.producerLe_iff_probe _ _).mp moved rank))
  · change CommonFinite.ProducerLe Common.rowLe (Common.observeTy d a') (Common.observeTy d b')
    rw [first d,last d]
    refine (CommonFinite.producerLe_iff_probe _ _).mpr (fun rank => ?_)
    exact (producer_pair f inv order rank _ _).mpr ((CommonFinite.producerLe_iff_probe _ _).mp (h d) rank)
where
  producer_pair f inv order rank x y :
      (∀ e o, CommonFinite.ProbeAt Common.rowLe rank e (finite f y) o →
        CommonFinite.ProbeAt Common.rowLe rank e (finite f x) o) ↔
      (∀ e o, CommonFinite.ProbeAt Common.rowLe rank e y o →
        CommonFinite.ProbeAt Common.rowLe rank e x o) := by
    have h := finite_order f inv order rank x y
    rw [CommonFinite.producerLeAt_iff_probe,CommonFinite.producerLeAt_iff_probe] at h
    exact h

end Yulang.I145.C697.RowSymmetry
