import Yulang.I143PairVariance678

/-! Review lemma for the next checked extractor: arbitrary finite ordered
pair trees admit finite extremal tests if each leaf has an attainable
maximum. No leaf witnesses, binders, or row captures are reordered. -/
namespace Yulang.I143.C678.PairTreeExtrema

open Common (Ty Subtype Equivalent pair)
open CommonEffectUniversalArms (union_le_iff)

universe u
variable {ι : Type u}

def imageJoin (f : ι → Ty) (first : ι) : List ι → Ty
  | [] => f first
  | i :: rest => .union (f first) (imageJoin f i rest)

theorem imageJoin_le (f : ι → Ty) (first : ι) (more : List ι) (out : Ty) :
    Subtype (imageJoin f first more) out ↔ ∀ i ∈ first :: more, Subtype (f i) out := by
  induction more generalizing first with
  | nil => simp [imageJoin]
  | cons i more ih =>
    simp only [imageJoin, union_le_iff, ih, List.mem_cons, forall_eq_or_imp]

theorem imageJoin_pair (f g : ι → Ty) (first : ι) (more : List ι) :
    Equivalent (imageJoin (fun i => pair (f i) (g i)) first more)
      (pair (imageJoin f first more) (imageJoin g first more)) := by
  induction more generalizing first with
  | nil => exact Common.equivalent_refl _
  | cons i more ih =>
    change Equivalent (.union (pair (f first) (g first)) (imageJoin (fun i => pair (f i) (g i)) i more))
      (pair (.union (f first) (imageJoin f i more)) (.union (g first) (imageJoin g i more)))
    have grouped := CommonCanonicalShapes.pair_union_group (f first) (g first)
      (imageJoin f i more) (imageJoin g i more)
    exact ⟨Common.subtype_trans (Common.common_union_mono (Common.subtype_refl _) (ih i).1) grouped.1,
      Common.subtype_trans grouped.2 (Common.common_union_mono (Common.subtype_refl _) (ih i).2)⟩

inductive Tree (ι : Type u) where
  | leaf (f : ι → Ty) (witness : ι) (largest : ∀ i, Subtype (f i) (f witness))
  | branch (left right : Tree ι)

namespace Tree

def eval : Tree ι → ι → Ty
  | .leaf f _ _, i => f i
  | .branch l r, i => pair (l.eval i) (r.eval i)

def maximum : Tree ι → Ty
  | .leaf f witness _ => f witness
  | .branch l r => pair l.maximum r.maximum

def indices : Tree ι → List ι
  | .leaf _ witness _ => [witness]
  | .branch l r => l.indices ++ r.indices

theorem indices_nonempty (t : Tree ι) : t.indices ≠ [] := by
  induction t with
  | leaf => simp [indices]
  | branch l r hl _ => simp [indices,hl]

theorem pointwise (t : Tree ι) (i : ι) : Subtype (t.eval i) t.maximum := by
  induction t with
  | leaf _ _ largest => exact largest i
  | branch _ _ hl hr => exact (Common.common_pair_iff _ _ _ _).mpr ⟨hl,hr⟩

theorem glued (t : Tree ι) (first : ι) (more : List ι)
    (cover : t.indices ⊆ first :: more) :
    Equivalent (imageJoin t.eval first more) t.maximum := by
  induction t with
  | leaf f witness largest =>
    exact ⟨(imageJoin_le f first more (f witness)).mpr (fun i _ => largest i),
      (imageJoin_le f first more (imageJoin f first more)).mp (Common.subtype_refl _)
        witness (cover (by simp [indices]))⟩
  | branch l r hl hr =>
    have lsub : l.indices ⊆ first :: more := fun i hi =>
      cover (by exact List.mem_append_left _ hi)
    have rsub : r.indices ⊆ first :: more := fun i hi =>
      cover (by exact List.mem_append_right _ hi)
    have le := hl lsub
    have re := hr rsub
    have together := imageJoin_pair l.eval r.eval first more
    exact ⟨Common.subtype_trans together.1 ((Common.common_pair_iff _ _ _ _).mpr ⟨le.1,re.1⟩),
      Common.subtype_trans ((Common.common_pair_iff _ _ _ _).mpr ⟨le.2,re.2⟩) together.2⟩

/-- All quantitative correlations between leaves are retained: only the
ordered pair observation operation is used to combine their extrema. -/
theorem finite_tests (t : Tree ι) (out : Ty) :
    (∀ i ∈ t.indices, Subtype (t.eval i) out) ↔ Subtype t.maximum out := by
  cases hi : t.indices with
  | nil => exact False.elim (t.indices_nonempty hi)
  | cons first more =>
    have eq := t.glued first more (by rw [hi]; exact fun _ h => h)
    exact (imageJoin_le _ _ _ _).symm.trans
      ⟨fun h => Common.subtype_trans eq.2 h, fun h => Common.subtype_trans eq.1 h⟩

theorem universal (t : Tree ι) (out : Ty) :
    (∀ i, Subtype (t.eval i) out) ↔ Subtype t.maximum out :=
  ⟨fun h => (t.finite_tests out).mp (fun i _ => h i),
    fun h i => Common.subtype_trans (t.pointwise i) h⟩

end Tree
/-- A concrete, constructive domain for the future matcher. The
continuation result and rows already refer to the captured outer scope. -/
inductive CapturedTree where
  | rigidPayload
  | continuation (incoming outgoing : Common.Row) (result : Ty)
  | fixed (captured : Ty)
  | orderedPair (left right : CapturedTree)

def CapturedTree.toTree : CapturedTree → Tree Ty
  | .rigidPayload => .leaf (fun a => a) .top CommonEffectTypeNormalisation.subtype_top
  | .continuation incoming outgoing result =>
    .leaf (fun a => Common.arrow a incoming result outgoing) .bottom (fun _ =>
      (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
        ⟨CommonEffectTypeNormalisation.bottom_subtype _, Common.rowLe_refl _,
          Common.subtype_refl _,Common.rowLe_refl _⟩)
  | .fixed x => .leaf (fun _ => x) .top (fun _ => Common.subtype_refl _)
  | .orderedPair l r => .branch l.toTree r.toTree

theorem CapturedTree.test_extrema (t : CapturedTree) :
    t.toTree.indices ⊆ [(.top : Ty), .bottom] := by
  induction t with
  | rigidPayload | continuation | fixed =>
    intro i hi
    simp [CapturedTree.toTree,Tree.indices] at hi
    simp [hi]
  | orderedPair _ _ hl hr =>
    intro i hi
    cases List.mem_append.mp hi with
    | inl h => exact hl h
    | inr h => exact hr h

/-- Arbitrarily deep ordered pair trees in this fragment need just two
global checks, not one branch for each combination of rigid choices. -/
theorem CapturedTree.two_tests (t : CapturedTree) (out : Ty) :
    (∀ i, Subtype (t.toTree.eval i) out) ↔
      Subtype (t.toTree.eval .top) out ∧ Subtype (t.toTree.eval .bottom) out := by
  constructor
  · intro h
    exact ⟨h _,h _⟩
  · rintro ⟨a,b⟩
    apply (t.toTree.universal out).mpr
    apply (t.toTree.finite_tests out).mp
    intro i hi
    have ht := t.test_extrema hi
    simp at ht
    exact ht.elim (fun h => h ▸ a) (fun h => h ▸ b)

private def mark : Common.Occurrence := (19,[0])
private def varying : Ty → Common.Row
  | .top | .bottom => Common.rowEmpty
  | _ => fun o => o = mark
private def payloadType : Ty := .base .bool
private def varyingPair (a : Ty) : Ty :=
  pair a (Common.arrow a Common.rowEmpty payloadType (varying a))
private def bound : Ty :=
  pair .top (Common.arrow .bottom Common.rowEmpty payloadType Common.rowEmpty)

private theorem pure_extremum (a : Ty) (pure : varying a = Common.rowEmpty) :
    Subtype (varyingPair a) bound := by
  apply (Common.common_pair_iff _ _ _ _).mpr
  refine ⟨CommonEffectTypeNormalisation.subtype_top _,?_⟩
  apply (Common.common_arrow_iff _ _ _ _ _ _ _ _).mpr
  refine ⟨CommonEffectTypeNormalisation.bottom_subtype _, Common.rowLe_refl _,
    Common.subtype_refl _,?_⟩
  rw [pure]
  exact Common.rowLe_refl _

/-- If the continuation row depends on the rigid source value, the same
two displayed extrema can both pass even though an interior value fails.
This example is outside the captured-row fragment, not a failure of it. -/
theorem varying_row_breaks_two_tests :
    Subtype (varyingPair .top) bound ∧ Subtype (varyingPair .bottom) bound ∧
      ¬ (∀ a, Subtype (varyingPair a) bound) := by
  refine ⟨pure_extremum _ rfl,pure_extremum _ rfl,?_⟩
  intro h
  have arrows := ((Common.common_pair_iff _ _ _ _).mp (h (.base .bool))).2
  have wrong := (Common.common_arrow_iff _ _ _ _ _ _ _ _).mp arrows
  exact wrong.2.2.2 mark rfl

end Yulang.I143.C678.PairTreeExtrema
