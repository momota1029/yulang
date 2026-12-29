import Yulang.ArrayVariance
import Yulang.CommonNominalConservativity
import Yulang.CommonNominalRecord
import Yulang.CommonNominalTypeBounds
import Yulang.CommonRigidHeadInspection
import Yulang.DefaultTuple

/-!
# Fixed inner sequences and fresh indexed elements (§4b.1, §6.5)

The inputs here have an established head and an element type. We compare
two uses of that same evidence under the observation order. Keeping the
whole sequence compares its nominal instance. Reading an element first
chooses an admissible receiver of the built-in index operation and then
checks the returned element. The two uses may share a center, e.g. an
indexed replacement into established storage.

A frame denotes a selected positive field with unchanged siblings. The
tag case is the payload of a supplied constructor such as `just`. A
field is the exposed required key of a record with unchanged tail. The
caller identifies the frames and the selected built-in instance. These
claims concern typing, independently of index validity and evaluation.
-/
namespace Yulang.SequenceBounds

open ArrayVariance (Kind allows)
open CommonNominalCarrier (Ty nominal pair record variant Equivalent subtype_refl subtype_trans)
open CommonNominalTypeFlow (joinTypes join_types_below)
open CommonNominalTypeBounds (meetTypes below_meet_types)
open CommonNominalEmbedding (embed)

local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

inductive Frame where
  | tag (label : Nat)
  | field (label : Nat) (tail : Ty)
  | left (sibling : Ty)
  | right (sibling : Ty)

def wrap : List Frame → Ty → Ty
  | [], a => a
  | .tag n :: fs, a => variant n (wrap fs a)
  | .field n r :: fs, a => record n (wrap fs a) r
  | .left b :: fs, a => pair (wrap fs a) b
  | .right b :: fs, a => pair b (wrap fs a)

/-- Every positive step preserves and reflects the order on its child. -/
theorem wrap_iff (fs : List Frame) (a b : Ty) :
    wrap fs a ⊑ wrap fs b ↔ a ⊑ b := by
  induction fs with
  | nil => rfl
  | cons f fs ih =>
    cases f with
    | tag n =>
      exact (CommonNominalCarrier.common_variant_iff n (wrap fs a) (wrap fs b)).trans ih
    | field n r =>
      have tail := ((CommonNominalCarrier.common_record_iff n a a r r).mp
        (subtype_refl _)).2
      exact (CommonNominalCarrier.common_record_iff n (wrap fs a) (wrap fs b) r r).trans
        ⟨fun h => ih.mp h.1, fun h => ⟨ih.mpr h, tail⟩⟩
    | left c =>
      exact (CommonNominalCarrier.common_pair_iff (wrap fs a) c (wrap fs b) c).trans
        ⟨fun h => ih.mp h.1, fun h => ⟨ih.mpr h, subtype_refl c⟩⟩
    | right c =>
      exact (CommonNominalCarrier.common_pair_iff c (wrap fs a) c (wrap fs b)).trans
        ⟨fun h => ih.mp h.2, fun h => ⟨subtype_refl c, ih.mpr h⟩⟩

def seq (name : Nat) (a : Ty) := nominal name [.inl a]

theorem seq_iff (name : Nat) (a b : Ty) :
    seq name a ⊑ seq name b ↔ Equivalent a b := by
  unfold seq
  rw [CommonNominalCarrier.nominal_regular_invariant_exact]
  constructor
  · exact fun h => h.2.2 0 _ _ rfl rfl
  · refine fun h => ⟨rfl, rfl, ?_⟩
    intro i x y hx hy
    cases i with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hx hy
              subst x y
              exact h
    | succ i => simp at hx

abbrev Source := Kind × Ty

/-- An authorized head transfer followed by an invariant instance check. -/
def Whole (name : Nat) (fs : List Frame) (s : Source) (k : Kind) (a : Ty) : Prop :=
  allows s.1 k = true ∧ wrap fs (seq name s.2) ⊑ wrap fs (seq name a)

theorem whole_iff (name : Nat) (fs : List Frame) (s : Source) (k : Kind) (a : Ty) :
    Whole name fs s k a ↔ allows s.1 k = true ∧ Equivalent s.2 a := by
  rw [Whole, wrap_iff, seq_iff]

/-- The nested carrier agrees with the declaration-directed transfer on
all common arguments, even inside the selected frames. -/
theorem transfer_iff (name : Nat) (fs : List Frame) (s k : Kind) (a b : Common.Ty) :
    Whole name fs (s, embed a) k (embed b) ↔
    ArrayVariance.Transfer (allows s k) ArrayVariance.sequence ArrayVariance.sequence
      ⟨s.ctorIdx,[.value a]⟩ ⟨k.ctorIdx,[.value b]⟩ := by
  rw [whole_iff, ArrayVariance.sequence_iff]
  simp only [allows, decide_eq_true_eq, Equivalent, Common.Equivalent,
    CommonNominalConservativity.common_subtype_exact]

/-- The intermediate element of the receiver is existential. Its
identity with the original element is a consequence of transfer. -/
def Indexed (name : Nat) (fs : List Frame) (s : Source) (a : Ty) : Prop :=
  ∃ b, Whole name [] s .list b ∧ wrap fs b ⊑ wrap fs a

theorem indexed_iff (name : Nat) (fs : List Frame) (s : Source) (a : Ty) :
    Indexed name fs s a ↔ s.2 ⊑ a := by
  simp only [Indexed, whole_iff, allows, or_true, decide_true, true_and, wrap_iff]
  exact ⟨fun ⟨_,h,g⟩ => subtype_trans h.1 g,
    fun h => ⟨s.2, ⟨subtype_refl _, subtype_refl _⟩, h⟩⟩

/-- A candidate center before choosing storage. Fixed sources and
freshly read elements are checked by their respective typing rules.
Uses of this same center may impose additional upper bounds. -/
def Fits (name : Nat) (fs : List Frame) (fixed reads : List Source)
    (uses : List Ty) (a : Ty) : Prop :=
  (∀ s ∈ fixed, Whole name fs s .list a) ∧ (∀ s ∈ reads, Indexed name fs s a) ∧
  ∀ u ∈ uses, a ⊑ u

def lower (fixed reads : List Source) := joinTypes ((fixed ++ reads).map Prod.snd)
def upper (fixed : List Source) (uses : List Ty) := meetTypes (fixed.map Prod.snd ++ uses)

theorem fits_iff (name : Nat) (fs : List Frame) (fixed reads : List Source)
    (uses : List Ty) (a : Ty) :
    Fits name fs fixed reads uses a ↔ lower fixed reads ⊑ a ∧ a ⊑ upper fixed uses := by
  simp only [Fits, whole_iff, allows, or_true, decide_true, true_and, indexed_iff,
    lower, upper, join_types_below, below_meet_types, List.forall_mem_map,
    List.forall_mem_append, Equivalent]
  constructor
  · exact fun ⟨f,r,u⟩ => ⟨⟨fun s h => (f s h).1,r⟩,fun s h => (f s h).2,u⟩
  · exact fun ⟨⟨f,r⟩,g,u⟩ => ⟨fun s h => ⟨f s h,g s h⟩,r,u⟩

/-- Necessary and sufficient, including empty inputs or extra demands. -/
theorem interval_iff (name : Nat) (fs : List Frame) (fixed reads : List Source)
    (uses : List Ty) :
    (∃ a, Fits name fs fixed reads uses a) ↔ lower fixed reads ⊑ upper fixed uses := by
  simp only [fits_iff]
  exact ⟨fun ⟨_,lo,hi⟩ => subtype_trans lo hi, fun h => ⟨_,subtype_refl _,h⟩⟩

theorem fixed_pair_iff (name : Nat) (fs : List Frame) (x y : Source) :
    (∃ a, Fits name fs [x,y] [] [] a) ↔ Equivalent x.2 y.2 := by
  simp only [Fits, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true,
    whole_iff, allows, or_true, decide_true, true_and]
  exact ⟨fun ⟨_,p,q⟩ => ⟨subtype_trans p.1 q.2, subtype_trans q.1 p.2⟩,
    fun h => ⟨y.2, h, subtype_refl _, subtype_refl _⟩⟩

/-- Reading the RHS of an indexed write does not reopen a fixed destination. -/
theorem write_iff (name : Nat) (x y : Source) :
    (∃ a, Fits name [] [x] [y] [] a) ↔ y.2 ⊑ x.2 := by
  simp only [Fits, List.forall_mem_cons, List.not_mem_nil, false_implies,
    implies_true, and_true, indexed_iff,
    whole_iff, allows, or_true, decide_true, true_and]
  exact ⟨fun ⟨_,p,q⟩ => subtype_trans q p.2,
    fun h => ⟨x.2, ⟨subtype_refl _, subtype_refl _⟩, h⟩⟩

/-- With no extra demands the union is a solution and every solution
admits it. The sources may have different heads and element types. -/
theorem read_pair_least (name : Nat) (fs : List Frame) (x y : Source) :
    Fits name fs [] [x,y] [] (.union x.2 y.2) ∧
    ∀ a, Fits name fs [] [x,y] [] a ↔ (.union x.2 y.2 : Ty) ⊑ a := by
  have iff (a : Ty) : Fits name fs [] [x,y] [] a ↔ (.union x.2 y.2 : Ty) ⊑ a := by
    simp only [Fits, List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true, true_and, indexed_iff, CommonNominalCarrier.common_union_is_join]
  exact ⟨(iff _).mpr (subtype_refl _), iff⟩

/-- A finite product in the common carrier. The disjoint tail marker
distinguishes the end of the spine from another position. A component
itself can be any regular type. This is a logical encoding of arity. -/
def tuple : List Common.Ty → Common.Ty
  | [] => .base .unit
  | a :: as => Common.pair a (tuple as)

theorem tuple_subtype_iff (xs ys : List Common.Ty) :
    Common.Subtype (tuple xs) (tuple ys) ↔ xs.length = ys.length ∧
    ∀ (i : Nat) a b, xs[i]? = some a → ys[i]? = some b → Common.Subtype a b := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [Common.subtype_refl]
    | cons y ys =>
      have no : ¬ Common.Subtype (tuple []) (tuple (y :: ys)) :=
        CommonRigidHeadInspection.rigid_mismatch rfl rfl (by simp [tuple, CommonRigidHeadInspection.head])
          (by simp [tuple, Common.pair, CommonRigidHeadInspection.head])
          (by simp [tuple, Common.pair, CommonRigidHeadInspection.head])
      simp [no]
  | cons x xs ih =>
    cases ys with
    | nil =>
      have no : ¬ Common.Subtype (tuple (x :: xs)) (tuple []) :=
        CommonRigidHeadInspection.rigid_mismatch rfl rfl
          (by simp [tuple, Common.pair, CommonRigidHeadInspection.head])
          (by simp [tuple, CommonRigidHeadInspection.head])
          (by simp [tuple, Common.pair, CommonRigidHeadInspection.head])
      simp [no]
    | cons y ys =>
      have step : Common.Subtype (tuple (x :: xs)) (tuple (y :: ys)) ↔
          Common.Subtype x y ∧ Common.Subtype (tuple xs) (tuple ys) :=
        Common.common_pair_iff x (tuple xs) y (tuple ys)
      rw [step, ih]
      constructor
      · rintro ⟨first, size, rest⟩
        refine ⟨congrArg Nat.succ size, ?_⟩
        intro i a b ha hb
        cases i with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hb
          subst a b
          exact first
        | succ i => exact rest i a b ha hb
      · rintro ⟨size, fields⟩
        exact ⟨fields 0 _ _ rfl rfl, Nat.succ.inj size,
          fun i a b ha hb => fields (i+1) a b ha hb⟩

def productSource (k : Kind) (xs : List Common.Ty) : Source := (k, embed (tuple xs))

open UnifiedInference.SccProjection in
/-- §4.7b and §6.5. Different arities separate three judgments.
Whole sequences cannot share an inner element. Reading two elements
is admissible with the union as least bound. A positional demand on
the result still has no solution, including at position zero. -/
theorem different_arities (name : Nat) (fs : List Frame) (s t : Kind)
    (xs ys : List Common.Ty) (different : xs.length ≠ ys.length) :
    let x := productSource s xs
    let y := productSource t ys
    (¬ ∃ a, Fits name fs [x,y] [] [] a) ∧
    (¬ ∃ a, Fits name [] [x] [y] [] a) ∧
    (Fits name [] [] [x,y] [] (.union x.2 y.2) ∧
      ∀ a, Fits name [] [] [x,y] [] a ↔ (.union x.2 y.2 : Ty) ⊑ a) ∧
    ∀ i out, ¬ DefaultTuple.Project Common.Subtype xs ys i out := by
  refine ⟨fun h => ?_, fun h => ?_, read_pair_least ..,
    DefaultTuple.no_project_of_length_ne Common.Subtype xs ys different⟩
  · have le := ((fixed_pair_iff ..).mp h).1
    exact different ((tuple_subtype_iff xs ys).mp
      ((CommonNominalConservativity.common_subtype_exact ..).mp le)).1
  · have le := (write_iff ..).mp h
    exact different ((tuple_subtype_iff ys xs).mp
      ((CommonNominalConservativity.common_subtype_exact ..).mp le)).1.symm

/-- The concrete two- and three-integer example, including the selected
constructor around each whole list. No type disequality is a premise. -/
theorem pair_triple (name justTag : Nat) :
    let i : Common.Ty := .base .int
    let x := productSource .list [i,i]
    let y := productSource .list [i,i,i]
    (¬ ∃ a, Fits name [.tag justTag] [x,y] [] [] a) ∧
    Fits name [] [] [x,y] [] (.union x.2 y.2) ∧
    (∀ a, Fits name [] [] [x,y] [] a → (.union x.2 y.2 : Ty) ⊑ a) ∧
    ∀ out, ¬ UnifiedInference.SccProjection.DefaultTuple.Project Common.Subtype
      [i,i] [i,i,i] 0 out := by
  let i : Common.Ty := .base .int
  have h := different_arities name [.tag justTag] .list .list [i,i] [i,i,i] (by decide)
  exact ⟨h.1, h.2.2.1.1, fun a => (h.2.2.1.2 a).mp, h.2.2.2 0⟩

/-- Width agreement alone cannot justify a fixed sequence join. -/
theorem different_fields (name : Nat) (fs : List Frame) :
    let i : Common.Ty := .base .int
    let s : Common.Ty := .base .str
    ¬ ∃ a, Fits name fs [productSource .list [i,i], productSource .list [i,s]] [] [] a := by
  intro i s h
  have le := ((fixed_pair_iff ..).mp h).1
  have fields := ((tuple_subtype_iff [i,i] [i,s]).mp
    ((CommonNominalConservativity.common_subtype_exact ..).mp le)).2
  have bad := (CommonRigidHeadInspection.base_iff .int .str).mp (fields 1 i s rfl rfl)
  cases bad

/-- In particular, distinct fixed scalar arguments such as int and
float cannot be reconciled by choosing another outer collection. -/
theorem fixed_bases_iff (name : Nat) (fs : List Frame) (s t : Kind)
    (x y : Inference.Base) :
    (∃ a, Fits name fs [(s, embed (.base x)),(t, embed (.base y))] [] [] a) ↔ x = y := by
  rw [fixed_pair_iff]
  constructor
  · intro h
    exact (CommonRigidHeadInspection.base_iff x y).mp
      ((CommonNominalConservativity.common_subtype_exact ..).mp h.1)
  · rintro rfl
    exact ⟨subtype_refl _, subtype_refl _⟩

end Yulang.SequenceBounds
