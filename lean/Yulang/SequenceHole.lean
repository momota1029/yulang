import Yulang.SequencePartial
import Yulang.CommonNominalRigidHeadInspection

/-!
# A partially known element inside a sequence (§4.1, §4b.1, §6.5)

The chosen component of an element has an interval. Its surrounding
fields and constructor tags already follow the same path. This covers
a hole in an annotation such as `list (opt _)` after resolving the
outer tag. A lower bound can arrive before the closure is created.
Later arguments are allowed to widen that bound up to the actual cap.

The test below quantifies over the starting interval and both sets
of contributions. Even when the result is discarded, the test detects
both omissions and extra sources. As in SequenceScheme, the premise
is an identified join body and an assignment of supplier numbers.
-/
namespace Yulang.SequenceHole

open CommonNominalCarrier (Ty subtype_refl subtype_trans)
open CommonNominalTypeFlow (joinTypes join_types_below)
open CommonNominalTypeBounds (meetTypes below_meet_types type_below_top)
open SequenceBounds (Frame wrap wrap_iff seq_iff)
open SequenceScheme (Body Scheme Inline Accept emit lower upper bounds transfer)
open SequencePartial (Mask Values select rest fill check)

local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

def floorTy (l : Ty) (p s : Scheme) (a b : Values) :=
  joinTypes [l, lower p a, lower s b]

def capTy (u : Ty) (p s : Scheme) (a b : Values) :=
  meetTypes [u, upper p a, upper s b]

def Fits (l u : Ty) (p s : Scheme) (a b : Values) :=
  floorTy l p s a b ⊑ capTy u p s a b

theorem at_type (l u : Ty) (p s : Scheme) (a b : Values) (t : Ty) :
    floorTy l p s a b ⊑ t ∧ t ⊑ capTy u p s a b ↔
      l ⊑ t ∧ t ⊑ u ∧ Accept p a t ∧ Accept s b t := by
  simp only [floorTy, capTy, join_types_below, below_meet_types, List.forall_mem_cons,
    List.not_mem_nil, false_implies, implies_true, and_true, bounds]
  exact ⟨fun ⟨⟨x,y,z⟩,f,g,h⟩ => ⟨x,f,⟨y,g⟩,z,h⟩,
    fun ⟨x,f,⟨y,g⟩,z,h⟩ => ⟨⟨x,y,z⟩,f,g,h⟩⟩

theorem fits_iff (l u : Ty) (p s : Scheme) (a b : Values) :
    Fits l u p s a b ↔ ∃ t, l ⊑ t ∧ t ⊑ u ∧ Accept p a t ∧ Accept s b t := by
  simp only [← at_type]
  exact ⟨fun h => ⟨_, subtype_refl _, h⟩, fun ⟨_,x,y⟩ => subtype_trans x y⟩

theorem fixed (t : Ty) (p s : Scheme) (a b : Values) :
    Fits t t p s a b ↔ Accept p a t ∧ Accept s b t := by
  rw [fits_iff]
  constructor
  · rintro ⟨v,l,h,x,y⟩
    have edge := (seq_iff 0 v t).mpr ⟨h,l⟩
    exact ⟨transfer x edge, transfer y edge⟩
  · exact fun h => ⟨_,subtype_refl _,subtype_refl _,h⟩

def Source (name : Nat) (fs : List Frame) (e : Body) (m : Mask) (l u : Ty) (a b : Values) :=
  ∃ t, l ⊑ t ∧ t ⊑ u ∧ Inline name (fun i => wrap fs (fill m a b i)) e (wrap fs t)

theorem source_iff (name : Nat) (fs : List Frame) (e : Body) (m : Mask) (l u : Ty)
    (a b : Values) :
    Source name fs e m l u a b ↔ Fits l u (select m (emit e)) (rest m (emit e)) a b := by
  rw [Source, fits_iff]
  refine exists_congr fun t => ?_
  rw [SequenceScheme.wrapped_iff name fs (fill m a b), SequenceScheme.inline_iff,
    SequencePartial.split]

/-- No supplied whole sequence is needed. A singleton interval tests
any proposed element type. Both sides of the residual are observable. -/
theorem check_iff (name : Nat) (fs : List Frame) (e : Body) (m : Mask) (s : Scheme) :
    check e m s = true ↔ ∀ l u a b,
      Source name fs e m l u a b ↔ Fits l u (select m (emit e)) s a b := by
  simp only [check, Bool.and_eq_true, BranchInputs.same_iff, source_iff]
  rw [← SequencePartial.reflects]
  constructor
  · intro h l u a b
    simp only [fits_iff, h]
  · intro h t b
    have same := h t t (fun _ => t) b
    rw [fixed, fixed] at same
    exact ⟨fun v => (same.mp ⟨SequencePartial.self .., v⟩).2,
      fun v => (same.mpr ⟨SequencePartial.self .., v⟩).2⟩

/-- An earlier value and any further fresh values admit their join.
The surrounding path remains part of the resulting type. -/
theorem fresh_least (name : Nat) (fs : List Frame) (l : Ty) (ids : List Nat)
    (v : Values) (t : Ty) :
    l ⊑ t ∧ Inline name (fun i => wrap fs (v i)) (.fresh ids) (wrap fs t) ↔
    joinTypes (l :: ids.map v) ⊑ t := by
  simp only [Inline, wrap_iff, join_types_below, List.forall_mem_cons,
    List.forall_mem_map]

theorem fresh_cap (name : Nat) (fs : List Frame) (l u : Ty) (ids : List Nat)
    (v : Values) :
    (∃ t, t ⊑ u ∧ l ⊑ t ∧ Inline name (fun i => wrap fs (v i)) (.fresh ids) (wrap fs t)) ↔
    joinTypes (l :: ids.map v) ⊑ u := by
  simp only [fresh_least]
  exact ⟨fun ⟨_,hi,lo⟩ => subtype_trans lo hi,fun h => ⟨_,h,subtype_refl _⟩⟩

theorem open_payload (name tag : Nat) (l : Ty) (ids : List Nat) (v : Values) :
    ∃ t, t ⊑ .top ∧ l ⊑ t ∧
      Inline name (fun i => wrap [.tag tag] (v i)) (.fresh ids) (wrap [.tag tag] t) :=
  (fresh_cap ..).mpr (type_below_top _)

/-- Even the largest admissible payload cannot make a bare pair a
tagged value. This uses the independent common rigid-head inspection. -/
theorem bare_pair (tag : Nat) (x y t : Ty) :
    ¬ CommonNominalCarrier.pair x y ⊑ wrap [.tag tag] t :=
  CommonNominalRigidHeadInspection.rigid_mismatch rfl rfl
    (by simp [CommonNominalCarrier.pair, CommonNominalRigidHeadInspection.head])
    (by simp [wrap, CommonNominalCarrier.variant, CommonNominalRigidHeadInspection.head])
    (by simp [CommonNominalCarrier.pair, wrap, CommonNominalCarrier.variant,
      CommonNominalRigidHeadInspection.head])

end Yulang.SequenceHole
