import Yulang.SequenceBounds

/-! The value and effect bounds of a resolved application of
    std::data::fold::Fold.fold. The item type is supplied by the resolved
    instance. Both applications of the step can have effects. A step
    returning the old accumulator on one branch has a dependency on the
    candidate type itself. No evaluation or graph construction is assumed. -/
namespace Yulang.FoldBounds

open CommonNominalCarrier (Ty Row arrow subtype_refl subtype_trans
  common_arrow_iff common_union_is_join common_inter_is_meet)
open Common (rowEmpty rowLe rowLe_refl)

local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

structure Step where
  accepts : Ty
  item : Ty
  returns : Ty
  first : Row
  second : Row

def Step.signature (s : Step) :=
  arrow s.accepts rowEmpty (arrow s.item rowEmpty s.returns s.second) s.first

def expected (a item : Ty) (effects : Row) :=
  arrow a rowEmpty (arrow item rowEmpty a effects) effects

theorem step_iff (s : Step) (a item : Ty) (effects : Row) :
    s.signature ⊑ expected a item effects ↔
    a ⊑ s.accepts ∧ item ⊑ s.item ∧ s.returns ⊑ a ∧
      rowLe s.first effects ∧ rowLe s.second effects := by
  have h := common_arrow_iff s.accepts a
    (arrow s.item rowEmpty s.returns s.second) (arrow item rowEmpty a effects)
    rowEmpty rowEmpty s.first effects
  rw [common_arrow_iff s.item item s.returns a] at h
  simp only [rowLe_refl, true_and] at h
  exact h.trans ⟨fun ⟨x,⟨y,z,g⟩,f⟩ => ⟨x,y,z,f,g⟩,
    fun ⟨x,y,z,f,g⟩ => ⟨x,⟨y,z,g⟩,f⟩⟩

def Fits (seed item use : Ty) (effects : Row) (s : Step) (a : Ty) : Prop :=
  seed ⊑ a ∧ s.signature ⊑ expected a item effects ∧ a ⊑ use

def Admissible (item : Ty) (effects : Row) (s : Step) : Prop :=
  item ⊑ s.item ∧ rowLe s.first effects ∧ rowLe s.second effects

theorem fits_iff (seed item use : Ty) (effects : Row) (s : Step) (a : Ty) :
    Fits seed item use effects s a ↔
    Admissible item effects s ∧ .union seed s.returns ⊑ a ∧ a ⊑ .inter s.accepts use := by
  simp only [Fits, step_iff, Admissible, common_union_is_join, common_inter_is_meet]
  exact ⟨fun ⟨x,⟨w,y,z,f,g⟩,v⟩ => ⟨⟨y,f,g⟩,⟨x,z⟩,w,v⟩,
    fun ⟨⟨y,f,g⟩,⟨x,z⟩,w,v⟩ => ⟨x,⟨w,y,z,f,g⟩,v⟩⟩

theorem interval_iff (seed item use : Ty) (effects : Row) (s : Step) :
    (∃ a, Fits seed item use effects s a) ↔
    Admissible item effects s ∧ .union seed s.returns ⊑ .inter s.accepts use := by
  simp only [fits_iff]
  exact ⟨fun ⟨_,side,lo,hi⟩ => ⟨side, subtype_trans lo hi⟩,
    fun ⟨side,h⟩ => ⟨_,side,subtype_refl _,h⟩⟩

theorem least (seed item use : Ty) (effects : Row) (s : Step)
    (solved : ∃ a, Fits seed item use effects s a) :
    Fits seed item use effects s (.union seed s.returns) ∧
    ∀ a, Fits seed item use effects s a → .union seed s.returns ⊑ a := by
  obtain ⟨ok, interval⟩ := (interval_iff ..).mp solved
  simp only [fits_iff]
  exact ⟨⟨ok, subtype_refl _, interval⟩, fun _ h => h.2.1⟩

/-- A branch that keeps the old value does not remove the bound from
the other branch or introduce a new restriction on the solution. -/
theorem keep_iff (seed item use : Ty) (effects : Row) (s : Step) (a : Ty) :
    Fits seed item use effects {s with returns := .union s.returns a} a ↔
    Fits seed item use effects s a := by
  simp only [Fits, step_iff, common_union_is_join, subtype_refl, and_true]

/-- When the only demands are the join itself, the zero-step result and
the step result both fit. This is independent of the input length. -/
theorem replacement (seed next item : Ty) (e : Row) :
    let both : Ty := .union seed next
    Fits seed item both e ⟨both,item,next,e,e⟩ both := by
  simp only [fits_iff, Admissible, common_inter_is_meet, subtype_refl, rowLe_refl, and_self]

/-- Observation at depth zero already separates nominal list storage
from the scalar tag. The invariant element type can be arbitrary. -/
theorem sequence_not_int (name : Nat) (elem : Ty) :
    ¬ SequenceBounds.seq name elem ⊑ .base .int := by
  intro h
  have atZero := h 0
  unfold SequenceBounds.seq at atZero
  rw [CommonNominalCarrier.observe_nominal] at atZero
  let env : CommonNominalFinite.Environment Row := ⟨fun _ => .bottom, fun _ => []⟩
  exact (CommonNominalFinite.producerLe_iff_probe _ _).mp atZero 0 env (.base .int) rfl

theorem int_sequence (name : Nat) (elem item : Ty) (e : Row) :
    let i : Ty := .base .int
    let xs := SequenceBounds.seq name elem
    let both : Ty := .union i xs
    let s : Step := ⟨both,item,xs,e,e⟩
    Fits i item both e s both ∧
    Fits i item both e {s with returns := .union xs both} both ∧
    ¬ (∃ a, Fits i item i e s a) := by
  intro i xs both s
  refine ⟨replacement .., (keep_iff ..).mpr (replacement ..), ?_⟩
  rintro ⟨a,_,cb,need⟩
  exact sequence_not_int name elem (subtype_trans ((step_iff ..).mp cb).2.2.1 need)

open SequenceBounds (Frame seq wrap wrap_iff seq_iff)
open CommonNominalCarrier (Equivalent)

/-- If the selected storage is itself a sequence under the same
positive frames, both element parameters remain invariant. -/
theorem fixed_iff (name : Nat) (fs : List Frame) (seed next a item use : Ty)
    (e : Row) (s : Step) :
    Fits (wrap fs (seq name seed)) item use e {s with returns := wrap fs (seq name next)}
      (wrap fs (seq name a)) ↔
    Admissible item e s ∧ Equivalent seed a ∧ Equivalent next a ∧
      wrap fs (seq name a) ⊑ s.accepts ∧ wrap fs (seq name a) ⊑ use := by
  simp only [Fits, step_iff, wrap_iff, seq_iff, Admissible]
  exact ⟨fun ⟨x,⟨w,y,z,f,g⟩,v⟩ => ⟨⟨y,f,g⟩,x,z,w,v⟩,
    fun ⟨⟨y,f,g⟩,x,z,w,v⟩ => ⟨x,⟨w,y,z,f,g⟩,v⟩⟩

theorem fixed_conflict (name : Nat) (fs : List Frame) (seed next item use : Ty)
    (e : Row) (s : Step) (conflict : ¬ Equivalent seed next) :
    ¬ ∃ a, Fits (wrap fs (seq name seed)) item use e
      {s with returns := wrap fs (seq name next)} (wrap fs (seq name a)) := by
  rintro ⟨a,h⟩
  obtain ⟨_,x,y,_⟩ := (fixed_iff ..).mp h
  exact conflict ⟨subtype_trans x.1 y.2, subtype_trans y.1 x.2⟩

end Yulang.FoldBounds
