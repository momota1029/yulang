import Yulang.SequenceBounds
import Yulang.BranchInputs

/-!
# Generalizing a sequence join (§4b.1, §6.5)

A whole argument fixes both ends at the caller's chosen element type.
A freshly constructed element contributes one lower bound, after any
construction-site conversions. The resolved tree below uses separate
centers for each operand. Its public summary has just two lists of
source identifiers. Occurrences may repeat, including across calls.

The criterion quantifies over arbitrary assignments to the identifiers.
It checks the sources that cross a boundary, independently of the choice
of representative or the order of traversal. It assumes that the body,
the identifiers, and the transfers have been identified correctly.
-/
namespace Yulang.SequenceScheme

open CommonNominalCarrier (Ty subtype_refl subtype_trans)
open CommonNominalTypeFlow (joinTypes join_types_below)
open CommonNominalTypeBounds (meetTypes below_meet_types type_below_top)
open SequenceBounds (seq seq_iff)
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

inductive Body where
  | arg (id : Nat)
  | fresh (ids : List Nat)
  | join (left right : Body)

/-- Each side of an append or a sequence branch may initially choose a
different element. Their transfers to the result use nominal subtyping. -/
def Inline (name : Nat) (v : Nat → Ty) : Body → Ty → Prop
  | .arg i, t => seq name (v i) ⊑ seq name t
  | .fresh ids, t => ∀ i ∈ ids, v i ⊑ t
  | .join l r, t =>
      ∃ a b, Inline name v l a ∧ Inline name v r b ∧
        seq name a ⊑ seq name t ∧ seq name b ⊑ seq name t

structure Scheme where
  lo : List Nat
  hi : List Nat

def emit : Body → Scheme
  | .arg i => ⟨[i], [i]⟩
  | .fresh ids => ⟨ids, []⟩
  | .join l r =>
      let a := emit l
      let b := emit r
      ⟨a.lo ++ b.lo, a.hi ++ b.hi⟩

def Accept (s : Scheme) (v : Nat → Ty) (t : Ty) :=
  (∀ i ∈ s.lo, v i ⊑ t) ∧ (∀ i ∈ s.hi, t ⊑ v i)

variable {s : Scheme} {v : Nat → Ty} {t u : Ty}

theorem transfer (h : Accept s v t) (e : seq name t ⊑ seq name u) :
    Accept s v u := by
  obtain ⟨f,g⟩ := (seq_iff ..).mp e
  exact ⟨fun i hi => subtype_trans (h.1 i hi) f, fun i hi => subtype_trans g (h.2 i hi)⟩

theorem join_iff (l r : Body) :
    Accept (emit (.join l r)) v t ↔ Accept (emit l) v t ∧ Accept (emit r) v t := by
  simp only [emit, Accept, List.forall_mem_append]
  exact and_and_and_comm

theorem inline_iff (name : Nat) (v : Nat → Ty) (e : Body) (t : Ty) :
    Inline name v e t ↔ Accept (emit e) v t := by
  induction e generalizing t with
  | arg i => simp [Inline, seq_iff, CommonNominalCarrier.Equivalent, Accept, emit]
  | fresh ids => simp [Inline, Accept, emit]
  | join l r il ir =>
    rw [Inline, join_iff]
    constructor
    · rintro ⟨a,b,hl,hr,ea,eb⟩
      exact ⟨transfer ((il a).mp hl) ea, transfer ((ir b).mp hr) eb⟩
    · rintro ⟨hl,hr⟩
      exact ⟨t,t,(il t).mpr hl,(ir t).mpr hr,subtype_refl _,subtype_refl _⟩

def lower (s : Scheme) (v : Nat → Ty) := joinTypes (s.lo.map v)
def upper (s : Scheme) (v : Nat → Ty) := meetTypes (s.hi.map v)

theorem bounds (s : Scheme) (v : Nat → Ty) (t : Ty) :
    Accept s v t ↔ lower s v ⊑ t ∧ t ⊑ upper s v := by
  simp only [Accept, lower, upper, join_types_below, below_meet_types, List.forall_mem_map]

def check (e : Body) (s : Scheme) :=
  BranchInputs.same (emit e).lo s.lo && BranchInputs.same (emit e).hi s.hi

theorem sources (e : Body) (s : Scheme) :
    check e s = true ↔ (∀ i, i ∈ (emit e).lo ↔ i ∈ s.lo) ∧
      (∀ i, i ∈ (emit e).hi ↔ i ∈ s.hi) := by
  simp only [check, Bool.and_eq_true, BranchInputs.same_iff]

theorem exact_at (ok : check e s = true) (name : Nat) (v : Nat → Ty) (t : Ty) :
    Inline name v e t ↔ Accept s v t := by
  obtain ⟨a,b⟩ := (sources ..).mp ok
  simp only [inline_iff, Accept, a, b]

theorem interval_iff (ok : check e s = true) (name : Nat) (v : Nat → Ty) :
    (∃ t, Inline name v e t) ↔ lower s v ⊑ upper s v := by
  simp only [exact_at ok, bounds]
  exact ⟨fun ⟨_,l,h⟩ => subtype_trans l h, fun h => ⟨_,subtype_refl _,h⟩⟩

-- Each direction has a separate observer. Widen one source to top
-- to detect a lost lower bound, or demand top from only one narrower
-- source to detect a lost upper bound. The untouched sources still fit both ways.
open CommonNominalEmbedding (embed)

abbrev pivot := embed (.base .int)

theorem separate : ¬ (embed (.base .str)) ⊑ pivot := by
  intro le
  have bad := (CommonRigidHeadInspection.base_iff .str .int).mp
    ((CommonNominalConservativity.common_subtype_exact ..).mp le)
  cases bad

theorem detects_lo (s : Scheme) (i : Nat) :
    Accept s (fun j => if j = i then .top else pivot) pivot ↔ i ∉ s.lo := by
  constructor
  · intro h hi
    have above : (.top : Ty) ⊑ pivot := by simpa using h.1 i hi
    exact separate (subtype_trans (type_below_top _) above)
  · intro absent
    constructor
    · intro j h
      simp only [show j ≠ i from fun e => absent (e ▸ h), ↓reduceIte]
      exact subtype_refl _
    · intro j _
      dsimp only
      split
      · exact type_below_top _
      · exact subtype_refl _

theorem detects_hi (s : Scheme) (i : Nat) :
    Accept s (fun j => if j = i then pivot else .top) .top ↔ i ∉ s.hi := by
  constructor
  · intro h hi
    have above : (.top : Ty) ⊑ pivot := by simpa using h.2 i hi
    exact separate (subtype_trans (type_below_top _) above)
  · intro absent
    refine ⟨fun j _ => type_below_top _, ?_⟩
    intro j h
    simp only [show j ≠ i from fun e => absent (e ▸ h), ↓reduceIte]
    exact subtype_refl _

/-- Universal preservation of calls and all result contexts characterizes
both sets of sources. No completeness of a Rust traversal is assumed. -/
theorem check_iff (e : Body) (s : Scheme) (name : Nat) :
    check e s = true ↔ ∀ v t, Inline name v e t ↔ Accept s v t := by
  refine ⟨fun ok => exact_at ok name, fun h => (sources ..).mpr ⟨?_,?_⟩⟩
  · intro i
    have diff := (detects_lo (emit e) i).symm.trans
      ((inline_iff name _ e _).symm.trans ((h _ _).trans (detects_lo s i)))
    exact ⟨fun h => Decidable.byContradiction fun n => diff.mpr n h,
      fun h => Decidable.byContradiction fun n => diff.mp n h⟩
  · intro i
    have diff := (detects_hi (emit e) i).symm.trans
      ((inline_iff name _ e _).symm.trans ((h _ _).trans (detects_hi s i)))
    exact ⟨fun h => Decidable.byContradiction fun n => diff.mpr n h,
      fun h => Decidable.byContradiction fun n => diff.mp n h⟩

open SequenceBounds (Frame wrap wrap_iff productSource)

/-- When every contributor and the selected result share the same
record tail, tags and other siblings, compare just the selected
component. The inner transfers may still choose arbitrary types. -/
theorem wrapped_iff (name : Nat) (fs : List Frame) (v : Nat → Ty) (e : Body) (t : Ty) :
    Inline name (fun i => wrap fs (v i)) e (wrap fs t) ↔ Inline name v e t := by
  simp only [inline_iff, Accept, wrap_iff]

/-- In particular a factored field may carry the join of several
sources. Both endpoint sets are still necessary on this fragment. -/
theorem field_check_iff (name : Nat) (fs : List Frame) (e : Body) (s : Scheme) :
    check e s = true ↔ ∀ v t, Inline name (fun i => wrap fs (v i)) e (wrap fs t) ↔
      lower s v ⊑ t ∧ t ⊑ upper s v := by
  simp only [check_iff e s name, wrapped_iff, bounds]

/-- At a fixed argument, every fresh element must fit. This holds also
when the result has no subsequent consumer. -/
theorem append_iff (name : Nat) (v : Nat → Ty) (i : Nat) (items : List Nat) :
    (∃ t, Inline name v (.join (.arg i) (.fresh items)) t) ↔
    ∀ j ∈ items, v j ⊑ v i := by
  simp only [inline_iff, join_iff]
  simp only [Accept, emit, List.forall_mem_cons, List.not_mem_nil,
    false_implies, implies_true, and_true]
  exact ⟨fun ⟨_,⟨_,h⟩,g⟩ j hj => subtype_trans (g j hj) h,
    fun g => ⟨_,⟨subtype_refl _,subtype_refl _⟩,g⟩⟩

/-- An argument with established arity rejects a fresh element of
different arity beneath the same required fields and tags. Dropping
the upper endpoint would accept that very instance. -/
theorem different_arities (name : Nat) (fs : List Frame) (xs ys : List Common.Ty)
    (ne : xs.length ≠ ys.length) :
    let left := wrap fs (productSource .list xs).2
    let right := wrap fs (productSource .list ys).2
    let values := fun i : Nat => if i = 0 then left else right
    let body := Body.join (.arg 0) (.fresh [0,1])
    (¬ ∃ t, Inline name values body t) ∧
      Accept ⟨[0,0,1],[]⟩ values (.union left right) := by
  intro left right values body
  constructor
  · intro h
    have le : right ⊑ left := (append_iff name values 0 [0,1]).mp h 1 (by simp)
    have sub := (wrap_iff fs _ _).mp le
    exact (SequenceBounds.different_arities name [] .list .list xs ys ne).2.1
      ((SequenceBounds.write_iff ..).mpr sub)
  · have j := (CommonNominalCarrier.common_union_is_join left right _).mp
      (subtype_refl (.union left right))
    simp [Accept, values, j.1, j.2]

theorem record_pair_triple (name field : Nat) (tail : Ty) :
    let i : Common.Ty := .base .int
    let entry := fun xs => wrap [.field field tail] (productSource .list xs).2
    let v := fun n : Nat => if n = 0 then entry [i,i] else entry [i,i,i]
    ¬ ∃ t, Inline name v (.join (.arg 0) (.fresh [0,1])) t := by
  intro i entry v
  exact (different_arities name [.field field tail] [i,i] [i,i,i] (by decide)).1

end Yulang.SequenceScheme
