import Yulang.SequenceScheme

/-!
# Residual constraints at partial application (§6.3, §6.5)

Once a supplied whole sequence fixes the element at a call, the remaining
arguments can still constrain *both* sides of that element. This models
a resolved join after construction-site conversions. An argument number
denotes a supplier, including all of its repeated occurrences. A mask
selects the suppliers already captured by a closure.

The test compares a proposed residual scheme with the original body.
The result is quantified over the values fixed by the first call, all
remaining arguments, and a common path of required fields, product
components and tags. No assumption about the order of specialization
or the order of the two endpoint lists is needed.
-/
namespace Yulang.SequencePartial

open CommonNominalCarrier (Ty subtype_refl subtype_trans)
open SequenceScheme (Body Scheme Accept Inline emit inline_iff detects_lo detects_hi)
open SequenceBounds (wrap Frame wrap_iff)

abbrev Mask := Nat → Bool
abbrev Values := Nat → Ty
local infix:50 " ⊑ " => CommonNominalCarrier.Subtype

def select (m : Mask) (s : Scheme) : Scheme :=
  ⟨s.lo.filter m, s.hi.filter m⟩

def rest (m : Mask) (s : Scheme) := select (fun i => !m i) s

def fill (m : Mask) (early late : Values) : Values :=
  fun i => if m i then early i else late i

def check (e : Body) (m : Mask) (s : Scheme) :=
  let r := rest m (emit e)
  BranchInputs.same r.lo s.lo && BranchInputs.same r.hi s.hi

theorem split (m : Mask) (s : Scheme) (early late : Values) (t : Ty) :
    Accept s (fill m early late) t ↔
      Accept (select m s) early t ∧ Accept (rest m s) late t := by
  simp only [Accept, rest, select, List.mem_filter, Bool.not_eq_true']
  constructor
  · rintro ⟨l,h⟩
    exact ⟨⟨fun i ⟨hi,hm⟩ => by simpa [fill, hm] using l i hi,
            fun i ⟨hi,hm⟩ => by simpa [fill, hm] using h i hi⟩,
           ⟨fun i ⟨hi,hm⟩ => by simpa [fill, hm] using l i hi,
            fun i ⟨hi,hm⟩ => by simpa [fill, hm] using h i hi⟩⟩
  · rintro ⟨⟨a,b⟩,⟨c,d⟩⟩
    constructor
    · intro i hi
      cases hm : m i with
      | false => simpa [fill, hm] using c i ⟨hi,hm⟩
      | true => simpa [fill, hm] using a i ⟨hi,hm⟩
    · intro i hi
      cases hm : m i with
      | false => simpa [fill, hm] using d i ⟨hi,hm⟩
      | true => simpa [fill, hm] using b i ⟨hi,hm⟩

/-- Filtering twice and binding the same set at once have identical
residuals. This is equality of lists, even with repeated arguments. -/
theorem twice (m n : Mask) (s : Scheme) :
    rest n (rest m s) = rest (fun i => m i || n i) s := by
  simp only [rest, select, List.filter_filter, Bool.not_or, Bool.and_comm]

theorem stages (ms : List Mask) (s : Scheme) :
    ms.foldl (fun r m => rest m r) s =
      rest (fun i => ms.any (fun m => m i)) s := by
  induction ms generalizing s with
  | nil =>
    have id (xs : List Nat) : xs.filter (fun _ => true) = xs := by
      induction xs <;> simp_all
    simp [rest, select, id]
  | cons m ms ih => simp only [List.foldl_cons, ih, twice, List.any_cons]

theorem self (s : Scheme) (t : Ty) : Accept s (fun _ => t) t :=
  ⟨fun _ _ => subtype_refl _,fun _ _ => subtype_refl _⟩

def Pins (e : Body) (m : Mask) (i : Nat) :=
  m i = true ∧ i ∈ (emit e).lo ∧ i ∈ (emit e).hi

/-- Dropping the result does not relax the center supplied at i. -/
theorem pin {e : Body} {m : Mask} {i : Nat} (p : Pins e m i)
    (name : Nat) (fs : List Frame) (a b : Values) :
    (∃ u, Inline name (fun j => wrap fs (fill m a b j)) e u) ↔
      Accept (emit e) (fill m a b) (a i) := by
  constructor
  · rintro ⟨u,h⟩
    have ok := (inline_iff ..).mp h
    have hi := ok.1 i p.2.1
    have lo := ok.2 i p.2.2
    simp only [show fill m a b i = a i by simp [fill, p.1]] at hi lo
    exact ⟨fun j hj => (wrap_iff fs _ _).mp (subtype_trans (ok.1 j hj) lo),
           fun j hj => (wrap_iff fs _ _).mp (subtype_trans hi (ok.2 j hj))⟩
  · exact fun ok => ⟨_, (SequenceScheme.wrapped_iff name fs _ _ (a i)).mpr
      ((inline_iff ..).mpr ok)⟩

theorem prefix_iff {e : Body} {m : Mask} {i : Nat} (p : Pins e m i)
    (name : Nat) (fs : List Frame) (a : Values) :
    (∃ b u, Inline name (fun j => wrap fs (fill m a b j)) e u) ↔
      Accept (select m (emit e)) a (a i) := by
  simp only [pin p, split]
  exact ⟨fun ⟨_,l,_⟩ => l,fun l => ⟨_,l,self ..⟩⟩

theorem reflects (r s : Scheme) :
    (∀ t v, Accept r v t ↔ Accept s v t) ↔
      (∀ j, j ∈ r.lo ↔ j ∈ s.lo) ∧ (∀ j, j ∈ r.hi ↔ j ∈ s.hi) := by
  constructor
  · intro h
    constructor
    · intro j
      have d := (detects_lo r j).symm.trans ((h _ _).trans (detects_lo s j))
      exact ⟨fun h => Decidable.byContradiction fun n => d.mpr n h,
        fun h => Decidable.byContradiction fun n => d.mp n h⟩
    · intro j
      have d := (detects_hi r j).symm.trans ((h _ _).trans (detects_hi s j))
      exact ⟨fun h => Decidable.byContradiction fun n => d.mpr n h,
        fun h => Decidable.byContradiction fun n => d.mp n h⟩
  · rintro ⟨l,h⟩ t v
    simp only [Accept, l, h]

/-- Necessary and sufficient, even when the result is discarded. This
also detects retaining a captured source as a free argument. -/
theorem check_iff {e : Body} {m : Mask} {i : Nat} (p : Pins e m i)
    (name : Nat) (fs : List Frame) (s : Scheme) :
    check e m s = true ↔ ∀ a b,
      (∃ u, Inline name (fun j => wrap fs (fill m a b j)) e u) ↔
      Accept (select m (emit e)) a (a i) ∧ Accept s b (a i) := by
  simp only [check, Bool.and_eq_true, BranchInputs.same_iff, pin p, split]
  rw [← reflects]
  constructor
  · exact fun h a b => and_congr_right fun _ => h _ _
  · intro h t v
    have both := h (fun _ => t) v
    exact ⟨fun ok => (both.mp ⟨self .., ok⟩).2, fun ok => (both.mpr ⟨self .., ok⟩).2⟩

def append (name : Nat) (fs : List Frame) (fixed next : Ty) : Prop :=
  ∃ t, Inline name (fun i => wrap fs (if i = 0 then fixed else next))
    (.join (.arg 0) (.fresh [1])) t

theorem append_iff (name : Nat) (fs : List Frame) (fixed next : Ty) :
    append name fs fixed next ↔ next ⊑ fixed := by
  simp only [append, SequenceScheme.append_iff, List.forall_mem_singleton,
    wrap_iff, Nat.one_ne_zero, ↓reduceIte]

/-- A single remaining argument with an upper bound has exactly the
same calls iff the bound is equivalent to the selected component.
Here both the lower and upper directions follow from call behavior. -/
theorem cap_iff (name : Nat) (fs : List Frame) (fixed cap : Ty) :
    (∀ next, append name fs fixed next ↔ next ⊑ cap) ↔
      CommonNominalCarrier.Equivalent fixed cap := by
  simp only [append_iff]
  exact ⟨fun h => ⟨(h fixed).mp (subtype_refl _), (h cap).mpr (subtype_refl _)⟩,
    fun ⟨l,r⟩ _ => ⟨fun e => subtype_trans e l, fun e => subtype_trans e r⟩⟩

/-- A payload's tuple arity cannot change under an option tag.
A proposed unconstrained payload accepts the counterexample. -/
theorem option_arity (name tag : Nat) (xs ys : List Common.Ty)
    (ne : xs.length ≠ ys.length) :
    let a := (SequenceBounds.productSource .list xs).2
    let b := (SequenceBounds.productSource .list ys).2
    ¬ append name [.tag tag] a b ∧
      wrap [.tag tag] b ⊑ wrap [.tag tag] .top := by
  intro a b
  constructor
  · intro h
    have le := (append_iff ..).mp h
    exact (SequenceBounds.different_arities name [] .list .list xs ys ne).2.1
      ((SequenceBounds.write_iff ..).mpr le)
  · exact (wrap_iff ..).mpr (CommonNominalTypeBounds.type_below_top _)

end Yulang.SequencePartial
