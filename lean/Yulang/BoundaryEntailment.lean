import Yulang.ValueBoundSchemes

/-!
# Exact elimination of unobserved value ports

Use the finite ValueBounds problem with ground bounds, arbitrary flows
and ground checks. A path follows value flow from supplier to consumer.
Rows stay fixed. A boundary maps each external name to one graph point.
Several names may refer to the same point. We compare literal boundary
assignments, so this sharing is observable even for equivalent types.
-/
namespace Yulang.BoundaryEntailment

open StructuralBase ValueBounds
open ValueUpperBounds (greatest greatest_above greatest_models_of_models models_upper)
open ValueBoundSchemes (expand expand_models models_equivalent variablePart_le_iff
  contribution_below Equivalent)

universe u v
variable {R : Type u} {I : Type v} {n m : Nat} {r : R → R → Prop}
  {p : Problem n R} {q : Problem m R}

/-- Consistency includes all ground comparisons, even in components
disconnected from the observed ports. See ValueBounds.least_models_iff. -/
def Consistent (r : R → R → Prop) (p : Problem n R) := Models r p (least p)

def Allowed (r : R → R → Prop) (p : Problem n R) (i : Fin n) (x : Ty R) :=
  ∀ j, Reaches p i j → ∀ u, .upper j u ∈ p → Subtype r x u

theorem allowed_iff (i : Fin n) (x : Ty R) :
    Allowed r p i x ↔ Subtype r x (greatest p i) := by
  rw [greatest, ValueUpperBounds.le_meetTypes_iff]
  constructor
  · intro h u hu
    obtain ⟨j, mem, path⟩ := (ValueUpperBounds.mem_upperTypes p i u).mp hu
    exact h _ path _ mem
  · exact fun h j path u mem => h u ((ValueUpperBounds.mem_upperTypes p i u).mpr
      ⟨j, mem, path⟩)

def Forced (r : R → R → Prop) (p : Problem n R) (i j : Fin n) :=
  Reaches p i j ∨ Subtype r (greatest p i) (least p j)

/-- If there is no path, a single model can realize the maximum at i
and the minimum at j up to subtyping. This separates the two ports. -/
theorem forced_iff (ok : Consistent r p) (i j : Fin n) :
    (∀ w, Models r p w → Subtype r (w i) (w j)) ↔ Forced r p i j := by
  constructor
  · intro h
    by_cases reach : Reaches p i j
    · exact .inl reach
    right
    let params : Valuation n R := fun k => if k = i then .top else .bottom
    have high : Subtype r (greatest p i) (expand p params i) := by
      refine .trans ?_ (.trans (contribution_below r p params i i (.nil i)) (.unionRight _ _))
      exact .interIntro (by simp [params]; exact .top _) (.refl _)
    have low : Subtype r (expand p params j) (least p j) := by
      refine .unionElim (.refl _) ((variablePart_le_iff r p params j _).mpr ?_)
      intro k path
      have ne : k ≠ i := fun eq => reach (eq ▸ path)
      refine .trans (.interLeft _ _) ?_
      rw [show params k = .bottom from ite_eq_right ne]
      exact .bottom _
    exact .trans high (.trans (h _ (expand_models ok params)) low)
  · rintro (path | cap) w model
    · exact reaches_subtype model.lower path
    · exact .trans (greatest_above (models_upper model) i)
        (.trans cap (least_below model.lower j))

theorem entails_iff (ok : Consistent r p) (i j : Fin n) :
    (∀ w, Models r p w → Subtype r (w i) (w j)) ↔
      Reaches p i j ∨ ∀ x, Allowed r p i x → Subtype r x (least p j) := by
  rw [forced_iff ok, Forced]
  apply or_congr_right
  exact ⟨fun le x h => .trans ((allowed_iff _ _).mp h) le,
    fun h => h _ ((allowed_iff _ _).mpr (.refl _))⟩

/-- Distinct indices can always be distinguished by literal syntax.
Mutual subtyping by itself does not force two syntax trees to coincide. -/
theorem alias_iff (ok : Consistent r p) (i j : Fin n) :
    (∀ w, Models r p w → w i = w j) ↔ i = j := by
  constructor
  · intro h
    apply Decidable.byContradiction
    intro ne
    let x := least p i
    let w : Valuation n R := fun k => if k = i then .union x x else least p k
    have model : Models r p w := by
      refine models_equivalent ok (fun k => ?_)
      by_cases e : k = i
      · subst k
        simp only [w, ↓reduceIte]
        exact ⟨.unionLeft _ _, .unionElim (.refl _) (.refl _)⟩
      · simp only [w, e, ↓reduceIte]
        exact ⟨.refl _, .refl _⟩
    have clash : Ty.union x x = x := by
      have eq := h w model
      rw [show w i = .union x x from ite_eq_left rfl, show w j = least p j from ite_eq_right (Ne.symm ne),
        ← h _ ok] at eq
      exact eq
    have bad := congrArg sizeOf clash
    simp at bad
  · rintro rfl w _
    rfl

def Projects (r : R → R → Prop) (p : Problem n R) (f : I → Fin n) (ρ : I → Ty R) :=
  ∃ w, Models r p w ∧ ∀ a, w (f a) = ρ a

def Fits (r : R → R → Prop) (p : Problem n R) (f : I → Fin n) (ρ : I → Ty R) :=
  (∀ a b, f a = f b → ρ a = ρ b) ∧
  (∀ a, Subtype r (least p (f a)) (ρ a)) ∧
  (∀ a, Subtype r (ρ a) (greatest p (f a))) ∧
  (∀ a b, Forced r p (f a) (f b) → Subtype r (ρ a) (ρ b))

/-- Fix the parameters at visible ports and put bottom everywhere else.
The simultaneous expansion also handles cycles through the boundary. -/
theorem projection_iff (f : I → Fin n) (ρ : I → Ty R) :
    Projects r p f ρ ↔ Consistent r p ∧ Fits r p f ρ := by
  constructor
  · rintro ⟨w, model, eq⟩
    have ok := least_models_of_models model
    refine ⟨ok, ?_, ?_, ?_, ?_⟩
    · intro a b h
      rw [← eq a, ← eq b, h]
    · intro a
      rw [← eq a]
      exact least_below model.lower _
    · intro a
      rw [← eq a]
      exact greatest_above (models_upper model) _
    · intro a b edge
      rw [← eq a, ← eq b]
      exact (forced_iff ok _ _).mpr edge w model
  · classical
    rintro ⟨ok, alias, low, high, edges⟩
    let visible (k : Fin n) := ∃ a, f a = k
    let params : Valuation n R := fun k =>
      if h : visible k then ρ h.choose else .bottom
    have pin (a : I) : params (f a) = ρ a := by
      have h : visible (f a) := ⟨a, rfl⟩
      rw [show params (f a) = ρ h.choose from dite_eq_left h]
      exact alias _ _ h.choose_spec
    let w : Valuation n R := fun k => if visible k then params k else expand p params k
    refine ⟨w, models_equivalent (expand_models ok params) ?_, fun a => ?_⟩
    · intro k
      by_cases mem : visible k
      · obtain ⟨a, rfl⟩ := mem
        rw [show w (f a) = ρ a from (ite_eq_left (show visible (f a) from ⟨a, rfl⟩)).trans (pin a)]
        constructor
        · refine .unionElim (low a) ((variablePart_le_iff r p params _ _).mpr ?_)
          intro i path
          refine .trans (.interLeft _ _) ?_
          by_cases source : visible i
          · obtain ⟨b, rfl⟩ := source
            rw [pin]
            exact edges b a (.inl path)
          · rw [show params i = .bottom from dite_eq_right source]
            exact .bottom _
        · refine .trans ?_ (.trans (contribution_below r p params (f a) (f a) (.nil _))
            (.unionRight _ _))
          exact .interIntro (by rw [pin]; exact .refl _) (high a)
      · rw [show w k = expand p params k from ite_eq_right mem]
        exact ⟨.refl _, .refl _⟩
    · exact (ite_eq_left (show visible (f a) from ⟨a, rfl⟩)).trans (pin a)

/-- Every restriction imposed by q on the boundary already follows
from p. The graphs and even the number of their ports may differ. -/
structure Refines (r : R → R → Prop) (p : Problem n R) (f : I → Fin n)
    (q : Problem m R) (g : I → Fin m) : Prop where
  alias : ∀ a b, g a = g b → f a = f b
  lower : ∀ a, Subtype r (least q (g a)) (least p (f a))
  upper : ∀ a, Subtype r (greatest p (f a)) (greatest q (g a))
  edge : ∀ a b, Forced r q (g a) (g b) → Forced r p (f a) (f b)

theorem refines_iff (f : I → Fin n) (g : I → Fin m) :
    (∀ ρ, Projects r p f ρ → Projects r q g ρ) ↔
      (Consistent r p → Consistent r q ∧ Refines r p f q g) := by
  constructor
  · intro transfer ok
    have restrict (w : Valuation n R) (h : Models r p w) :
        Consistent r q ∧ Fits r q g (w ∘ f) :=
      (projection_iff _ _).mp (transfer _ ⟨w, h, fun _ => rfl⟩)
    have lo := restrict _ ok
    have hi := restrict _ (greatest_models_of_models ok)
    refine ⟨lo.1, ⟨?_, lo.2.2.1, hi.2.2.2.1, ?_⟩⟩
    · intro a b eq
      exact (alias_iff ok _ _).mp fun w h => (restrict w h).2.1 a b eq
    · intro a b edge
      exact (forced_iff ok _ _).mp fun w h => (restrict w h).2.2.2.2 a b edge
  · intro h ρ visible
    obtain ⟨ok, alias, lo, hi, edges⟩ := (projection_iff _ _).mp visible
    obtain ⟨sat, le⟩ := h ok
    exact (projection_iff _ _).mpr ⟨sat, fun a b eq => alias a b (le.alias a b eq),
      fun a => .trans (le.lower a) (lo a), fun a => .trans (hi a) (le.upper a),
      fun a b e => edges a b (le.edge a b e)⟩

/-- Equality of the projected model sets. The numerical names of
internal ports, raw paths and syntactic shapes of bounds need not agree.
If both graphs are inconsistent their projections are both empty. -/
theorem boundary_iff (f : I → Fin n) (g : I → Fin m) :
    (∀ ρ, Projects r p f ρ ↔ Projects r q g ρ) ↔
    (Consistent r p ↔ Consistent r q) ∧ (Consistent r p →
      (∀ a b, f a = f b ↔ g a = g b) ∧
      (∀ a, Equivalent r (least p (f a)) (least q (g a))) ∧
      (∀ a, Equivalent r (greatest p (f a)) (greatest q (g a))) ∧
      (∀ a b, Forced r p (f a) (f b) ↔ Forced r q (g a) (g b))) := by
  constructor
  · intro h
    have pq := (refines_iff f g).mp (fun ρ => (h ρ).mp)
    have qp := (refines_iff g f).mp (fun ρ => (h ρ).mpr)
    refine ⟨⟨fun hp => (pq hp).1, fun hq => (qp hq).1⟩, fun hp => ?_⟩
    obtain ⟨hq, a⟩ := pq hp
    have b := (qp hq).2
    exact ⟨fun i j => ⟨b.alias i j, a.alias i j⟩, fun i => ⟨b.lower i, a.lower i⟩,
      fun i => ⟨a.upper i, b.upper i⟩, fun i j => ⟨b.edge i j, a.edge i j⟩⟩
  · rintro ⟨same, cond⟩ ρ
    constructor
    · apply (refines_iff f g).mpr _ ρ
      intro hp
      obtain ⟨names, lo, hi, edges⟩ := cond hp
      exact ⟨same.mp hp, ⟨fun i j => (names i j).mpr, fun i => (lo i).2,
        fun i => (hi i).1, fun i j => (edges i j).mpr⟩⟩
    · apply (refines_iff g f).mpr _ ρ
      intro hq
      obtain ⟨names, lo, hi, edges⟩ := cond (same.mpr hq)
      exact ⟨same.mpr hq, ⟨fun i j => (names i j).mp, fun i => (lo i).1,
        fun i => (hi i).2, fun i j => (edges i j).mp⟩⟩

end Yulang.BoundaryEntailment
