import Yulang.I145IntervalReadbackC697

/-! One-sided elimination used by the display rule: when the *whole*
output has the tested polarity, a parameter may be instantiated at a
genuine endpoint. Otherwise keep the ordinary quantifier or a suspended
internal constraint. Arrow positions reverse both the value and row test. -/
namespace Yulang.I145.C697.Polar

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Emitter
open Yulang.I145.C697.Parametric
open Yulang.I145.C697.Clamp (Le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

def active (k : Name n) (j : Name n) : Bool := decide (j = k)

theorem extendsAt (γ : Name n → Computation) (k : Name n) {a b : Computation}
    (order : Le a b) : widening (active k) (changed γ k a) (changed γ k b) :=
  ⟨fun j => by
    by_cases eq : j = k
    · subst j
      simpa only [changed_at] using order
    · rw [changed_else _ _ _ _ eq,changed_else _ _ _ _ eq]
      exact comp_refl _,
    fun j h => by
      have ne : j ≠ k := by simpa [active] using h
      rw [changed_else _ _ _ _ ne,changed_else _ _ _ _ ne]⟩

theorem code_direction (γ : Name n → Computation) (k : Name n)
    (c : Code n) (sign : Sign) (h : valuesPositive (active k) sign c.ty = true)
    (e : rowsPositive (active k) sign c.row = true)
    (a b : Computation) (order : Le a b) :
    follows Le sign (c.eval Common.model (changed γ k a))
      (c.eval Common.model (changed γ k b)) := by
  have w := extendsAt γ k order
  have eqTy := compatible_ty (active k) sign c.ty _ _ w h
  have eqRow := compatible_rows (active k) sign c.row _ _ w e
  cases sign <;> exact ⟨eqTy,eqRow⟩

theorem lower_endpoint_exact (γ : Name n → Computation) (k : Name n)
    (c : Code n) (h : valuesPositive (active k) .pos c.ty = true)
    (bound : Computation → Prop) (lo out : Computation)
    (accepted : bound lo) (least : ∀ t, bound t → Le lo t) :
    (∃ t, bound t ∧ Le (c.eval Common.model (changed γ k t)) out) ↔
      Le (c.eval Common.model (changed γ k lo)) out := by
  constructor
  · rintro ⟨v,yes,upper⟩
    exact le_trans _ _ _ (code_direction γ k c .pos h (positive_row _ _) lo v (least v yes)) upper
  · exact fun h => ⟨lo,accepted,h⟩

theorem upper_endpoint_exact (γ : Name n → Computation) (k : Name n)
    (c : Code n) (h : valuesPositive (active k) .neg c.ty = true)
    (rows : rowsPositive (active k) .neg c.row = true)
    (bound : Computation → Prop) (hi out : Computation)
    (accepted : bound hi) (greatest : ∀ t, bound t → Le t hi) :
    (∃ t, bound t ∧ Le (c.eval Common.model (changed γ k t)) out) ↔
      Le (c.eval Common.model (changed γ k hi)) out := by
  constructor
  · rintro ⟨v,yes,upper⟩
    exact le_trans _ _ _ (code_direction γ k c .neg h rows v hi (greatest v yes)) upper
  · exact fun h => ⟨hi,accepted,h⟩

def endpoint (k : Name n) (v c : Code n) : Code n :=
  c.subst (select k v)

theorem endpoint_eval (k : Name n) (v c : Code n) (γ : Name n → Computation) :
    (endpoint k v c).eval Common.model γ =
      c.eval Common.model (changed γ k (v.eval Common.model γ)) := by
  rw [endpoint,CompTerm.eval_subst]
  congr 1
  funext i
  by_cases same : i = k <;> simp [select,changed,same]

namespace Examples

def input : Name 0 := localName 0
def code : Code 0 :=
  .pure (.arrow (.var input) .empty (.base .int) .empty)

theorem test_negative : valuesPositive (active input) .neg code.ty = true :=
  rfl

theorem simplify_unused_domain (γ : Name 0 → Computation) (out : Computation) :
    (∃ t : Computation, Le (code.eval Common.model (changed γ input t)) out) ↔
      Le ((endpoint input (.pure .top) code).eval Common.model γ) out := by
  rw [endpoint_eval]
  -- The result depends on the value coordinate of the domain only. The
  -- row coordinates of unused arguments do not enter this example.
  constructor
  · rintro ⟨a,typed⟩
    have flips : Le (code.eval Common.model (changed γ input (Common.model.top,Common.rowEmpty)))
        (code.eval Common.model (changed γ input a)) := by
      change Comp.le Common.model (Yulang.I145.C697.Arrow.fnValue (.top,Common.rowEmpty)
        (Yulang.I143.C679.LetEta.pure (.base .int)) Common.rowEmpty)
        (Yulang.I145.C697.Arrow.fnValue ((changed γ input a input).1,Common.rowEmpty)
          (Yulang.I143.C679.LetEta.pure (.base .int)) Common.rowEmpty)
      apply (Yulang.I145.C697.Arrow.arrow_le _ _ _ _ _ _).mpr
      exact ⟨⟨Yulang.CommonEffectTypeNormalisation.subtype_top _,Common.rowLe_refl _⟩,
        comp_refl _,Common.rowLe_refl _⟩
    exact le_trans _ _ _ flips typed
  · exact fun h => ⟨(.top,Common.rowEmpty),h⟩

end Examples
end Yulang.I145.C697.Polar
