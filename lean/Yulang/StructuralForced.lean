import Yulang.StructuralReference

/-!
# Structural comparisons forced by matching constructors

Arrow arguments reverse both component orders. Proper record targets
ask once for each visible label, using the first occurrence on both
sides.
-/

namespace Yulang.StructuralDecisions

open SignedStructural

variable {n : Nat} {K : Type u}

private theorem forced_comparison {a b : Ty n K} (h : Subtype a b) :
    Comparison (@RowLe n K) a b :=
  Comparison.complete (leRow := @RowLe n K)
    (fun ab bc o mem => bc o (ab o mem)) h

theorem pair_forced (a b c d : Ty n K) :
    Subtype (.pair a b) (.pair c d) ↔ Subtype a c ∧ Subtype b d := by
  constructor
  · intro h
    cases forced_comparison h with
    | refl => exact ⟨.refl _, .refl _⟩
    | pair left right => exact ⟨left.sound, right.sound⟩
    | record shape => cases shape
  · exact fun ⟨l, r⟩ => .pair l r

theorem variant_forced (i j : Nat) (a b : Ty n K) :
    Subtype (.variant i a) (.variant j b) ↔ i = j ∧ Subtype a b := by
  constructor
  · intro h
    cases forced_comparison h with
    | refl => exact ⟨rfl, .refl _⟩
    | variant payload => exact ⟨rfl, payload.sound⟩
    | record shape => cases shape
  · rintro ⟨rfl, payload⟩
    exact .variant payload

theorem arrow_forced (a b c d : Ty n K) (r s u v : Directed.Row n K) :
    Subtype (.arrow a r b s) (.arrow c u d v) ↔
      RowLe u r ∧ RowLe s v ∧ Subtype c a ∧ Subtype b d := by
  constructor
  · intro h
    cases forced_comparison h with
    | refl => exact ⟨row_refl _, row_refl _, .refl _, .refl _⟩
    | arrow arg input out result => exact ⟨input, result, arg.sound, out.sound⟩
    | record shape => cases shape
  · exact fun ⟨input, result, arg, out⟩ => .arrow arg input out result

theorem fields_forced {a b : Ty n K} (ha : StructuralBase.IsRecord a)
    (hb : StructuralBase.IsRecord b) :
    Subtype a b ↔ ∀ l ∈ (labels b).eraseDups,
      ∃ x y, a.lookup l = some x ∧ b.lookup l = some y ∧ Subtype x y := by
  simp only [List.mem_eraseDups]
  constructor
  · intro h l mem
    obtain ⟨y, hy⟩ := mem_labels_has_lookup b l mem
    cases forced_comparison h with
    | refl => exact ⟨y, y, hy, hy, .refl _⟩
    | record _ _ fields related =>
      obtain ⟨x, hx⟩ := fields l y hy
      exact ⟨x, y, hx, hy, (related l x y hx hy).sound⟩
    | _ => solve | cases ha | cases hb
  · intro fields
    apply StructuralBase.Subtype.record ha hb
    · intro l y hy
      obtain ⟨x, _, hx, _⟩ := fields l (lookup_mem_labels b l y hy)
      exact ⟨x, hx⟩
    · intro l x y hx hy
      obtain ⟨u, v, hu, hv, sub⟩ := fields l (lookup_mem_labels b l y hy)
      cases Option.some.inj (hu.symm.trans hx)
      cases Option.some.inj (hv.symm.trans hy)
      exact sub

end Yulang.StructuralDecisions
