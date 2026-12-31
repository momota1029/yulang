import Yulang.StructuralFocus
import Yulang.StructuralForced

/-!
# Equivalence to the structural order for all signed types

The direction invariant is only needed for the cost theorem. Even if
either side has mixed polarity the result agrees with subtyping.
-/
namespace Yulang.StructuralDecisions.Focus

open SignedStructural
variable {d : Nat} {K : Type u} [DecidableEq K]
local notation "T" => Ty d K

private theorem every_plain (f : Nat → Bool) (ls : List Nat) :
    every plain f ls = true ↔ ∀ i ∈ ls, f i = true := by
  induction ls <;> simp_all [every, plain]

private theorem scan_plain_aux (n : Nat) (a b : T) (bound : nodes a + nodes b ≤ n) :
    scan plain a b = true ↔ Subtype a b := by
  induction n generalizing a b with
  | zero => cases a <;> simp [nodes] at bound
  | succ n ih =>
    rw [scan.eq_def]
    split
    · subst b
      exact iff_of_true rfl (.refl _)
    rename_i ne
    split
    · exact iff_of_true rfl (.bottom _)
    · exact iff_of_true rfl (.top _)
    · rename_i x y _
      rw [nodes] at bound
      exact (Bool.and_eq_true_iff.trans (and_congr (ih x b (by omega)) (ih y b (by omega)))).trans
        (StructuralBase.union_is_join x y b).symm
    · rename_i x y _ _
      rw [nodes] at bound
      exact (Bool.and_eq_true_iff.trans (and_congr (ih a x (by omega)) (ih a y (by omega)))).trans
        (StructuralBase.inter_is_meet x y a).symm
    · rename_i x y z w
      simp only [nodes] at bound
      exact (Bool.and_eq_true_iff.trans (and_congr (ih x z (by omega)) (ih y w (by omega)))).trans
        (pair_forced x y z w).symm
    · rename_i i x j y
      simp only [nodes] at bound
      rw [variant_forced]
      split
      · rename_i h
        exact (ih x y (by omega)).trans (and_iff_right h).symm
      · rename_i h
        simp [plain, h]
    · rename_i x r y s z u w v
      simp only [nodes] at bound
      rw [arrow_forced]
      have input := ih z x (by omega)
      have output := ih y w (by omega)
      split
      · rename_i ok
        have hw := (rowCheck_exact ..).mp ok
        change (scan plain z x && (scan plain y w && rowCheck s v)) = true ↔ _
        simp only [Bool.and_eq_true, input, output, rowCheck_exact]
        exact ⟨fun ⟨l, r, m⟩ => ⟨hw, m, l, r⟩, fun ⟨_, m, l, r⟩ => ⟨l, r, m⟩⟩
      · rename_i fail
        have bad : ¬RowLe u r := fun h => fail ((rowCheck_exact ..).mpr h)
        simp [plain, bad]
    · split
      · rename_i shape
        rw [visible_empty]
        simp only [Bool.and_eq_true, isRecord_exact] at shape
        rw [fields_forced shape.1 shape.2]
        apply (every_plain _ _).trans
        apply forall_congr'
        intro l
        apply forall_congr'
        intro _
        constructor
        · split
          · rename_i u v ha hb
            have su := u.property
            have sv := v.property
            exact fun h => ⟨_, _, field_lookup _ _ _ ha, field_lookup _ _ _ hb,
              (ih u.val v.val (by omega)).mp h⟩
          · exact fun h => (Bool.false_ne_true h).elim
        · rintro ⟨x, y, ha, hb, sub⟩
          have sx := lookup_nodes_lt _ _ _ ha
          have sy := lookup_nodes_lt _ _ _ hb
          rw [field_eq_some _ _ _ ha, field_eq_some _ _ _ hb]
          exact (ih x y (by omega)).mpr sub
      · split
        · exact check_exact signedRowCheck signedRowCheck_exact
            (fun ab bc o mem => bc o (ab o mem)) _ _
        · rename_i bot union top inter pair variant arrow recs mix
          refine iff_of_false Bool.false_ne_true ?_
          intro sub
          cases Comparison.complete (leRow := @RowLe d K)
            (fun ab bc o mem => bc o (ab o mem)) sub with
          | refl => exact ne rfl
          | record ha hb =>
            exact (recs (Bool.and_eq_true_iff.mpr
              ⟨(isRecord_exact _).mpr ha, (isRecord_exact _).mpr hb⟩)).elim
          | interLeft | interRight => exact (mix rfl).elim
          | unionLeft | unionRight => cases a <;> simp [mixed] at mix
          | bottom => exact (bot rfl).elim
          | top => exact (top rfl).elim
          | unionElim => exact (union _ _ rfl).elim
          | interIntro => exact (inter _ _ rfl).elim
          | pair => exact (pair _ _ _ _ rfl rfl).elim
          | variant => exact (variant _ _ _ _ rfl rfl).elim
          | arrow => exact (arrow _ _ _ _ _ _ _ _ rfl rfl).elim

theorem scan_plain (a b : T) : scan plain a b = true ↔ Subtype a b :=
  scan_plain_aux _ a b (Nat.le_refl _)

end Yulang.StructuralDecisions.Focus
