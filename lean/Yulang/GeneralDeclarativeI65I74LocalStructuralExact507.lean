import Yulang.GeneralDeclarativeI65I74LocalStructuralRead507

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeHead320 (Read)

mutual
/-- Completeness ignores the identity of auxiliary old bound proofs but never
changes a physical row, expression, mode, lexical capture, or argument name. -/
theorem local_structural_search_covers_any_original_checked_wire507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (n : Nat) (code : Expr) (w : G06ReadWire499)
    (yes : checkG06Read499 s c m n code w = true) :
    (localStructuralWire507 s (originalIndexedBoundTable506 s) c m n code).isSome = true := by
  cases w with
  | capture there back =>
    cases code <;> try contradiction
    rename_i b
    obtain ⟨wire,h⟩ := Option.isSome_iff_exists.mp
      (old_checked_variable_wire_can_be_rebuilt_locally507 s c m n b there back yes)
    rw [localStructuralWire507]
    exact Option.isSome_iff_exists.mpr ⟨wire,(keep_checked_wire_exact507 ..).mpr
      ⟨h,returned_fixed_variable_wire_checks507 s c m n b h⟩⟩
  | unary row child w =>
    cases code <;> try contradiction
    rename_i t e
    obtain ⟨stored,childOk⟩ := Bool.and_eq_true_iff.mp yes
    have atRow := a_checked_original_row_appears_at_its_actual_structural_placement506
      s row n (.variant t (.variable child)) (structuralUnaryChild506 t) child
      (by simp [structuralUnaryChild506]) stored
    obtain ⟨wire,h⟩ := Option.isSome_iff_exists.mp
      (local_structural_search_covers_any_original_checked_wire507 s c m child e w childOk)
    have ok := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ h
    rw [localStructuralWire507]
    refine first_checked_old_wire_finds_any_checked_candidate507 atRow
      (b := .unary row child wire) ?_ ?_
    · simp [h]
    · exact Bool.and_eq_true_iff.mpr ⟨stored,ok⟩
  | binary row l r wl wr =>
    cases code <;> try contradiction
    · rename_i t e f
      obtain ⟨stored,sub⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨lo,ro⟩ := Bool.and_eq_true_iff.mp sub
      have atRow := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row n (.record t (.variable l) (.variable r)) (structuralBinaryChildren506 (some t)) (l,r)
        (by simp [structuralBinaryChildren506]) stored
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_wire507 s c m l e wl lo)
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_wire507 s c m r f wr ro)
      have lx := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hx
      have ry := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hy
      rw [localStructuralWire507]
      refine first_checked_old_wire_finds_any_checked_candidate507 atRow
        (b := .binary row l r x y) ?_ ?_
      · simp [hx,hy]
      · exact Bool.and_eq_true_iff.mpr ⟨stored,Bool.and_eq_true_iff.mpr ⟨lx,ry⟩⟩
    · rename_i e f
      obtain ⟨stored,sub⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨lo,ro⟩ := Bool.and_eq_true_iff.mp sub
      have atRow := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row n (.join (.variable l) (.variable r)) (structuralBinaryChildren506 none) (l,r)
        (by simp [structuralBinaryChildren506]) stored
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_wire507 s c m l e wl lo)
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_wire507 s c m r f wr ro)
      have lx := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hx
      have ry := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hy
      rw [localStructuralWire507]
      refine first_checked_old_wire_finds_any_checked_candidate507 atRow
        (b := .binary row l r x y) ?_ ?_
      · simp [hx,hy]
      · exact Bool.and_eq_true_iff.mpr ⟨stored,Bool.and_eq_true_iff.mpr ⟨lx,ry⟩⟩
  | app row forest =>
    cases code <;> try contradiction
    · rename_i k es
      obtain ⟨stored,sub⟩ := Bool.and_eq_true_iff.mp yes
      have atRow := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row n (.primitive k (forest.names.map Expr.variable))
        (structuralApplicationChildren506 (.primitive k es)) forest.names
        (by simp [structuralApplicationChildren506,stored_application_variable_sequence_is_recovered_in_its_exact_order506])
        stored
      obtain ⟨xs,hxs⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_forest507 s c m es forest sub)
      obtain ⟨same,ok⟩ := local_structural_forest_passes_with_its_actual_names507 _ _ _ _ _ _ hxs
      rw [localStructuralWire507]
      refine first_checked_old_wire_finds_any_checked_candidate507 atRow (b := .app row xs) ?_ ?_
      · simp [hxs]
      · simp only [checkG06Read499,same,stored,ok,Bool.and_self]
    · rename_i k es
      obtain ⟨stored,sub⟩ := Bool.and_eq_true_iff.mp yes
      have atRow := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row n (.nominal k (forest.names.map Expr.variable))
        (structuralApplicationChildren506 (.nominal k es)) forest.names
        (by simp [structuralApplicationChildren506,stored_application_variable_sequence_is_recovered_in_its_exact_order506])
        stored
      obtain ⟨xs,hxs⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_forest507 s c .actual es forest sub)
      obtain ⟨same,ok⟩ := local_structural_forest_passes_with_its_actual_names507 _ _ _ _ _ _ hxs
      rw [localStructuralWire507]
      refine first_checked_old_wire_finds_any_checked_candidate507 atRow (b := .app row xs) ?_ ?_
      · simp [hxs]
      · simp only [checkG06Read499,same,stored,ok,Bool.and_self]
termination_by structural w

theorem local_structural_search_covers_any_original_checked_forest507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (es : List Expr)
    (w : G06ReadForest499) (yes : checkG06ReadForest499 s c m es w = true) :
    (localStructuralForest507 s (originalIndexedBoundTable506 s) c m es w.names).isSome = true := by
  cases w with
  | nil =>
    cases es with
    | nil => simp [G06ReadForest499.names,localStructuralForest507]
    | cons _ _ => contradiction
  | cons n child later =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨one,rest⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨x,hx⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_wire507 s c m n e child one)
      obtain ⟨y,hy⟩ := Option.isSome_iff_exists.mp
        (local_structural_search_covers_any_original_checked_forest507 s c m es later rest)
      have xOk := local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ hx
      obtain ⟨same,yOk⟩ := local_structural_forest_passes_with_its_actual_names507 _ _ _ _ _ _ hy
      rw [G06ReadForest499.names,localStructuralForest507]
      refine Option.isSome_iff_exists.mpr ⟨.cons n x y,(keep_checked_wire_exact507 ..).mpr ⟨?_,?_⟩⟩
      · simp [hx,hy]
      · simp [G06ReadForest499.names,same,checkG06ReadForest499,xOk,yOk]
termination_by structural w
end

theorem local_structural_producer_is_exact_for_the_old_read507
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode) (n : Nat) (e : Expr) :
    (localStructuralWire507 s (originalIndexedBoundTable506 s) c m n e).isSome = true ↔ Read s c m n e := by
  constructor
  · intro yes
    obtain ⟨w,ok⟩ := Option.isSome_iff_exists.mp yes
    exact checked_g06_recursive_read_proves_existing_read499 _ _ _ _ _
      w (local_structural_wire_always_passes_old_checker507 _ _ _ _ _ _ ok)
  · intro read
    obtain ⟨w,ok⟩ := existing_read_has_finite_g06_wire499 read
    exact local_structural_search_covers_any_original_checked_wire507 s c m n e w ok

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
