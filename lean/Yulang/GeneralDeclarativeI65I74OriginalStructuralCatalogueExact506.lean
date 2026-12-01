import Yulang.GeneralDeclarativeI65I74OriginalStructuralWireCatalogue506

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr)

mutual
/-- Each successful old structural wire at an arbitrary capture has a listed
replacement at that same capture. Rows keep their exact old physical indices;
only the auxiliary bound path may be replaced by a reconstructed old path. -/
theorem original_structural_wire_catalogue_covers_each_accepted_read506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (name : Nat) (code : Expr) (w : G06ReadWire499)
    (yes : checkG06Read499 s c m name code w = true) :
    ∃ alternative ∈ originalStructuralWireCatalogue506 s name code,
      checkG06Read499 s c m name code alternative = true := by
  cases w with
  | capture there back =>
    cases code <;> try contradiction
    rename_i n
    simpa only [originalStructuralWireCatalogue506] using a_variable_read_can_use_an_enumerated_old_path_pair506 s c m name n there back yes
  | unary row child wire =>
    cases code <;> try contradiction
    rename_i tag e
    obtain ⟨stored,inner⟩ := Bool.and_eq_true_iff.mp yes
    have available := a_checked_original_row_appears_at_its_actual_structural_placement506
      s row name (.variant tag (.variable child)) (structuralUnaryChild506 tag) child
      (by simp [structuralUnaryChild506]) stored
    obtain ⟨alt,listed,good⟩ :=
      original_structural_wire_catalogue_covers_each_accepted_read506 s c m child e wire inner
    refine ⟨.unary row child alt,?_,Bool.and_eq_true_iff.mpr ⟨stored,good⟩⟩
    rw [originalStructuralWireCatalogue506]
    exact List.mem_flatMap.mpr ⟨(row,child),available,List.mem_map.mpr ⟨alt,listed,rfl⟩⟩
  | binary row l r wl wr =>
    cases code <;> try contradiction
    · rename_i label e f
      obtain ⟨stored,inner⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨lh,rh⟩ := Bool.and_eq_true_iff.mp inner
      have placement := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row name (.record label (.variable l) (.variable r)) (structuralBinaryChildren506 (some label))
        (l,r) (by simp [structuralBinaryChildren506]) stored
      obtain ⟨x,xin,xGood⟩ := original_structural_wire_catalogue_covers_each_accepted_read506 s c m l e wl lh
      obtain ⟨y,yin,yGood⟩ := original_structural_wire_catalogue_covers_each_accepted_read506 s c m r f wr rh
      refine ⟨.binary row l r x y,?_,Bool.and_eq_true_iff.mpr ⟨stored,Bool.and_eq_true_iff.mpr ⟨xGood,yGood⟩⟩⟩
      rw [originalStructuralWireCatalogue506]
      exact List.mem_flatMap.mpr ⟨(row,l,r),placement,
        List.mem_flatMap.mpr ⟨x,xin,List.mem_map.mpr ⟨y,yin,rfl⟩⟩⟩
    · rename_i e f
      obtain ⟨stored,inner⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨lh,rh⟩ := Bool.and_eq_true_iff.mp inner
      have placement := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row name (.join (.variable l) (.variable r)) (structuralBinaryChildren506 none)
        (l,r) (by simp [structuralBinaryChildren506]) stored
      obtain ⟨x,xin,xGood⟩ := original_structural_wire_catalogue_covers_each_accepted_read506 s c m l e wl lh
      obtain ⟨y,yin,yGood⟩ := original_structural_wire_catalogue_covers_each_accepted_read506 s c m r f wr rh
      refine ⟨.binary row l r x y,?_,Bool.and_eq_true_iff.mpr ⟨stored,Bool.and_eq_true_iff.mpr ⟨xGood,yGood⟩⟩⟩
      rw [originalStructuralWireCatalogue506]
      exact List.mem_flatMap.mpr ⟨(row,l,r),placement,
        List.mem_flatMap.mpr ⟨x,xin,List.mem_map.mpr ⟨y,yin,rfl⟩⟩⟩
  | app row forest =>
    cases code <;> try contradiction
    · rename_i ctor es
      obtain ⟨stored,inner⟩ := Bool.and_eq_true_iff.mp yes
      have placement := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row name (.primitive ctor (forest.names.map Expr.variable))
        (structuralApplicationChildren506 (.primitive ctor es)) forest.names
        (by simp [structuralApplicationChildren506,stored_application_variable_sequence_is_recovered_in_its_exact_order506])
        stored
      obtain ⟨alt,listed,names,good⟩ :=
        original_structural_forest_catalogue_covers_each_accepted_forest506 s c m es forest inner
      refine ⟨.app row alt,?_,?_⟩
      · rw [originalStructuralWireCatalogue506]
        exact List.mem_flatMap.mpr ⟨(row,forest.names),placement,List.mem_map.mpr ⟨alt,listed,rfl⟩⟩
      · simp only [checkG06Read499,names,stored,good,Bool.and_self]
    · rename_i ctor es
      obtain ⟨stored,inner⟩ := Bool.and_eq_true_iff.mp yes
      have placement := a_checked_original_row_appears_at_its_actual_structural_placement506
        s row name (.nominal ctor (forest.names.map Expr.variable))
        (structuralApplicationChildren506 (.nominal ctor es)) forest.names
        (by simp [structuralApplicationChildren506,stored_application_variable_sequence_is_recovered_in_its_exact_order506])
        stored
      obtain ⟨alt,listed,names,good⟩ :=
        original_structural_forest_catalogue_covers_each_accepted_forest506 s c .actual es forest inner
      refine ⟨.app row alt,?_,?_⟩
      · rw [originalStructuralWireCatalogue506]
        exact List.mem_flatMap.mpr ⟨(row,forest.names),placement,List.mem_map.mpr ⟨alt,listed,rfl⟩⟩
      · simp only [checkG06Read499,names,stored,good,Bool.and_self]
termination_by structural w

theorem original_structural_forest_catalogue_covers_each_accepted_forest506
    (s : GeneralDeclarativeHead320.State) (c : Nat → Capture) (m : Mode)
    (es : List Expr) (w : G06ReadForest499) (yes : checkG06ReadForest499 s c m es w = true) :
    ∃ alternative ∈ originalStructuralForestCatalogue506 s es w.names,
      alternative.names = w.names ∧ checkG06ReadForest499 s c m es alternative = true := by
  cases w with
  | nil =>
    cases es with
    | nil =>
      exact ⟨.nil,by rw [G06ReadForest499.names,originalStructuralForestCatalogue506]; exact List.mem_cons_self,
        rfl,rfl⟩
    | cons _ _ => contradiction
  | cons n x xs =>
    cases es with
    | nil => contradiction
    | cons e es =>
      obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp yes
      obtain ⟨y,listed,h⟩ :=
        original_structural_wire_catalogue_covers_each_accepted_read506 s c m n e x head
      obtain ⟨ys,rest,names,good⟩ :=
        original_structural_forest_catalogue_covers_each_accepted_forest506 s c m es xs tail
      refine ⟨.cons n y ys,?_,?_,Bool.and_eq_true_iff.mpr ⟨h,good⟩⟩
      · rw [G06ReadForest499.names,originalStructuralForestCatalogue506]
        exact List.mem_flatMap.mpr ⟨y,listed,List.mem_map.mpr ⟨ys,rest,rfl⟩⟩
      · exact congrArg (n::·) names
termination_by structural w
end

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
