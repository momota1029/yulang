import Yulang.GeneralDeclarativeI65I74G21GroundColorFidelity537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonRoleOutermostResolver (All₂)
open GeneralDeclarativeI65 (State Model Fits)
open CommonDeclaredNominalInspection (Kind)

def GroundColor537.kind : GroundColor537 → Kind
  | .valueBase _ => .value
  | .emptyEffect => .row

theorem checked_leaf_color_keeps_its_original_kind537 {s o w}
    (yes : checkGroundLeaf537 s o w = true) : w.color.kind = o.typed.parameter.kind := by
  have h := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp yes
  cases w with
  | inline => exact h.1.symm
  | valueRows => exact h.1.1.symm
  | rowUpperEmpty => exact h.1.1.symm

def readGroundRows537 (s : State) :
    List ObservedOperand537 → List GroundLeafWire537 → Option (List GroundColor537)
  | [],[] => some []
  | o::os,w::ws => do
      if checkGroundLeaf537 s o w then
        let rs ← readGroundRows537 s os ws
        pure (w.color::rs)
      else none
  | _,_ => none

inductive ExactGroundRows537 (s : State) :
    List ObservedOperand537 → List GroundLeafWire537 → List GroundColor537 → Prop
  | nil : ExactGroundRows537 s [] [] []
  | cons : ExactGroundLeaf537 s o w → ExactGroundRows537 s os ws cs →
      ExactGroundRows537 s (o::os) (w::ws) (w.color::cs)

theorem ground_table_replays_every_source_operand_and_its_specific_wire537 {s os ws cs} :
    readGroundRows537 s os ws = some cs ↔ ExactGroundRows537 s os ws cs := by
  constructor
  · induction os generalizing ws cs with
    | nil =>
      cases ws with
      | nil =>
        intro h
        cases Option.some.inj h
        exact .nil
      | cons w ws => simp [readGroundRows537]
    | cons o os ih =>
      cases ws with
      | nil => simp [readGroundRows537]
      | cons w ws =>
        intro h
        unfold readGroundRows537 at h
        split at h
        · rename_i yes
          obtain ⟨out,part,complete⟩ := Option.bind_eq_some_iff.mp h
          cases Option.some.inj complete
          exact .cons (ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp yes) (ih part)
        · cases h
  · intro h
    induction h with
    | nil => rfl
    | cons front tail ih =>
      simp [readGroundRows537,ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr front,ih]

theorem grounded_table_retains_all_kind_tags_and_meanings_in_one_fitted_model537
    {s os ws cs} (ran : readGroundRows537 s os ws = some cs) (m : Model) (fit : Fits s m) :
    cs.map GroundColor537.kind = os.map (fun o => o.typed.parameter.kind) ∧
      All₂ (GroundMeaning537 m) os cs := by
  have read := ground_table_replays_every_source_operand_and_its_specific_wire537.mp ran
  clear ran
  induction read with
  | nil => exact ⟨rfl,.nil⟩
  | cons one _ ih =>
    have ok := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr one
    have k := checked_leaf_color_keeps_its_original_kind537 ok
    exact ⟨by simp [k,ih.1],.cons (exact_typed_ground_leaf_is_valid_in_all_old_fits537 ok m fit) ih.2⟩

theorem alternate_complete_ground_tables_do_not_depend_on_which_bounds_were_supplied537
    {s os ws zs cs ds} (l : readGroundRows537 s os ws = some cs)
    (r : readGroundRows537 s os zs = some ds) (m : Model) (fit : Fits s m) :
    cs = ds := by
  have h := (grounded_table_retains_all_kind_tags_and_meanings_in_one_fitted_model537 l m fit).2
  have k := (grounded_table_retains_all_kind_tags_and_meanings_in_one_fitted_model537 r m fit).2
  clear l r fit
  induction h generalizing ds with
  | nil => cases k; rfl
  | cons one rest ih =>
    cases k with
    | cons other later =>
      rw [ground_color_is_unique_in_the_same_old_model537 one other,ih later]

end Yulang.G21OriginalKind535
