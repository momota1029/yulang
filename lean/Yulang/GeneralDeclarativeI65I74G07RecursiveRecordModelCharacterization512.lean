import Yulang.GeneralDeclarativeI65I74G07RecursiveRecordObservation512

set_option backward.isDefEq.respectTransparency false

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

open CommonNominalFullCarrier (Ty Subtype Equivalent observeTy record subtype_trans)
open CommonNominalFullDemand (ProducerLe ProducerEq producerLe_refl producerLe_trans producerLe_record_mono)
open GeneralNominalCenteredHeadMatPatternSemantics (eqv_refl eqv_symm eqv_trans record_congr)
open GeneralDeclarativeHead320 (Models Equation)
open GeneralNominalCommonBridge (Assignment)

theorem a_fixed_point_of_the_same_existing_record_constructor_is_unique_up_to_equivalence512
    (label : Nat) (a b : Ty) (first : Equivalent a (record label a .emptyRecord))
    (last : Equivalent b (record label b .emptyRecord)) : Equivalent a b := by
  have cut (depth : Nat) :
      ProducerEq Common.rowLe (observeTy depth a) (observeTy depth b) := by
    induction depth with
    | zero =>
      have same : observeTy 0 (record label a .emptyRecord) =
        observeTy 0 (record label b .emptyRecord) := rfl
      constructor
      · exact producerLe_trans (first.1 0) (same ▸ last.2 0)
      · exact producerLe_trans (last.1 0) (same ▸ first.2 0)
    | succ d ih =>
      have step {x y : Ty} (below : ProducerLe Common.rowLe (observeTy d x) (observeTy d y)) :
          ProducerLe Common.rowLe (observeTy (d+1) (record label x .emptyRecord))
            (observeTy (d+1) (record label y .emptyRecord)) := by
        exact producerLe_record_mono label below (producerLe_refl (.emptyRecord : CommonNominalFinite.Ty Common.Row))
      exact ⟨producerLe_trans (first.1 (d+1)) (producerLe_trans (step ih.1) (last.2 (d+1))),
        producerLe_trans (last.1 (d+1)) (producerLe_trans (step ih.2) (first.2 (d+1)))⟩
  exact ⟨fun d => (cut d).1,fun d => (cut d).2⟩

def AllParticipatingRecordValues512 (m : Assignment) : Prop :=
  ∀ n ∈ ([0,1,2,3] : List Nat), Equivalent (m n).1 (regularRecordType512 8)

theorem the_genuine_recursive_record_rank_gap_models_are_exactly_the_four_regular_values512
    (m : Assignment) :
    Models actualRegularRecordGap512 m ↔ AllParticipatingRecordValues512 m := by
  constructor
  · intro fit
    have root := a_fixed_point_of_the_same_existing_record_constructor_is_unique_up_to_equivalence512
      8 (m 0).1 (regularRecordType512 8)
      (every_fit_solves_a_real_recursive_record_equation_not_a_numeric_rank_equation512 m fit)
      (regular_record_closes_its_genuine_typed_self_field_equation512 8)
    have child := eqv_trans
      (eqv_symm (every_ordinary_fit_of_this_genuine_gap_identifies_the_root_and_its_written_child512 m fit)) root
    have second : Equivalent (m 1).1 (m 2).1 :=
      fit.2 (⟨1,.variable 2⟩ : Equation) List.mem_cons_self
    have third : Equivalent (m 3).1 (m 0).1 :=
      fit.2 (⟨3,.variable 0⟩ : Equation) (List.mem_cons_of_mem _ List.mem_cons_self)
    intro n active
    simp only [List.mem_cons,List.not_mem_nil,or_false] at active
    rcases active with rfl|rfl|rfl|rfl
    · exact root
    · exact child
    · exact eqv_trans (eqv_symm second) child
    · exact eqv_trans third root
  · intro all
    have h0 := all 0 (by decide)
    have h1 := all 1 (by decide)
    have h2 := all 2 (by decide)
    have h3 := all 3 (by decide)
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro a impossible
      cases impossible
    · intro pair used
      change pair ∈ [(0,1),(2,3)] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl|rfl
      · exact subtype_trans h0.1 h1.2
      · exact subtype_trans h2.1 h3.2
    · intro row used
      change row ∈ [⟨1,.variable 2⟩,⟨3,.variable 0⟩,
        ⟨0,.record 8 (.variable 1) (.primitive .emptyRecord [])⟩] at used
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl|rfl|rfl
      · exact eqv_trans h1 (eqv_symm h2)
      · exact eqv_trans h3 (eqv_symm h0)
      · exact eqv_trans h0 (eqv_trans (regular_record_closes_its_genuine_typed_self_field_equation512 8)
          (record_congr 8 (eqv_symm h1) (eqv_refl _)))

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
