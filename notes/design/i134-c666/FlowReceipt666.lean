import KernelEffectCodec665
import Yulang.RowFlowSchemes

namespace Dots.I134.C666
open Dots.I134.C665 Yulang.Effects Yulang.RowFlowSchemes
open Yulang.Inference (RowTerm)

def rowAlgebra (K : Type) : Algebra (Yulang.Effects.Row K) where
  empty := []
  join := List.append
  le := Yulang.Effects.RowSubset
  refl _ := fun _ h => h
  trans h k := fun _ mem => k _ (h _ mem)
  empty_le _ := by simp [Yulang.Effects.RowSubset]
  join_le_iff a b c := by
    change (∀ o ∈ a++b, o ∈ c) ↔ (∀ o ∈ a, o ∈ c) ∧ (∀ o ∈ b, o ∈ c)
    simp only [List.mem_append,or_imp,forall_and]

def packRows (v : α → SourceEffects) (i : α) : Yulang.Effects.Row ShippedEffect :=
  (v i).map packOccurrence

theorem eval_packRows (v : α → SourceEffects) (row : RowTerm α) :
    eval (rowAlgebra ShippedEffect) (packRows v) row =
    (eval (rowAlgebra SourceEffect) v row).map packOccurrence := by
  induction row with
  | var i => rfl
  | empty => rfl
  | join a b ha hb =>
    change eval (rowAlgebra ShippedEffect) (packRows v) a ++
      eval (rowAlgebra ShippedEffect) (packRows v) b =
      (eval (rowAlgebra SourceEffect) v a ++ eval (rowAlgebra SourceEffect) v b).map packOccurrence
    rw [ha,hb,List.map_append]

theorem equivalent_pack (left right : SourceEffects) :
    Equivalent (rowAlgebra ShippedEffect) (left.map packOccurrence) (right.map packOccurrence) ↔
      Equivalent (rowAlgebra SourceEffect) left right := by
  exact and_congr (row_subset_preserved left right) (row_subset_preserved right left)

theorem constraint_pack (v : Valuation n SourceEffects) (c : Constraint n) :
    c.Holds (rowAlgebra ShippedEffect) (packRows v) ↔
    c.Holds (rowAlgebra SourceEffect) v := by
  unfold Constraint.Holds
  rw [eval_packRows,eval_packRows]
  exact row_subset_preserved _ _

theorem models_pack (p : Problem n) (v : Valuation n SourceEffects) :
    Models (rowAlgebra ShippedEffect) p (packRows v) ↔
    Models (rowAlgebra SourceEffect) p v := by
  unfold Models
  simp only [constraint_pack]

theorem instantiate_pack (s : Scheme n) (v : Valuation n SourceEffects) :
    instantiate (rowAlgebra ShippedEffect) s (packRows v) =
    packRows (instantiate (rowAlgebra SourceEffect) s v) := by
  funext i
  exact eval_packRows v (s i)

theorem pointwise_pack (v w : Valuation n SourceEffects) :
    PointwiseEquivalent (rowAlgebra ShippedEffect) (packRows v) (packRows w) ↔
    PointwiseEquivalent (rowAlgebra SourceEffect) v w := by
  unfold PointwiseEquivalent
  exact forall_congr' (fun i => equivalent_pack (v i) (w i))

/-- A genuinely solved row scheme remains exact on the image of the
receipt codec. No decoder is invented for arbitrary malformed external
valuations and no unspecified row variable is forced to the empty row. -/
theorem solve_models_for_packed_rows (p : Problem n) (s : Scheme n)
    (ok : solve p = .solved s) (v : Valuation n SourceEffects) :
    Models (rowAlgebra ShippedEffect) p (packRows v) ↔
    ∃ free : Valuation n SourceEffects,
      PointwiseEquivalent (rowAlgebra ShippedEffect)
        (instantiate (rowAlgebra ShippedEffect) s (packRows free)) (packRows v) := by
  rw [models_pack,solve_models_exact _ _ _ ok]
  exact exists_congr (fun free => by rw [instantiate_pack,pointwise_pack])

#print axioms rowAlgebra
#print axioms eval_packRows
#print axioms equivalent_pack
#print axioms constraint_pack
#print axioms models_pack
#print axioms instantiate_pack
#print axioms pointwise_pack
#print axioms solve_models_for_packed_rows

end Dots.I134.C666
