import Yulang.GeneralDeclarativeI65I74G21AuthoredMixedRecursiveFixture537

set_option maxRecDepth 30000
set_option maxHeartbeats 12000000
namespace Yulang.G21OriginalKind535.Actual.Cyclic537

open GeneralDeclarativeI65 (Fits Model)
open CommonNominalFullCarrier (Row Ty Equivalent nominal observeTy subtype_refl)

def recLayer537 : CommonNominalSyntax.Layer Row (Nat ⊕ CommonNominalSyntax.State Row) :=
  .nominal 9 [.inl (.inl 0),.inl (.inl 0),
    .inl (.inr (.node (.base .unit))),.inl (.inr (.node (.base .int)))]

def recState537 : CommonNominalSyntax.State Row :=
  .block [recLayer537] 0

def fittedCycleTy537 : Ty := CommonNominalSyntax.graph Row recState537

def unfoldedCycleTy537 : Ty :=
  nominal 9 [.inl fittedCycleTy537,.inl fittedCycleTy537,.inl (.base .unit),.inl (.base .int)]

theorem existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537 :
    Equivalent fittedCycleTy537 unfoldedCycleTy537 := by
  have observations (depth : Nat) :
      observeTy depth fittedCycleTy537 = observeTy depth unfoldedCycleTy537 := by
    cases depth <;> rfl
  constructor
  · intro depth
    rw [←observations depth]
    exact CommonNominalFullDemand.producerLe_refl _
  · intro depth
    rw [observations depth]
    exact CommonNominalFullDemand.producerLe_refl _

def recursiveValueAt537 (name : Nat) : Ty :=
  if name = 1 ∨ name = 5 then fittedCycleTy537
  else if name = 15 then .base .int else .base .unit

def actualCyclicModel537 : Model :=
  ⟨fun name => (recursiveValueAt537 name,Common.rowEmpty),fun _ => none,
    fun name => if name = 1 ∨ name = 5 then some sameNumberLeft537
      else if name = 2 ∨ name = 6 then some right else none⟩

/-- Nonvacuity of the original state, not a theorem that the scoped
structural quotient realizes every notion of declared type equality. -/
theorem mixed_recursive_source_state_has_an_actual_regular_fitted_model537 :
    Fits recursiveState537 actualCyclicModel537 := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro row known
    change row ∈ [PresenceNormalForm.Atom.rowLe (.var 5) .empty,.rowLe (.var 12) .empty] at known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl|rfl <;> exact fun _ h => h
  · intro _ h; cases h
  · intro row known
    change row ∈ [sameNumberRaw537,secondRawNominal537,rawLeaf] at known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl|rfl|rfl
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact existing_kernel_recursive_block_is_equivalent_to_its_one_step_unfolding537
    · exact ⟨subtype_refl _,subtype_refl _⟩
  · intro _ h; cases h
  · intro origin known
    change origin ∈ [{lo with endpoint := sameNumberLeft537},hi,
      ⟨5,secondDemand537.occurrence,sameNumberLeft537⟩,
      ⟨6,secondDemand537.occurrence,right⟩] at known
    simp only [List.mem_cons,List.not_mem_nil,or_false] at known
    rcases known with rfl|rfl|rfl|rfl <;> rfl

end Yulang.G21OriginalKind535.Actual.Cyclic537
