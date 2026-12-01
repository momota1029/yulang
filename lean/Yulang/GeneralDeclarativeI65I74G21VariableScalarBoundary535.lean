import Yulang.GeneralDeclarativeI65I74G21IndependentProjection535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeI65 (State Model Fits)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open PresenceNormalForm (Atom)
open CommonRecursiveNominalIntervals (Endpoint)

theorem exact_ordinary_scalar_bounds_hold_in_every_fitted_value_channel
    {s : State} {slot : Nat} {base : Inference.Base}
    (forward : (Atom.tyLe (.var slot) (.base base) : Atom Nat) ∈ s.current.ordinary.normal.ordinary)
    (backward : (Atom.tyLe (.base base) (.var slot) : Atom Nat) ∈ s.current.ordinary.normal.ordinary)
    (m : Model) (fit : Fits s m) :
    Equivalent (m.assignment slot).1 (.base base) :=
  ⟨fit.1.1.1.1 _ forward,fit.1.1.1.1 _ backward⟩

namespace Actual

def variableRight : Endpoint Nat := .nominal 9 [Fixture.row 7,Fixture.val 14,Fixture.row 15,Fixture.val 5]
def typedScalarRows : List (Atom Nat) :=
  [.tyLe (.var 5) (.base .int),.tyLe (.base .int) (.var 5)]
def valueConfirmed : State := {s with current := {s.current with ordinary := {s.current.ordinary with normal := ⟨typedScalarRows,[]⟩}}, origins := [lo,{hi with endpoint := variableRight}]}
def valueConfirmedModel : Model :=
  {literalModel with nativeSyntax := fun i => if i = 2 then some variableRight else literalModel.nativeSyntax i}

theorem confirmed_variable_case_has_a_genuine_fitted_model535 :
    Fits valueConfirmed valueConfirmedModel := by
  refine ⟨⟨⟨⟨?_,?_⟩,?_⟩,?_⟩,?_⟩
  · intro a atRow
    change a ∈ [.tyLe (.var 5) (.base .int),.tyLe (.base .int) (.var 5)] at atRow
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atRow
    rcases atRow with rfl|rfl <;> exact subtype_refl _
  · intro _ h; cases h
  · intro _ h; cases h
  · intro _ h; cases h
  · intro a atOrigin
    change a ∈ [lo,{hi with endpoint := variableRight}] at atOrigin
    simp only [List.mem_cons,List.not_mem_nil,or_false] at atOrigin
    rcases atOrigin with rfl|rfl <;> rfl

theorem literal_projector_need_not_accept_even_when_variable_is_int_in_every_model535 :
    (∀ m, Fits valueConfirmed m → Equivalent (m.assignment 5).1 (.base .int)) ∧
      checkOriginalKindTape valueConfirmed q ok Fixture.complete = true ∧
      projectOriginalMixedHead valueConfirmed q ok Fixture.complete = none ∧
      Fits valueConfirmed valueConfirmedModel := by
  refine ⟨?_,by decide +kernel,rfl,confirmed_variable_case_has_a_genuine_fitted_model535⟩
  intro m fit
  exact exact_ordinary_scalar_bounds_hold_in_every_fitted_value_channel
    (show (Atom.tyLe (.var 5) (.base .int) : Atom Nat) ∈
      valueConfirmed.current.ordinary.normal.ordinary from List.mem_cons_self)
    (show (Atom.tyLe (.base .int) (.var 5) : Atom Nat) ∈
      valueConfirmed.current.ordinary.normal.ordinary from List.mem_cons_of_mem _ List.mem_cons_self)
    m fit

end Actual
end Yulang.G21OriginalKind535
