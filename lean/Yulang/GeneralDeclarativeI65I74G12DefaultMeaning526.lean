import Yulang.GeneralDeclarativeI65I74G12ScopedCompletion526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalDefault526

open GeneralDeclarativeI65 (AuthoredBodyFrame393 actualNamedMixedRead401 evaluateMixedRhs401 sourceRead401
  source_and_lexically_instantiated_tree_read_same_model401)
open GeneralDeclarativeWhere319 (Capture)
open ResidualScope508 (actualWriteEquation509 typed_rhs_code_preserves_actual_model_value509)
open CommonNominalFullCarrier (Ty)

def PositionalRead526 (q : I72.Request) (m : I72.Model)
    (_ : CommonDeclaredNominalInspection.Kind) (n : Nat) (_ : Unit) : Option (Ty × Common.Row) :=
  (q.demand.arguments[n]?).map (fun arg => m.assignment arg.center)

theorem default_source_evaluation_does_not_use_the_frame_input_function_or_a_guessed_point526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} (f : AuthoredBodyFrame393 s q)
    (m : I72.Model) (r n : Nat) (rhs : Roles.Term) :
    sourceRead401 m (f.slots (.default r n rhs)) = PositionalRead526 q m := by
  funext _ j u
  cases get : q.demand.arguments[j]? <;> simp [sourceRead401,PositionalRead526,AuthoredBodyFrame393.slots,get]

theorem the_ordinary_serialized_write_of_a_real_default_evaluates_at_its_fixed_target_from_centers_only526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {f : AuthoredBodyFrame393 s q}
    {i : Fin q.demand.outputs.length} (out : AuthoredOutputSlot526 f i)
    (m : I72.Model) (r name : Nat) (rhs : Roles.Term) (default : out.body = .default r name rhs) :
    ∃ ty, actualWriteEquation509 m out.wire = some (q.demand.outputs[i].target,ty) ∧
      evaluateMixedRhs401 (PositionalRead526 q m) out.plan = some ty := by
  obtain ⟨ty,actual,fromSource⟩ := source_and_lexically_instantiated_tree_read_same_model401
    out.plan out.rhs out.formed m
  have read := default_source_evaluation_does_not_use_the_frame_input_function_or_a_guessed_point526 f m r name rhs
  have h : sourceRead401 m (f.slots out.body) = PositionalRead526 q m := default.symm ▸ read
  rw [h] at fromSource
  refine ⟨ty,?_,fromSource⟩
  unfold actualWriteEquation509 AuthoredOutputSlot526.wire
  rw [typed_rhs_code_preserves_actual_model_value509,actual]
  rfl

theorem changing_models_away_from_all_original_role_centers_preserves_a_default_value_even_if_target_changes526
    {s : GeneralDeclarativeI65.State} {q : I72.Request} {f : AuthoredBodyFrame393 s q}
    {i : Fin q.demand.outputs.length} (out : AuthoredOutputSlot526 f i)
    (m m' : I72.Model) (r n : Nat) (rhs : Roles.Term) (default : out.body = .default r n rhs)
    (agree : ∀ arg ∈ q.demand.arguments, m.assignment arg.center = m'.assignment arg.center) :
    actualWriteEquation509 m out.wire = actualWriteEquation509 m' out.wire := by
  have reads : PositionalRead526 q m = PositionalRead526 q m' := by
    funext _ j u
    unfold PositionalRead526
    cases got : q.demand.arguments[j]? with
    | none => rfl
    | some c => simp [agree c (List.mem_of_getElem? got)]
  obtain ⟨a,wa,va⟩ := the_ordinary_serialized_write_of_a_real_default_evaluates_at_its_fixed_target_from_centers_only526
    out m r n rhs default
  obtain ⟨b,wb,vb⟩ := the_ordinary_serialized_write_of_a_real_default_evaluates_at_its_fixed_target_from_centers_only526
    out m' r n rhs default
  rw [reads] at va
  cases Option.some.inj (va.symm.trans vb)
  exact wa.trans wb.symm

end Yulang.GeneralDeclarativeI65.I72.OriginalDefault526
