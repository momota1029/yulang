import Yulang.GeneralDeclarativeI65I74RecordProbeModelTransport504
import Yulang.CommonNominalFullConstructors

namespace Yulang.GeneralDeclarativeI65.I72.SourceSupport502
open GeneralNominalCenteredHeadMatExpressions (Expr value values)
open GeneralNominalMaterialization (Mode)
open CommonNominalFullCarrier
  (Equivalent Ty nominal_regular_invariant_exact common_pair_iff common_variant_iff)
open GeneralDeclarativeRecordIntervals330 (direct projected_below)
open OpenTail414 (exactExpressionHead496)

private theorem exact_field_is_a_real_first_field504 {e child : Expr} {tag : Nat}
    (read : readRigidStep502 e (.field tag) = some child) :
    ∃ tail, e = .record tag child tail := by
  cases e <;> try contradiction
  case record label payload rest =>
    by_cases h : label = tag
    · have eq : payload = child := by simpa [readRigidStep502,h] using read
      exact ⟨rest,by cases h; cases eq; rfl⟩
    · simp [readRigidStep502,h] at read

private theorem exact_variant_is_a_real_payload504 {e child : Expr} {tag : Nat}
    (read : readRigidStep502 e (.variant tag) = some child) : e = .variant tag child := by
  cases e <;> try contradiction
  case variant label payload =>
    by_cases h : label = tag
    · have eq : payload = child := by simpa [readRigidStep502,h] using read
      cases h; cases eq; rfl
    · simp [readRigidStep502,h] at read

private theorem exact_primitive_child_is_a_real_pair_slot504 {e child : Expr} {i : Nat}
    (read : readRigidStep502 e (.primitive i) = some child) :
    ∃ left right, e = .primitive .pair [left,right] ∧
      ((i = 0 ∧ child = left) ∨ (i = 1 ∧ child = right)) := by
  cases e <;> try contradiction
  case primitive tag args =>
    cases tag with
    | pair =>
      rcases args with _ | ⟨a,_ | ⟨b,_ | ⟨c,rest⟩⟩⟩ <;>
        simp only [readRigidStep502,exactExpressionHead496] at read <;> try contradiction
      refine ⟨a,b,rfl,?_⟩
      cases i with
      | zero => exact .inl ⟨rfl,(Option.some.inj read).symm⟩
      | succ i =>
        cases i with
        | zero => exact .inr ⟨rfl,(Option.some.inj read).symm⟩
        | succ i => simp at read
    | scalar | emptyRecord | exactEmpty =>
      cases args <;> simp [readRigidStep502,exactExpressionHead496] at read

private theorem exact_nominal_child_is_an_original_value_slot504 {e child : Expr} {name i : Nat}
    (read : readRigidStep502 e (.nominal name i) = some child) :
    ∃ xs, e = .nominal name xs ∧ xs[i]? = some child := by
  cases e <;> try contradiction
  case nominal ctor args =>
    by_cases h : ctor = name
    · exact ⟨args,by cases h; rfl,by simpa [readRigidStep502,h] using read⟩
    · simp [readRigidStep502,h] at read

private theorem denotations_are_map504 (vars : Mode → Nat → Ty) (md : Mode) (xs : List Expr) :
    values vars md xs = xs.map (value vars md) := by
  induction xs with
  | nil => rfl
  | cons a as ih => simp [values,ih]

/-- All cases are the existing ordinary constructors, with the exact
child readers. In particular a nominal child uses the established
invariant value-argument semantics, never a native syntax address. -/
theorem same_ordinary_rigid_step_preserves_model_equivalence504
    (leftVars rightVars : Mode → Nat → Ty) {lhs rhs left right : Expr}
    {step : OriginProbeStep502}
    (leftRead : readRigidStep502 lhs step = some left)
    (rightRead : readRigidStep502 rhs step = some right)
    (same : Equivalent (value leftVars .actual lhs) (value rightVars .actual rhs)) :
    Equivalent (value leftVars .actual left) (value rightVars .actual right) := by
  cases step with
  | field tag =>
    obtain ⟨lt,rfl⟩ := exact_field_is_a_real_first_field504 leftRead
    obtain ⟨rt,rfl⟩ := exact_field_is_a_real_first_field504 rightRead
    exact ⟨projected_below tag false (direct ..) (direct ..) same.1,
      projected_below tag false (direct ..) (direct ..) same.2⟩
  | variant tag =>
    obtain rfl := exact_variant_is_a_real_payload504 leftRead
    obtain rfl := exact_variant_is_a_real_payload504 rightRead
    exact ⟨(common_variant_iff tag ..).mp same.1,(common_variant_iff tag ..).mp same.2⟩
  | primitive i =>
    obtain ⟨ll,lr,rfl,hl⟩ := exact_primitive_child_is_a_real_pair_slot504 leftRead
    obtain ⟨rl,rr,rfl,hr⟩ := exact_primitive_child_is_a_real_pair_slot504 rightRead
    have up := (common_pair_iff (value leftVars .actual ll) (value leftVars .actual lr)
      (value rightVars .actual rl) (value rightVars .actual rr)).mp same.1
    have down := (common_pair_iff (value rightVars .actual rl) (value rightVars .actual rr)
      (value leftVars .actual ll) (value leftVars .actual lr)).mp same.2
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · obtain ⟨_,rfl⟩ := hr.resolve_right (fun h => by cases h.1)
      exact ⟨up.1,down.1⟩
    · obtain ⟨_,rfl⟩ := hr.resolve_left (fun h => by cases h.1)
      exact ⟨up.2,down.2⟩
  | nominal name i =>
    obtain ⟨ls,rfl,hl⟩ := exact_nominal_child_is_an_original_value_slot504 leftRead
    obtain ⟨rs,rfl,hr⟩ := exact_nominal_child_is_an_original_value_slot504 rightRead
    have args := ((nominal_regular_invariant_exact name name ..).mp same.1).2.2
    have one : ((values leftVars .actual ls).map Sum.inl : List CommonNominalFullCarrier.Argument)[i]? =
        some (.inl (value leftVars .actual left)) := by
      simp [denotations_are_map504,List.getElem?_map,hl]
    have two : ((values rightVars .actual rs).map Sum.inl : List CommonNominalFullCarrier.Argument)[i]? =
        some (.inl (value rightVars .actual right)) := by
      simp [denotations_are_map504,List.getElem?_map,hr]
    exact args i _ _ one two

end Yulang.GeneralDeclarativeI65.I72.SourceSupport502
