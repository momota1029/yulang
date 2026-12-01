import Yulang.GeneralDeclarativeI65I74G21QualifiedOperand537
import Yulang.GeneralDeclarativeI65I74G21VariableScalarBoundary535

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Model Fits)
open CommonRecursiveNominalIntervals (Endpoint)
open Core.PresenceGeneration (TyTerm RowTerm)
open CommonNominalFullCarrier (Equivalent subtype_refl)
open PresenceNormalForm (Atom)
open GeneralDeclarativeWitnessLiteral349 (eqExpr eq_expr)

inductive GroundColor537 where
  | valueBase : Inference.Base → GroundColor537
  | emptyEffect : GroundColor537
  deriving DecidableEq

inductive GroundLeafWire537 where
  | inline (base : Inference.Base)
  | valueRows (name : Nat) (base : Inference.Base) (upper lower : Nat)
  | rowUpperEmpty (name ordinal : Nat)
  deriving DecidableEq

def GroundLeafWire537.color : GroundLeafWire537 → GroundColor537
  | .inline b | .valueRows _ b _ _ => .valueBase b
  | .rowUpperEmpty .. => .emptyEffect

def valueUpperShape537 : Atom Nat → Option (Nat × Inference.Base)
  | .tyLe (.var name) (.base b) => some (name,b)
  | _ => none

def valueLowerShape537 : Atom Nat → Option (Nat × Inference.Base)
  | .tyLe (.base b) (.var name) => some (name,b)
  | _ => none

def emptyEffectUpperShape537 : Atom Nat → Option Nat
  | .rowLe (.var name) .empty => some name
  | _ => none

theorem value_upper_reads_exact_shape537 {a : Atom Nat} {x b} :
    valueUpperShape537 a = some (x,b) ↔ a = .tyLe (.var x) (.base b) := by
  constructor
  · intro h
    unfold valueUpperShape537 at h
    split at h
    · rename_i name base
      cases Option.some.inj h
      rfl
    · cases h
  · rintro rfl
    rfl

theorem value_lower_reads_exact_shape537 {a : Atom Nat} {x b} :
    valueLowerShape537 a = some (x,b) ↔ a = .tyLe (.base b) (.var x) := by
  constructor
  · intro h
    unfold valueLowerShape537 at h
    split at h
    · rename_i base name
      cases Option.some.inj h
      rfl
    · cases h
  · rintro rfl
    rfl

theorem row_upper_reads_empty_effect_not_value_empty_shape537 {a : Atom Nat} {x} :
    emptyEffectUpperShape537 a = some x ↔ a = .rowLe (.var x) .empty := by
  constructor
  · intro h
    unfold emptyEffectUpperShape537 at h
    split at h
    · cases Option.some.inj h
      rfl
    · cases h
  · rintro rfl
    rfl

private theorem actualAtomAt537 {β : Type} {r : Atom Nat → Option β}
    {z : β} {expected : Atom Nat}
    (law : ∀ a, r a = some z ↔ a = expected)
    (rows : List (Atom Nat)) (i : Nat) :
    rows[i]?.bind r = some z ↔ rows[i]? = some expected := by
  constructor
  · intro h
    obtain ⟨a,there,result⟩ := Option.bind_eq_some_iff.mp h
    exact there.trans (congrArg some ((law a).mp result))
  · intro h
    simp [h,(law expected).mpr rfl]

def normalAtoms537 (s : State) := s.current.ordinary.normal.ordinary

def checkGroundLeaf537 (s : State) (op : ObservedOperand537) : GroundLeafWire537 → Bool
  | .inline b =>
      decide (op.typed.parameter.kind = .value) &&
      decide (baseOf op.typed.lowerArg = some b) &&
      eqExpr op.carrier (literalScalar536 b)
  | .valueRows name b upper lower =>
      decide (readDirectLogicalOperand537 op = some (.value name)) &&
      decide ((normalAtoms537 s)[upper]?.bind valueUpperShape537 = some (name,b)) &&
      decide ((normalAtoms537 s)[lower]?.bind valueLowerShape537 = some (name,b))
  | .rowUpperEmpty name ordinal =>
      decide (readDirectLogicalOperand537 op = some (.effectRow name)) &&
      decide ((normalAtoms537 s)[ordinal]?.bind emptyEffectUpperShape537 = some name)

def ExactGroundLeaf537 (s : State) (op : ObservedOperand537) : GroundLeafWire537 → Prop
  | .inline b =>
      op.typed.parameter.kind = .value ∧ op.typed.lowerArg = scalarArgument b ∧
        op.carrier = literalScalar536 b
  | .valueRows name b upper lower =>
      ExactDirectLogicalOperand537 op (.value name) ∧
      (normalAtoms537 s)[upper]? = some (.tyLe (.var name) (.base b)) ∧
      (normalAtoms537 s)[lower]? = some (.tyLe (.base b) (.var name))
  | .rowUpperEmpty name ordinal =>
      ExactDirectLogicalOperand537 op (.effectRow name) ∧
      (normalAtoms537 s)[ordinal]? = some (.rowLe (.var name) .empty)

theorem ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537 {s op wire} :
    checkGroundLeaf537 s op wire = true ↔ ExactGroundLeaf537 s op wire := by
  cases wire with
  | inline b =>
    simp only [checkGroundLeaf537,ExactGroundLeaf537,Bool.and_eq_true,decide_eq_true_eq,
      read_base_is_exact,eq_expr,and_assoc]
  | valueRows name b upper lower =>
    simp only [checkGroundLeaf537,ExactGroundLeaf537,Bool.and_eq_true,decide_eq_true_eq,
      direct_qualified_operand_is_exactly_the_written_lower_reference537,
      actualAtomAt537 (fun _ => value_upper_reads_exact_shape537),
      actualAtomAt537 (fun _ => value_lower_reads_exact_shape537),and_assoc]
  | rowUpperEmpty name ordinal =>
    simp only [checkGroundLeaf537,ExactGroundLeaf537,Bool.and_eq_true,decide_eq_true_eq,
      direct_qualified_operand_is_exactly_the_written_lower_reference537,
      actualAtomAt537 (fun _ => row_upper_reads_empty_effect_not_value_empty_shape537)]

def GroundMeaning537 (m : Model) (op : ObservedOperand537) : GroundColor537 → Prop
  | .valueBase b =>
      ∃ term : TyTerm Nat, op.typed.lowerArg = .inl (.point (.ordinary term)) ∧
        Equivalent (term.eval CommonNominalFullCarrier.model m.assignment) (.base b)
  | .emptyEffect =>
      ∃ expr : RowTerm Nat, op.typed.lowerArg = .inr (.point expr) ∧
        expr.eval CommonNominalFullCarrier.model m.assignment = Common.rowEmpty

theorem exact_typed_ground_leaf_is_valid_in_all_old_fits537
    {s op wire} (ok : checkGroundLeaf537 s op wire = true)
    (m : Model) (fit : Fits s m) :
    GroundMeaning537 m op wire.color := by
  have facts := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp ok
  cases wire with
  | inline b =>
    exact ⟨.base b,facts.2.1,subtype_refl _,subtype_refl _⟩
  | valueRows name b upper lower =>
    exact ⟨.var name,facts.1.2.1,
      exact_ordinary_scalar_bounds_hold_in_every_fitted_value_channel
        (List.mem_of_getElem? facts.2.1) (List.mem_of_getElem? facts.2.2) m fit⟩
  | rowUpperEmpty name ordinal =>
    refine ⟨.var name,facts.1.2.1,?_⟩
    have final : Common.rowLe (m.assignment name).2 Common.rowEmpty :=
      fit.1.1.1.1 _ (List.mem_of_getElem? facts.2)
    funext k
    exact propext ⟨final k,fun no => no.elim⟩

end Yulang.G21OriginalKind535
