import RelayIngress672

namespace Dots.I134.C672.RelayFlow
open Dots.I134.C672 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask Yulang.Effects

abbrev Key := OperationKey Bytes Bytes Unit
abbrev RowVal := Bytes → Yulang.Effects.Row Key

structure Flow where
  parameter : Bytes
  source : RowExpr Bytes Key
  authorized : RowExpr Bytes Key
  file : String
  declared : Range
  use' : Range

def relocate (base : Nat) (p : Range) : Range :=
  ⟨base + p.lo, base + p.hi⟩

def expression : Dots.I134.C672.Row.Receipt → RowExpr Bytes Key
  | .pure _ _ => .empty
  | .operation _ _ origin => .head (builtOperation origin.names.family origin.names.operation).key

def compile (i : Ingress.Ingress) : Flow :=
  let start := i.headerBlock.origin.lo
  ⟨i.header.parameter,expression i.bindingRow,.var i.header.parameter,
    i.headerBlock.origin.path,relocate start (Relay.parameterWindow i.header),
    relocate start (Relay.returnRowWindow i.header)⟩

def Solves (p : Flow) (assignment : RowVal) : Prop :=
  RowSubset (p.source.eval assignment) (p.authorized.eval assignment)

def check (p : Flow) (assignment : RowVal) : Bool :=
  (p.source.eval assignment).all (fun item => decide (item ∈ p.authorized.eval assignment))

def Written (i : Ingress.Ingress) (assignment : RowVal) : Prop :=
  match i.bindingRow with
  | .pure _ _ => True
  | .operation _ _ origin =>
      builtOperation origin.names.family origin.names.operation ∈ assignment i.header.parameter

theorem expression_evaluates_to_precise_source_row (r : Dots.I134.C672.Row.Receipt) (assignment : RowVal) :
    (expression r).eval assignment = Dots.I134.C672.Row.exactRow r := by
  cases r <;> rfl

theorem check_iff_row_subset (flow : Flow) (assignment : RowVal) :
    check flow assignment = true ↔ Solves flow assignment := by
  simp [check,Solves,RowSubset,List.all_eq_true]

theorem all_assignments_match_written_lower_to_upper_flow (i : Ingress.Ingress)
    (assignment : RowVal) : Solves (compile i) assignment ↔ Written i assignment := by
  unfold Solves compile
  simp only [expression_evaluates_to_precise_source_row,RowExpr.eval]
  cases eq : i.bindingRow <;> simp [Written,eq,Dots.I134.C672.Row.exactRow,RowSubset]

theorem compile_keeps_distinct_physical_slots (i : Ingress.Ingress) :
    (compile i).declared.hi < (compile i).use'.lo := by
  have e := Relay.declared_binder_and_its_return_row_are_disjoint i.header
  simp only [compile,relocate]
  omega

theorem adding_authorized_occurrences_cannot_break_a_solution
    (i : Ingress.Ingress) (a b : RowVal) (steps : RowSubset (a i.header.parameter) (b i.header.parameter))
    (h : Solves (compile i) a) : Solves (compile i) b := by
  have x := (all_assignments_match_written_lower_to_upper_flow _ _).mp h
  apply (all_assignments_match_written_lower_to_upper_flow _ _).mpr
  cases e : i.bindingRow with
  | pure loc q => simp [Written,e]
  | operation loc q src =>
    simp only [Written,e] at x ⊢
    exact steps _ x

theorem pure_source_has_nontrivial_covariant_extension
    (i : Ingress.Ingress) (loc : Binding.Location) (q : Query)
    (noneffect : i.bindingRow = .pure loc q) (atom : Occurrence Key) :
    Solves (compile i) (fun _ => [atom]) ∧
      ¬ RowSubset ((compile i).authorized.eval (fun _ => [atom]))
                  ((compile i).source.eval (fun _ => [atom])) := by
  constructor
  · apply (all_assignments_match_written_lower_to_upper_flow _ _).mpr
    simp [Written,noneffect]
  · simp [compile,expression,noneffect,RowExpr.eval,RowSubset]

#print axioms expression_evaluates_to_precise_source_row
#print axioms check_iff_row_subset
#print axioms all_assignments_match_written_lower_to_upper_flow
#print axioms compile_keeps_distinct_physical_slots
#print axioms adding_authorized_occurrences_cannot_break_a_solution
#print axioms pure_source_has_nontrivial_covariant_extension
end Dots.I134.C672.RelayFlow
