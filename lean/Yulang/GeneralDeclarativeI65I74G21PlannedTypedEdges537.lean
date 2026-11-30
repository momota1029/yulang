import Yulang.GeneralDeclarativeI65I74G21TypedFiniteGraph537
import Yulang.GeneralDeclarativeI65I74G21FullTypedObservation537

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open CommonDeclaredNominalInspection (Kind)
open GeneralDeclarativeI65 (State)

structure GraphCell537 (n : Nat) where
  exportKey : Option TypedLogicalPlace537
  label : SortedNode537 n
  deriving DecidableEq

abbrev GraphTable537 (n : Nat) := Fin n → GraphCell537 n

inductive EdgeWire537 (n : Nat) where
  | rooted (target : Fin n)
  | ground (target : Fin n) (source : GroundLeafWire537)
  deriving DecidableEq

def readPlannedEdge537 (s : State) (table : GraphTable537 n) (arg : ObservedOperand537) :
    EdgeWire537 n → Option (Kind × Fin n)
  | .rooted j => do
      let here ← readDirectLogicalOperand537 arg
      if (table j).exportKey = some here ∧ (table j).label.kind = arg.typed.parameter.kind then
        some (arg.typed.parameter.kind,j)
      else none
  | .ground j cert =>
      if checkGroundLeaf537 s arg cert && decide ((table j).label = .ground cert.color) then
        some (arg.typed.parameter.kind,j)
      else none

def ExactPlannedEdge537 (s : State) (table : GraphTable537 n) (arg : ObservedOperand537) :
    EdgeWire537 n → (Kind × Fin n) → Prop
  | .rooted j, out => out = (arg.typed.parameter.kind,j) ∧
    ∃ address, ExactDirectLogicalOperand537 arg address ∧
      (table j).exportKey = some address ∧ (table j).label.kind = arg.typed.parameter.kind
  | .ground j cert, out => out = (arg.typed.parameter.kind,j) ∧
    ExactGroundLeaf537 s arg cert ∧ (table j).label = .ground cert.color

theorem typed_edge_replay_has_the_same_written_name_or_proved_color537
    {s : State} {table : GraphTable537 n} {arg wire out} :
    readPlannedEdge537 s table arg wire = some out ↔ ExactPlannedEdge537 s table arg wire out := by
  cases wire with
  | rooted j =>
    constructor
    · intro h
      obtain ⟨address,found,matchOut⟩ := Option.bind_eq_some_iff.mp h
      split at matchOut
      · rename_i agree
        exact ⟨(Option.some.inj matchOut).symm,address,
          direct_qualified_operand_is_exactly_the_written_lower_reference537.mp found,agree.1,agree.2⟩
      · cases matchOut
    · rintro ⟨rfl,address,proper,keys,kind⟩
      have seen := direct_qualified_operand_is_exactly_the_written_lower_reference537.mpr proper
      simp [readPlannedEdge537,seen,keys,kind]
  | ground j cert =>
    unfold readPlannedEdge537 ExactPlannedEdge537
    by_cases h : checkGroundLeaf537 s arg cert = true
    · have localRule := ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mp h
      by_cases tag : (table j).label = .ground cert.color
      · simp [h,tag,localRule,eq_comm]
      · simp [h,tag]
    · have no := mt ground_leaf_checker_iff_original_local_syntax_and_atom_ordinals537.mpr h
      simp [h,no]

def readPlannedEdges537 (s : State) (table : GraphTable537 n) :
    List ObservedOperand537 → List (EdgeWire537 n) → Option (List (Kind × Fin n))
  | [],[] => some []
  | a::as,p::ps => do
      let edge ← readPlannedEdge537 s table a p
      let more ← readPlannedEdges537 s table as ps
      pure (edge::more)
  | _,_ => none

inductive ExactPlannedEdges537 (s : State) (table : GraphTable537 n) :
    List ObservedOperand537 → List (EdgeWire537 n) → List (Kind × Fin n) → Prop
  | nil : ExactPlannedEdges537 s table [] [] []
  | cons : ExactPlannedEdge537 s table a p edge → ExactPlannedEdges537 s table as ps es →
    ExactPlannedEdges537 s table (a::as) (p::ps) (edge::es)

theorem typed_edges_replay_the_complete_ordered_actual_operand_list537
    {s table rows ws out} :
    readPlannedEdges537 (n:=n) s table rows ws = some out ↔
      ExactPlannedEdges537 s table rows ws out := by
  constructor
  · induction rows generalizing ws out with
    | nil =>
      cases ws with
      | nil =>
        intro h
        cases Option.some.inj h
        exact .nil
      | cons h t => simp [readPlannedEdges537]
    | cons a as ih =>
      cases ws with
      | nil => simp [readPlannedEdges537]
      | cons p ps =>
        intro yes
        obtain ⟨head,localRead,rs⟩ := Option.bind_eq_some_iff.mp yes
        obtain ⟨tail,all,got⟩ := Option.bind_eq_some_iff.mp rs
        cases Option.some.inj got
        exact .cons (typed_edge_replay_has_the_same_written_name_or_proved_color537.mp localRead) (ih all)
  · intro h
    induction h with
    | nil => rfl
    | cons head rs ih =>
      simp [readPlannedEdges537,typed_edge_replay_has_the_same_written_name_or_proved_color537.mpr head,ih]

theorem an_exact_edge_plan_preserves_every_original_kind_including_unvisited_ones537
    {s table rows ws out} (done : ExactPlannedEdges537 (n:=n) s table rows ws out) :
    out.map Prod.fst = rows.map (fun a => a.typed.parameter.kind) := by
  induction done with
  | nil => rfl
  | @cons a p edge as ps es head _ ih =>
    cases p <;> rw [head.1] <;> simp [ih]

end Yulang.G21OriginalKind535
