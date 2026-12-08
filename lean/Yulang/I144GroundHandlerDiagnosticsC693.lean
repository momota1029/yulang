import Yulang.I144UniformRelayControlsC693

/-! A negative support decision reports the uncovered local scope and
does not serve as a negative typing result. Paths are on the trusted
resolved AST, not authored byte positions. -/
namespace Yulang.I144.C693.GenericFamily.HandlerDiagnostics
open Yulang.I141.C675 (Resolved)

inductive Edge where
  | body | value | function | argument | left | right | condition | yes | no | action | returns | operation
  deriving Repr, DecidableEq

structure Gap where
  path : List Edge
  declarationSlot : Nat
  locals : Nat
  deriving Repr, DecidableEq

def here (table : List (Decl n)) (op : Nat) (arm : Resolved s) : List Gap :=
  match table[op]? with
  | none => []
  | some row =>
    if decide (row.locals = 0) || (discoverPlus (table := table) row arm).isSome then []
    else [⟨[],op,row.locals⟩]

def addEdge (edge : Edge) (xs : List Gap) : List Gap :=
  xs.map (fun x => { x with path := edge::x.path })

def gaps (table : List (Decl n)) : Resolved s → List Gap
  | .var _ | .lit _ | .emptyRecord => []
  | .lam a => addEdge .body (gaps table a)
  | .letE a b => addEdge .value (gaps table a) ++ addEdge .body (gaps table b)
  | .app f a => addEdge .function (gaps table f) ++ addEdge .argument (gaps table a)
  | .pair a b | .record _ a b => addEdge .left (gaps table a) ++ addEdge .right (gaps table b)
  | .branch g a b => addEdge .condition (gaps table g) ++ addEdge .yes (gaps table a) ++ addEdge .no (gaps table b)
  | .fst a | .snd a | .field _ a | .variant _ a | .request _ a | .boundary _ a => addEdge .body (gaps table a)
  | .handler _ op a b c => here table op c ++ addEdge .action (gaps table a) ++ addEdge .returns (gaps table b) ++
      addEdge .operation (gaps table c)

theorem at_empty (edge : Edge) (xs : List Gap) : (addEdge edge xs).isEmpty = xs.isEmpty := by
  cases xs <;> rfl

theorem here_empty (table : List (Decl n)) (op : Nat) (arm : Resolved s) :
    (here table op arm).isEmpty =
      (((table[op]?).map (fun r => decide (r.locals = 0) || (discoverPlus (table := table) r arm).isSome))).getD true := by
  cases r : table[op]? with
  | none => simp [here,r]
  | some row =>
    cases h : (decide (row.locals = 0) || (discoverPlus (table := table) row arm).isSome)
    all_goals simp [here,r,h]
    all_goals rfl

theorem append_empty (xs ys : List A) : (xs ++ ys).isEmpty = (xs.isEmpty && ys.isEmpty) := by
  cases xs <;> cases ys <;> rfl

theorem gaps_exact (table : List (Decl n)) (t : Resolved s) :
    (gaps table t).isEmpty = supportedHandlers table t := by
  induction t <;> simp_all only [gaps,supportedHandlers,at_empty,here_empty,append_empty,List.isEmpty_nil]

open C690.Fragment (Program)
open Yulang.I142.C677 (Input)
open GroundSchema

def groundGaps (i : Input s) : List Gap := gaps (schema i.declarations) i.body

theorem support_report_exact (i : Input s) :
    (groundGaps i).isEmpty = Plus.supported i := gaps_exact _ _

theorem actual_fallback_from_gap (i : Input s) (h : (groundGaps i).isEmpty = false) :
    Plus.run (Program.ground (n := n) i) = GroundSchema.run (Program.ground (n := n) i) :=
  Plus.inherited_unsupported i ((support_report_exact i).symm.trans h)

def underLambda : Input 1 :=
  { Plus.Controls.mutated with body := .lam Plus.Controls.mutated.body }

theorem locates_nested_private_handler :
    groundGaps underLambda = [⟨[.body],0,1⟩] := by
  let rs := schema Plus.Controls.mutated.declarations
  let r := declaration Yulang.I143.C687.EchoApply.declaration
  let arm : Resolved 1 := .pair (.var 0) (.app (.var 1) (.var 0))
  have bad : Plus.supported Plus.Controls.mutated = false := rfl
  change ((((decide (r.locals = 0) || (discoverPlus (table := rs) r arm).isSome) && true) && true) && true) = false at bad
  have no : (decide (r.locals = 0) || (discoverPlus (table := rs) r arm).isSome) = false := by
    simpa only [Bool.and_true] using bad
  have lookup : rs[0]? = some r := rfl
  have one : here rs 0 arm = [⟨[],0,1⟩] := by
    simp [here,lookup,no]
    rfl
  change addEdge .body (here rs 0 arm ++ [] ++ [] ++ []) = _
  rw [one]
  rfl

theorem uniform_width_has_no_gap :
    groundGaps Plus.UniformRelayControls.input = [] := by
  have good := Plus.UniformRelayControls.supported_width
  cases e : groundGaps Plus.UniformRelayControls.input with
  | nil => rfl
  | cons gap tail =>
    have certificate := support_report_exact Plus.UniformRelayControls.input
    rw [e,good] at certificate
    contradiction

end Yulang.I144.C693.GenericFamily.HandlerDiagnostics
