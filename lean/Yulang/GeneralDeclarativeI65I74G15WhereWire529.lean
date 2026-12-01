import Yulang.GeneralDeclarativeI65I72FixedGoal402
import Yulang.GeneralDeclarativeWitnessTree349

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393)
open GeneralDeclarations (Clause)
open CommonRoleOutermostResolver (Tree)
open GeneralDeclarativeWitnessTree349 (eqTree eq_tree)

structure ClauseWire529 where
  declarationOrdinal : Nat
  clauseOrdinal : Nat
  literal : Clause
  childOccurrence : List Nat
  role : Nat
  arguments : List (Nat × Nat × Nat)
  outputs : List (Nat × Nat)
  deriving DecidableEq, Repr

def wireOfOriginalClause529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (i : Nat) (c : Clause) : ClauseWire529 :=
  let d := (f.whereFor c).demand
  ⟨f.ordinal,i,c,q.occurrence ++ [i],d.role,
    d.arguments.map (fun a => (a.lower,a.center,a.upper)),
    d.outputs.map (fun a => (a.name,a.target))⟩

def originalClauseTape529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) : List ClauseWire529 :=
  f.decl.requirements.zipIdx.map fun (c,i) => wireOfOriginalClause529 f i c

def readOriginalClause529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (i : Nat) : Option ClauseWire529 :=
  f.decl.requirements[i]?.map (wireOfOriginalClause529 f i)

theorem clause_tape_uses_the_exact_literal_clause_at_each_physical_ordinal529
    {s : GeneralDeclarativeI65.State} {q : Request} (f : AuthoredBodyFrame393 s q)
    (i : Nat) : (originalClauseTape529 f)[i]? = readOriginalClause529 f i := by
  unfold originalClauseTape529 readOriginalClause529
  rw [List.getElem?_map,List.getElem?_zipIdx]
  cases f.decl.requirements[i]? <;> simp

structure WhereReport529 where
  clauses : List ClauseWire529
  tree : Tree
  deriving Repr

def makeWhereReport529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (children : List Tree) : WhereReport529 :=
  ⟨originalClauseTape529 f,.selected f.decl.id children⟩

def checkWhereReport529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (children : List Tree) (r : WhereReport529) : Bool :=
  decide (r.clauses = originalClauseTape529 f) && eqTree r.tree (.selected f.decl.id children)

theorem where_report_checker_compares_whole_tape_and_ordered_diagnostic_tree529
    {s : GeneralDeclarativeI65.State} {q : Request} (f : AuthoredBodyFrame393 s q)
    (children : List Tree) (r : WhereReport529) :
    checkWhereReport529 f children r = true ↔ r = makeWhereReport529 f children := by
  unfold checkWhereReport529
  rw [Bool.and_eq_true,decide_eq_true_eq,eq_tree]
  cases r
  simp [makeWhereReport529]

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
