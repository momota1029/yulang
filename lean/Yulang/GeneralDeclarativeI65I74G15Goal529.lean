import Yulang.GeneralDeclarativeI65I74G15WhereWire529
import Yulang.GeneralDeclarativeI65GuardedWhereCenter400
import Yulang.GeneralDeclarativeI65I74G12ExactElectedFrame526

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalWhere529

open GeneralDeclarativeI65 (AuthoredBodyFrame393 frameWhereKids400 OriginalWhereRequest400)
open RetainedFull445 (FullProblem)
open CommonRoleOutermostResolver (Tree)
open SourceSupport502 (SourceLedger502)
open MergedAmbiguity522 (G09OriginalReader522)
open CandidateTape485 (PreElection485)
open OriginalElection524 (Seat524 ExactG10Winner524)
open OriginalDefault526 (SelectedOutputFrame526)

/-- The independent source witnesses, separated into the actual where
forest and the support forest of the same old chosen local rule.
No output report or success of any checker is an input. -/
structure SameSourceWhere529 (R : SourcePrimitives) (p : FullProblem)
    (f : AuthoredBodyFrame393 p.old.state.core p.old.root) where
  event : Event p.old.state p.old.root
  frameExact : event.frame = f
  needs : List (OutputNeed p.old.state)
  trees : List Tree
  safe : ¬ RootCycle p.old.state p.old.root
  selected : R.elected p.old.state p.old.root event needs
  support : SupportForest R p.old.state needs
  children : WhereForest R p.old.state event.kids trees

def SameSourceWhere529.report {R : SourcePrimitives} {p : FullProblem}
    {f : AuthoredBodyFrame393 p.old.state.core p.old.root}
    (x : SameSourceWhere529 R p f) : WhereReport529 :=
  makeWhereReport529 f x.trees

def DiagnosticClause529 {s : GeneralDeclarativeI65.State} {q : Request}
    (f : AuthoredBodyFrame393 s q) (r : WhereReport529) : Prop :=
  ∀ i c, f.decl.requirements[i]? = some c →
    r.clauses[i]? = some (wireOfOriginalClause529 f i c) ∧
    (frameWhereKids400 f)[i]? = some (OriginalWhereRequest400 q i (f.whereFor c))

/-- G15 preserves the elected occurrence and checks the literal ordered
where report against its own actual source. Release and sibling writes
are not claimed by this assertion. -/
def G15Goal : Prop :=
  SourceSupport502.SourceSupply522 →
  ∀ (R : SourcePrimitives) (p : FullProblem) (s : SourceLedger502 p)
    (read : G09OriginalReader522 s) (gate : Option PreElection485) (seat : Seat524)
    (f : SelectedOutputFrame526 read seat) (_ : ExactG10Winner524 read gate seat)
    (x : SameSourceWhere529 R p f.frame),
  ∃ (r : WhereReport529) (check : WhereReport529 → Bool),
    r = x.report ∧
    (∀ offered, check offered = true ↔ offered = r) ∧
    DiagnosticClause529 f.frame r ∧
    Nonempty (SourceTrace R p.old.state p.old.root r.tree (some x.event)) ∧
    x.trees.length = (frameWhereKids400 f.frame).length

end Yulang.GeneralDeclarativeI65.I72.OriginalWhere529
