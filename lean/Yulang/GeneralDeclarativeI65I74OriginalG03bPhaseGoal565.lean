import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerGoal561
import Yulang.GeneralDeclarativeI65I74WhereCohortPoints451
import Yulang.GeneralDeclarativeMergeCenters324

namespace Yulang.GeneralDeclarativeI65.I72.OriginalG03b565

open RetainedFull445 (FullProblem)
open WhereSites450 (ParentSelection)
open WhereSites450.OriginalCohorts451 (ActualPoint)
open SourceSupport502 (OriginalFiniteSourceStage561 AuthoredEquationEvent561)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeCaptureClosure320 (withOrdinary)
open GeneralDeclarativeMergeCenters324 (centerPair)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeGraphRows321 (shapeOf observed)
open GeneralDeclarativeK2Graph321 (Shape)
open GeneralDeclarativeK2Alias321 (AliasCycle)
open PresenceNormalForm (Atom)

abbrev RawState565 := GeneralDeclarativeHead320.State

/-- One actual pair application from original same-role unary where children.
The author equations are read on the independent source tape before applying
the two captured-centre comparisons. No old diagnostic is an input. -/
structure AppliedOriginalCentrePair565 (p : FullProblem) (stage : OriginalFiniteSourceStage561 p)
    (parent : ParentSelection p.old) (before after : RawState565) where
  beforeExact : before = p.old.state.core.current.ordinary
  leftOrdinal : Nat
  rightOrdinal : Nat
  different : leftOrdinal ≠ rightOrdinal
  left : I72.Request
  right : I72.Request
  leftOriginal : parent.children[leftOrdinal]? = some left
  rightOriginal : parent.children[rightOrdinal]? = some right
  sameRole : left.demand.role = right.demand.role
  leftPoint : ActualPoint left
  rightPoint : ActualPoint right
  leftAuthor : AuthoredEquationEvent561 p
  rightAuthor : AuthoredEquationEvent561 p
  leftOnTape : leftAuthor ∈ stage.authors
  rightOnTape : rightAuthor ∈ stage.authors
  rhs : Expr
  leftIs : leftAuthor.row = ⟨leftPoint.center,rhs⟩
  rightIs : rightAuthor.row = ⟨rightPoint.center,rhs⟩
  notSamePhase : ¬ GeneralDeclarativeLowerKnown321.Alias before leftPoint.center rightPoint.center
  applied : after = withOrdinary before (centerPair leftPoint.center rightPoint.center)

/-- Only the old normalized ordinary named-operand lane. Nominal children
are deliberately not interpreted by the old all-positions traversal. -/
inductive OrdinaryLiveShape565 : Shape → Prop where
  | primitive (tag) (xs) : OrdinaryLiveShape565 (.primitive tag xs)
  | record (xs) : OrdinaryLiveShape565 (.record xs)
  | variant (tag child) : OrdinaryLiveShape565 (.variant tag child)

structure ClosedOrdinaryPhase565 (s : RawState565) : Prop where
  comparisons : ∀ a ∈ s.normal.ordinary, ∃ lo hi : Nat, a = Atom.tyLe (.var lo) (.var hi)
  equations : ∀ r ∈ s.equations,
    (∃ n, r.right = .variable n) ∨
    ∃ shape, shapeOf r.right = some shape ∧ OrdinaryLiveShape565 shape

/-- These coordinates are from the actual snapshot. The child is the
original slot in the live normalized shape, not a new raw row ordinal. -/
inductive RawMark565 where
  | interval (ordinal : Nat)
  | comparison (ordinal : Nat)
  | alias (ordinal : Nat) (backwards : Bool)
  | structural (rawOrdinal liveSlot : Nat)
  deriving DecidableEq

structure RawEdge565 where
  src : Nat
  dst : Nat
  mark : RawMark565
  deriving DecidableEq

inductive ActualAfterEdge565 (s : RawState565) : RawEdge565 → Prop where
  | interval {i a b} : s.normal.intervals[i]? = some (a,b) →
      ActualAfterEdge565 s ⟨a,b,.interval i⟩
  | comparison {i a b} : s.normal.ordinary[i]? = some (Atom.tyLe (.var a) (.var b)) →
      ActualAfterEdge565 s ⟨a,b,.comparison i⟩
  | aliasFwd {i a b} : s.equations[i]? = some ⟨a,.variable b⟩ →
      ActualAfterEdge565 s ⟨a,b,.alias i false⟩
  | aliasBack {i a b} : s.equations[i]? = some ⟨a,.variable b⟩ →
      ActualAfterEdge565 s ⟨b,a,.alias i true⟩
  | structural {i j a b exp shape} : s.equations[i]? = some ⟨a,exp⟩ →
      shapeOf exp = some shape → OrdinaryLiveShape565 shape → shape.children[j]? = some b →
      ActualAfterEdge565 s ⟨a,b,.structural i j⟩

structure FreshAfterGraph565 where
  nodes : List Nat
  edges : List RawEdge565
  originals : List (Nat × I72.Request)

/-- Include isolated real left-hand sides and all real request roots.
Edges retain every physical mark, even at duplicate logical endpoints. -/
def ActualAfterNode565 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (n : Nat) : Prop :=
  (∃ e, ActualAfterEdge565 s e ∧ (e.src = n ∨ e.dst = n)) ∨
  (∃ (i : Nat) (r : Equation), s.equations[i]? = some r ∧ r.left = n) ∨
  ∃ (i : Nat) (q : I72.Request) (point : ActualPoint q), parent.children[i]? = some q ∧ point.center = n

def ExactFreshAfterGraph565 {p : FullProblem} (parent : ParentSelection p.old)
    (s : RawState565) (g : FreshAfterGraph565) : Prop :=
  (∀ n, n ∈ g.nodes ↔ ActualAfterNode565 parent s n) ∧
  (∀ e, e ∈ g.edges ↔ ActualAfterEdge565 s e) ∧
  g.originals = parent.children.zipIdx.map (fun (q,i) => (i,q))

def IsDirectedBound565 : RawMark565 → Prop
  | .interval _ | .comparison _ => True
  | _ => False

/-- Weak traversals name actual slots in the fresh finite list. They
cannot use equality or structural rows as directional bound proof. -/
inductive ListedBoundWalk565 (g : FreshAfterGraph565) : Nat → Nat → List Nat → Prop where
  | nil (n : Nat) : ListedBoundWalk565 g n n []
  | cons {i a b c mark rest} : g.edges[i]? = some ⟨a,b,mark⟩ → IsDirectedBound565 mark →
      ListedBoundWalk565 g b c rest → ListedBoundWalk565 g a c (i::rest)

inductive ReturnHop565 where
  | alias (slot : Nat)
  | pairedBounds (there back : List Nat)
  | structural (slot : Nat)

/-- A return wire must come back to its own root and include a real
structural step; mutual bounds and named equalities alone do not reject. -/
inductive ListedReturnWalk565 (g : FreshAfterGraph565) :
    Nat → Nat → Bool → List ReturnHop565 → Prop where
  | nil (n : Nat) : ListedReturnWalk565 g n n false []
  | alias {i a b c ord back strict rest} : g.edges[i]? = some ⟨a,b,.alias ord back⟩ →
      ListedReturnWalk565 g b c strict rest → ListedReturnWalk565 g a c strict (.alias i :: rest)
  | pairedBounds {a b c strict there back rest} : ListedBoundWalk565 g a b there →
      ListedBoundWalk565 g b a back → ListedReturnWalk565 g b c strict rest →
      ListedReturnWalk565 g a c strict (.pairedBounds there back :: rest)
  | structural {i a b c ord live strict rest} : g.edges[i]? = some ⟨a,b,.structural ord live⟩ →
      ListedReturnWalk565 g b c strict rest → ListedReturnWalk565 g a c true (.structural i :: rest)

/-- I-109 stage 5, original one-pair ordinary phase. Re-read the complete
actual after graph. Acceptance is a checked path at the original child's
position, and existence of its finite positive wire is exactly the old
raw K2 judgement on that after graph in this fragment. No safe stamp is
issued by absence, and no per-model quantifier is chosen. -/
def OriginalG03bPhaseGoal565 : Prop :=
  ∀ (p : FullProblem) (stage : OriginalFiniteSourceStage561 p)
    (parent : ParentSelection p.old) (before after : RawState565),
    AppliedOriginalCentrePair565 p stage parent before after →
    ClosedOrdinaryPhase565 before → ClosedOrdinaryPhase565 after →
    ∃ g : FreshAfterGraph565, ExactFreshAfterGraph565 parent after g ∧
      ∃ check : Nat → List ReturnHop565 → Bool,
        (∀ i wire, check i wire = true ↔
          ∃ (q : I72.Request) (point : ActualPoint q), g.originals[i]? = some (i,q) ∧
            ListedReturnWalk565 g point.center point.center true wire) ∧
        ∀ (i : Nat) (q : I72.Request) (point : ActualPoint q), parent.children[i]? = some q →
          ((∃ wire, check i wire = true) ↔ AliasCycle after (observed after) point.center)

end Yulang.GeneralDeclarativeI65.I72.OriginalG03b565
