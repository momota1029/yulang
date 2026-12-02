import Yulang.GeneralDeclarativeI65I74SurfaceSolvedReceiverGraph584

/-! Frozen next step. A source-ordered finite head check for an actual
solved unary nominal list receiver, without dialect/variance invention or
the old raw all-model head. This is a local ordinary routing boundary:
the final NFR checker, output writes and body correctness are outside. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3
open SolvedReceiver584
open SolvedWhere583
open CommonRoleRegularGraph (Graph successors)

inductive Mark where
  | unconfirmed
  | namedMismatch
  | captureReady
  | reachedK2 (probe : Probe)
  deriving DecidableEq, Repr

structure Row where
  ordinal : Nat
  source : Nat
  parentRole : Nat
  receiverSlot : Nat
  itemPoint : Nat
  mark : Mark
  deriving DecidableEq, Repr

inductive Outcome where
  | reachedK2 (sites : List Probe)
  | uniqueWhereFree (ordinal : Nat)
  | noPositiveVerdict
  deriving DecidableEq, Repr

structure Routing where
  rows : List Row
  outcome : Outcome
  deriving DecidableEq, Repr

def confirmed : Mark → Bool
  | .unconfirmed => false
  | _ => true

def reached : Row → Option Probe
  | ⟨_,_,_,_,_,.reachedK2 p⟩ => some p
  | _ => none

def ready : Row → Option Nat
  | ⟨i,_,_,_,_,.captureReady⟩ => some i
  | _ => none

/-- An unconfirmed head never itself yields a rejection. Keep every
original reached lexical location, not an arbitrary error-site priority. -/
def OutcomeFits (o : Outcome) (rows : List Row) : Prop :=
  match o with
  | .reachedK2 ps => ps = rows.filterMap reached ∧ ps ≠ []
  | .uniqueWhereFree i =>
    rows.filterMap reached = [] ∧ rows.filterMap ready = [i] ∧ ∀ r ∈ rows, confirmed r.mark = true
  | .noPositiveVerdict =>
    rows.filterMap reached = [] ∧
      ¬ ∃ i, rows.filterMap ready = [i] ∧ ∀ r ∈ rows, confirmed r.mark = true

/-- Independent classification against the actual declaration, exact
registry flag, and already certified solved record observation. The
child is reached only by an original list-variable head and its own
literal where (not by walking the variable capture of an unused item). -/
def OriginalRow (f : File) (q : Nat) (c : Call) (root : Nat) (p : TypedPrefix)
    (st : Stage) (a : ValueComponent) (s : Scheme) (x : Row) : Prop :=
  ∃ (r : RegistryReceipt) (d : Impl),
    st.registry[x.ordinal]? = some r ∧ LookupImpl f x.ordinal x.source d ∧
    r.source = x.source ∧ r.declaration.role = key root ∧ x.parentRole = key root ∧
    x.receiverSlot = p.call.receiverSlot ∧ x.itemPoint = a.itemSlot ∧
    match x.mark with
    | .unconfirmed => r.certified = false
    | .namedMismatch => r.certified = true ∧ ∃ n, d.head = .named n
    | .captureReady =>
      r.certified = true ∧ (∃ v, d.head = .list v) ∧ d.prereq = none ∧
        r.declaration.head = [.app listKey [.var (key x.source)]]
    | .reachedK2 b =>
      r.certified = true ∧ (∃ v, d.head = .list v) ∧
        r.declaration.head = [.app listKey [.var (key x.source)]] ∧
        WrittenProbe f q c a s b ∧
        b.receipt.parent.registryOrdinal = x.ordinal ∧ b.receipt.parent.source = x.source ∧
        b.receipt.parentRole = key root ∧ b.receipt.pointSlot = x.itemPoint

/-- Exact source-order addresses of every candidate for the lexical
role, including unconfirmed rows and rigid named mismatches. -/
def registryAddresses (root : Nat) (st : Stage) : List (Nat × Nat) :=
  st.registry.zipIdx.filterMap fun (r,j) =>
    if r.declaration.role = key root then some (j,r.source) else none

def rowAddress (r : Row) : Nat × Nat := (r.ordinal,r.source)

/-- Independent comparison of produced routes. The caller supplies no
registry/typed candidate table, compatible models, chosen impl, future
trace, or K2 certificate. RootRole fixes the genuinely unique written
method signature only, not whether its candidates are unique. -/
def SurfaceSolvedRootRoutingGoal584 : Prop :=
  ∃ route : Tape → Option Routing,
    ∀ (f : File) (q : Nat) (c : Call) (t : Tape) (p : TypedPrefix) (r : RecTyping)
        (root : Nat) (name : String),
      SyntaxScope f → CallAt f q c → Emit574.emit f q = some t →
      RootRole f c root name → WrittenPayload f q c t p r →
      ∃ (a : ValueComponent) (s : Scheme) (st : Stage) (g : Graph 4) (out : Routing),
        route t = some out ∧ inferWrittenRecursiveScheme t = some (a,s) ∧
        Lower578.lower t = some st ∧ ExactStage f q c p st ∧
        readWrapper p a s = some g ∧ g receiverNode = .nominal listKey [embed itemNode] ∧
        (¬ ∃ n ∈ successors g receiverNode, FiniteWorklist.Path (successors g) n receiverNode) ∧
        out.rows.map rowAddress = registryAddresses root st ∧
        (∀ x ∈ out.rows, OriginalRow f q c root p st a s x) ∧ OutcomeFits out.outcome out.rows

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
