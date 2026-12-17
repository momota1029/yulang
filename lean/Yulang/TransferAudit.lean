import Yulang.TransferBudget
import Yulang.DispatchKernel

/-! Compare the compact table *before execution* with the actual selects
observed by the VM. A complete table check covers even unused alternatives.
Sample checks additionally compare the tag, allocation, previous pointer,
grant and activation stamp of individual moves. The samples do not establish
that every move has been reported. -/
namespace Yulang.TransferAudit

open Fresh.Effect Fresh.Effect.ScriptRows.CallbackState.Routing
open CallbackDenial CallbackTransferHistory

structure Sample where
  index : Nat
  before : Nat
  after : Nat
  src : Nat
  dst : Nat
  window : Option Nat
  link : Option Link

def check (t : Table) (order : List Nat) (ss : List Sample) : Bool :=
  TransferBudget.verify t order && ss.all fun s =>
    checkStep t s.index s.before s.after s.src s.dst s.window s.link

variable {t : Table} {order : List Nat} {ss : List Sample}

theorem link_exact (ok : check t order ss = true) {s : Sample} (used : s ∈ ss) :
    ∃ e a b, t.edges[s.index]? = some e ∧ s.before ∈ t.tags e.src ∧
      t.entry s.before = some a ∧ e.choices.lookup s.before = some s.after ∧
      s.after ∈ t.tags e.dst ∧ t.entry s.after = some b ∧
      b.origin = a.origin ∧ b.mask = Fresh.ScriptPermission.meet a.mask e.grant ∧
      Linked e s.before s.after s.src s.dst s.window s.link := by
  exact checkStep_exact (List.all_eq_true.mp (((Bool.and_eq_true ..).mp ok).2) s used)

/-- No membership in the sample list is needed. Every legal path,
    independently of its length, gives the dispatch kernel the same
    token as a full uncompacted search. -/
theorem all_paths (ok : check t order ss = true)
    {i j tag : Nat} {es : List Edge} {a : Entry}
    (path : t.Path i es j) (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) (root : Nat) :
    let links := history vs tag es
    HandlerLookup.installation k.parent root links = expected vs root tag es k ∧
      links.length ≤ order.length := by
  have both := TransferBudget.exact_and_bounded
    (((Bool.and_eq_true ..).mp ok).1) path member old k live vs root
  simpa only [TransferBudget.search_exact, HandlerLookup.earliest] using both

end Yulang.TransferAudit
