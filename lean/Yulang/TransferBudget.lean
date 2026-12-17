import Yulang.CallbackTransferHistory

/-!
A checked routing table bounds the length of every live transfer chain.
A permission meet can lose a key, or an additional cast can introduce a
fresh tag. The compiler supplies *one* order of tags for the whole table.
Every allocated link strictly decreases the rank in this order. Reuse
needs no decrease. No bound on recursion, call order, or shots enters
the argument.

At dispatch the VM retains a pointer to the current candidate and walks
to older links. Each visit tests a grant once. The cost below counts
grant tests, not membership probes inside an Only list.
-/
namespace Yulang.TransferBudget

open Fresh.Effect Fresh.Effect.ScriptRows.CallbackState.Routing
open CallbackDenial CallbackTransferHistory

def decreases (order : List Nat) (e : Edge) (tag : Nat) : Bool :=
  let next := (e.choices.lookup tag).getD 0
  tag == next || decide (order.idxOf next < order.idxOf tag)

def verify (t : Table) (order : List Nat) : Bool :=
  t.check && t.edges.all fun e => (t.tags e.src).all (decreases order e)

variable {t : Table} {order : List Nat} {i j : Nat} {es : List Edge}
  {tag : Nat} {a : Entry}

theorem bound (ok : verify t order = true) (path : t.Path i es j)
    (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (vs : Observations) (n : Nat) :
    (compressed vs n tag es).length ≤ order.idxOf tag := by
  obtain ⟨valid, ranks⟩ := (Bool.and_eq_true ..).mp ok
  induction path generalizing tag a n with
  | nil => simp [compressed]
  | @cons e rest dest used _ ih =>
    obtain ⟨u, b, pick, mem, next, _, _⟩ := t.step valid e used tag a member old
    have change := List.all_eq_true.mp (List.all_eq_true.mp ranks e used) tag member
    have tail := ih mem next (n + 1)
    simp only [decreases, pick, Option.getD_some, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at change
    simp only [compressed, pick, Option.getD_some]
    split
    · subst u; exact tail
    · simp only [List.length_cons]
      omega

/-- The actual traversal, newest first. It never materializes a reverse
    or a projected list of denied keys. -/
def walk (parent : Nat) : List GrantStep → Token → Nat → Token × Nat
  | [], token, count => (token, count)
  | step :: rest, token, count =>
    walk parent rest (if allows parent step.2.1 then token else grantToken step) (count + 1)

theorem walk_exact (parent : Nat) (links : List GrantStep) (initial : Token) (count : Nat) :
    walk parent links initial count =
      (((firstGrantDenial parent links).map grantToken).getD initial, count + links.length) := by
  induction links generalizing initial count with
  | nil => rfl
  | cons s rest ih =>
    rw [walk, ih]
    simp only [firstGrantDenial, List.reverse_cons, List.find?_append, List.length_cons]
    cases r : rest.reverse.find? (fun s => !allows parent s.2.1) <;>
      cases g : allows parent s.2.1 <;> simp [List.find?, g, Nat.add_right_comm, ← Nat.add_assoc]

def search (parent root : Nat) (links : List GrantStep) :=
  walk parent links ((links.head?.map grantToken).getD (root, none)) 0

theorem search_exact (parent root : Nat) (links : List GrantStep) :
    search parent root links = (grantSelection parent root links, links.length) := by
  simp [search, walk_exact, grantSelection]

/-- One check of the table covers every activation, including arbitrarily
    many trips through cycles of identical tags. -/
theorem exact_and_bounded (ok : verify t order = true) (p : t.Path i es j)
    (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) (root : Nat) :
    let result := search k.parent root (history vs tag es)
    result.1 = expected vs root tag es k ∧ result.2 ≤ order.length := by
  simp only [search_exact]
  exact ⟨selection_exact ((Bool.and_eq_true ..).mp ok).1 p member old k live vs root,
    by simpa only [history, List.length_reverse] using
      Nat.le_trans (bound ok p member old vs 0) List.idxOf_le_length⟩

end Yulang.TransferBudget
