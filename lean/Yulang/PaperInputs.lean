import Std

/-! A bounded paper fragment as a tree of resolved input reads. A continuation
    can ask different questions for different answers. This model starts at
    the read tree, after evaluation of the input-independent program. -/
namespace Yulang.ScreenPublication.Paper.Bounded

variable {K : Type}

/-- Only these inequalities constrain a read. The caller supplies the
    transitive ancestor and descendant lists of each bounded input. -/
structure Domain (K : Type) where
  low : K → Int
  high : K → Int
  below : K → List K
  above : K → List K

def Legal (d : Domain K) (x : K → Int) :=
  ∀ k, (d.low k ≤ x k ∧ x k ≤ d.high k) ∧
    (∀ a ∈ d.below k, x a ≤ x k) ∧ (∀ a ∈ d.above k, x k ≤ x a)

def Agrees (known : K → Option Int) (x : K → Int) :=
  ∀ k n, known k = some n → n = x k

def lower (known : K → Option Int) (lo : Int) : List K → Int
  | [] => lo
  | a :: rest => max ((known a).getD lo) (lower known lo rest)

def upper (known : K → Option Int) (hi : Int) : List K → Int
  | [] => hi
  | a :: rest => min ((known a).getD hi) (upper known hi rest)

/-- Whichever endpoint of a dependency is read first, the remaining
    legal assignment stays inside the interval offered at this read. -/
theorem interval (d : Domain K) (x : K → Int) (ok : Legal d x)
    (known : K → Option Int) (consistent : Agrees known x) (k : K) :
    lower known (d.low k) (d.below k) ≤ x k ∧
    x k ≤ upper known (d.high k) (d.above k) := by
  obtain ⟨⟨lo, hi⟩, below, above⟩ := ok k
  constructor
  · generalize d.below k = ks at below ⊢
    induction ks with
    | nil => exact lo
    | cons a ks ih =>
      have rest := ih (fun b h => below b (List.mem_cons_of_mem _ h))
      have head := below a (by simp)
      simp only [lower]
      cases h : known a with
      | none => simpa using (show max (d.low k) (lower known (d.low k) ks) ≤ x k by omega)
      | some n => simp only [Option.getD_some, consistent a n h]; omega
  · generalize d.above k = ks at above ⊢
    induction ks with
    | nil => exact hi
    | cons a ks ih =>
      have rest := ih (fun b h => above b (List.mem_cons_of_mem _ h))
      have head := above a (by simp)
      simp only [upper]
      cases h : known a with
      | none => simpa using (show x k ≤ min (d.high k) (upper known (d.high k) ks) by omega)
      | some n => simp only [Option.getD_some, consistent a n h]; omega

inductive Query (K : Type)
  | emit (s : String)
  | ask (key : K) (resume : Int → Query K)

def Query.run (x : K → Int) : Query K → String
  | .emit s => s
  | .ask k next => (next (x k)).run x

inductive Table (K : Type)
  | leaf (s : String)
  | read (key : K) (lo : Int) (n : Nat) (rows : Fin n → Table K)

def Table.select (x : K → Int) : Table K → Option String
  | .leaf s => some s
  | .read k lo n rows =>
    if h : lo ≤ x k ∧ (x k - lo).toNat < n then
      (rows ⟨_, h.2⟩).select x
    else none

/-- Only the reads encountered en route to the current leaf matter.
    A different branch can read different inputs. -/
def Table.reads (x : K → Int) : Table K → List K
  | .leaf _ => []
  | .read k lo n rows =>
    k :: if h : lo ≤ x k ∧ (x k - lo).toNat < n then
      (rows ⟨_, h.2⟩).reads x
    else []

theorem Table.select_agrees (x y : K → Int) (t : Table K)
    (same : ∀ k ∈ t.reads x, x k = y k) :
    t.select x = t.select y ∧ t.reads x = t.reads y := by
  induction t with
  | leaf => exact ⟨rfl, rfl⟩
  | read k lo n rows ih =>
    simp only [Table.reads, List.forall_mem_cons] at same
    simp only [Table.select, Table.reads, ← same.1]
    split
    · rename_i h
      obtain ⟨value, path⟩ := ih ⟨_, h.2⟩ (by simpa only [dite_eq_left h] using same.2)
      exact ⟨value, congrArg (List.cons k) path⟩
    · exact ⟨rfl, rfl⟩

/-- The browser keeps the result and the reads of the last selected path.
    A new lookup replaces both, even if the rendered strings agree. -/
def Table.replay (t : Table K) (x : K → Int) (saved : Option String × List K) :
    List (K → Int) → List (Option String)
  | [] => []
  | y :: rest =>
    let next := if ∀ k ∈ saved.2, x k = y k then saved else (t.select y, t.reads y)
    next.1 :: t.replay y next rest

variable [DecidableEq K]

/-- A repeated read supplies the previous answer. At a fresh read fork
    only its continuation, once per in-range integer. -/
def Query.compile (d : Domain K) (known : K → Option Int) : Query K → Table K
  | .emit s => .leaf s
  | .ask k next =>
    match known k with
    | some n => (next n).compile d known
    | none =>
      let lo := lower known (d.low k) (d.below k)
      let hi := upper known (d.high k) (d.above k)
      .read k lo (hi - lo + 1).toNat fun j =>
        let n := lo + j.val
        (next n).compile d (fun a => if a = k then some n else known a)

theorem compile_exact (d : Domain K) (x : K → Int) (ok : Legal d x)
    (q : Query K) (known : K → Option Int) (consistent : Agrees known x) :
    (q.compile d known).select x = some (q.run x) := by
  induction q generalizing known with
  | emit => rfl
  | ask k next ih =>
    simp only [Query.compile, Query.run]
    cases h : known k with
    | some n =>
      rw [consistent k n h]
      exact ih _ _ consistent
    | none =>
      obtain ⟨lo, hi⟩ := interval d x ok known consistent k
      simp only [Table.select]
      rw [dite_eq_left (by constructor <;> omega)]
      have answer : lower known (d.low k) (d.below k) +
          ((x k - lower known (d.low k) (d.below k)).toNat : Int) = x k := by omega
      simp only [answer]
      apply ih
      intro a n
      by_cases eq : a = k
      · simp [eq, eq_comm]
      · simpa [eq] using consistent a n

/-- Reusing the old selection gives the same result as running the
    fragment afresh at the new legal setting. The caller only needs
    agreement on the reads of the old branch, not the whole paper. -/
theorem reuse_exact (d : Domain K) (x y : K → Int) (ok : Legal d y) (q : Query K)
    (same : ∀ k ∈ (q.compile d (fun _ => none)).reads x, x k = y k) :
    (q.compile d (fun _ => none)).select x = some (q.run y) := by
  rw [(Table.select_agrees x y _ same).1, compile_exact d y ok _ _ (by simp [Agrees])]

/-- Every visible result along any finite sequence of legal changes agrees
    with running the fragment from scratch at that step. -/
theorem replay_exact (d : Domain K) (q : Query K) (x : K → Int) (changes : List (K → Int))
    (ok : ∀ y ∈ changes, Legal d y) :
    let t := q.compile d (fun _ => none)
    t.replay x (t.select x, t.reads x) changes = changes.map (fun y => some (q.run y)) := by
  let t := q.compile d (fun _ => none)
  change t.replay x (t.select x, t.reads x) changes = _
  induction changes generalizing x with
  | nil => rfl
  | cons y ys ih =>
    have step : (if ∀ k ∈ t.reads x, x k = y k then (t.select x, t.reads x)
        else (t.select y, t.reads y)) = (t.select y, t.reads y) := by
      split
      · rename_i same
        exact Prod.ext (t.select_agrees x y same).1 (t.select_agrees x y same).2
      · rfl
    simp only [List.forall_mem_cons] at ok
    simp only [Table.replay, List.map_cons, step]
    rw [ih y ok.2]
    exact congrArg (fun head => head :: _) (compile_exact d y ok.1 q _ (by simp [Agrees]))

/-- Substitutions inside one formula are combined before typesetting. -/
def Query.append : Query K → Query K → Query K
  | .emit a, b => prepend a b
  | .ask k next, b => .ask k fun n => (next n).append b
where
  prepend (a : String) : Query K → Query K
    | .emit b => .emit (a ++ b)
    | .ask k next => .ask k fun n => prepend a (next n)

theorem joined_exact (d : Domain K) (x : K → Int) (ok : Legal d x) (a b : Query K) :
    ((a.append b).compile d (fun _ => none)).select x = some (a.run x ++ b.run x) := by
  rw [compile_exact d x ok _ _ (by simp [Agrees])]
  induction a with
  | emit a =>
    simp only [Query.append, Query.run]
    induction b with
    | emit => rfl
    | ask k next ih => exact ih (x k)
  | ask k next ih => exact ih (x k)

end Yulang.ScreenPublication.Paper.Bounded
