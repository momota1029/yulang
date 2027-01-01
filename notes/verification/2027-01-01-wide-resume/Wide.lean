import Std

/-! Unobserved strict routes on exact integers. The graph has already
    established each tail transfer, its target slot and the independence
    of arithmetic from the distinguished argument. No intermediate hop
    invokes the continuation. The suffix can inspect the entire state. -/
namespace WideRoute

variable {K : Type}
abbrev Args (K : Type) := List (Int ⊕ K)

def compact (xs : Args K) := xs.filterMap Sum.getLeft?
def tokens (xs : Args K) := xs.filterMap Sum.getRight?

def pack (slot : Nat) (x : List Int) (ks : List K) : Args K :=
  (x.take slot).map Sum.inl ++ ks.map Sum.inr ++ (x.drop slot).map Sum.inl

private theorem discard {A B : Type} (xs : List A) :
    xs.filterMap (fun _ => (none : Option B)) = [] := by
  induction xs <;> simp_all

@[simp] theorem unpack (slot : Nat) (x : List Int) (ks : List K) :
    compact (pack slot x ks) = x := by
  simp only [compact, pack, List.filterMap_append, List.filterMap_map, Function.comp_def]
  simp [Sum.getLeft?, discard]

@[simp] theorem transport (slot : Nat) (x : List Int) (ks : List K) :
    tokens (pack slot x ks) = ks := by
  simp only [tokens, pack, List.filterMap_append, List.filterMap_map, Function.comp_def]
  simp [Sum.getRight?, discard]

theorem lookup (slot : Nat) (x : List Int) (k : K) (ok : slot ≤ x.length) (i : Nat) :
    (pack slot x [k])[i]? =
      if i = slot then some (.inr k)
      else (x[if i < slot then i else i - 1]?).map Sum.inl := by
  induction slot generalizing x i with
  | zero => cases i <;> simp [pack]
  | succ s ih =>
    cases x with
    | nil => simp at ok
    | cons a x =>
      cases i with
      | zero => simp [pack]
      | succ i =>
        change (pack s x [k])[i]? = _
        rw [ih _ (by simpa using ok)]
        by_cases e : i = s
        · simp [e]
        by_cases h : i < s <;> simp [e, h]
        cases i with
        | zero => omega
        | succ i => simp

structure Path where
  root : Nat
  used : Nat
  calls : Nat
  grants : List Nat

/-- Each protected crossing contributes its grant in order. Activation
    numbers are consecutive and determined by the initial count. -/
structure Edge where
  counter : Nat
  slot : Nat
  update : List Int → List Int
  enter : Nat → Nat × Nat
  guard : Option Nat

def extend (p q : Path) : Path :=
  ⟨q.root, p.used + q.used, p.calls + q.calls, p.grants ++ q.grants⟩

private theorem assoc (p q r : Path) : extend (extend p q) r = extend p (extend q r) := by
  simp [extend, Nat.add_assoc]

def charge (p : Path) (e : Edge) : Path :=
  extend p ⟨(e.enter p.root).1, (e.enter p.root).2, 1, e.guard.toList⟩

structure State (K : Type) where
  regs : Args K
  path : Path

def hop (s : State K) (e : Edge) : State K :=
  ⟨pack e.slot (e.update (compact s.regs)) (tokens s.regs), charge s.path e⟩

def walk (es : List Edge) (s : State K) := es.foldl hop s
def act (es : List Edge) (x : List Int) := es.foldl (fun v e => e.update v) x
def count (es : List Edge) (p : Path) := es.foldl charge p
def plan (es : List Edge) (root : Nat) := count es ⟨root, 0, 0, []⟩

private theorem eraseWalk (es : List Edge) (s : State K) :
    compact (walk es s).regs = act es (compact s.regs) ∧
    tokens (walk es s).regs = tokens s.regs ∧ (walk es s).path = count es s.path := by
  induction es generalizing s with
  | nil => exact ⟨rfl, rfl, rfl⟩
  | cons e es ih =>
    obtain ⟨a, b, c⟩ := ih (hop s e)
    simp only [walk, act, count, List.foldl_cons, hop, unpack, transport] at *
    exact ⟨a, b, c⟩

private theorem countExtend (es : List Edge) (p q : Path) :
    count es (extend p q) = extend p (count es q) := by
  induction es generalizing q with
  | nil => rfl
  | cons e es ih =>
    change count es (charge (extend p q) e) = extend p (count es (charge q e))
    rw [← ih]
    unfold charge
    rw [assoc]
    rfl

private theorem summarize (es : List Edge) (p : Path) :
    count es p = extend p (plan es p.root) := by
  unfold plan
  rw [← countExtend]
  simp [extend]

structure Cycle where
  body : List Edge
  last : Edge

def Cycle.edges (c : Cycle) := c.body ++ [c.last]

/-- One traversal ends at its distinguished slot, even when the slot
    changed several times on the way. -/
theorem one (c : Cycle) (s : State K) :
    walk c.edges s =
      ⟨pack c.last.slot (act c.edges (compact s.regs)) (tokens s.regs),
       extend s.path (plan c.edges s.path.root)⟩ := by
  rw [← summarize]
  obtain ⟨a, b, d⟩ := eraseWalk c.body s
  simp only [Cycle.edges, walk, act, count, List.foldl_append, List.foldl_cons,
    List.foldl_nil, hop] at *
  rw [a, b, d]

def copies {A : Type} (xs : List A) : Nat → List A
  | 0 => []
  | n+1 => copies xs n ++ xs

theorem total {A : Type} (xs : List A) (n : Nat) : (copies xs n).length = n * xs.length := by
  induction n with
  | zero => simp [copies]
  | succ n ih => simp [copies, ih, Nat.succ_mul]

def advance (c : Cycle) (x : List Int) : Nat → List Int
  | 0 => x
  | n+1 => act c.edges (advance c x n)

/-- The root on the initial entry may differ from the root on the
    repeated edge. Charge the first traversal independently. -/
def initial (c : Cycle) (p : Path) := extend p (plan c.edges p.root)
def regular (c : Cycle) (p : Path) := plan c.edges (initial c p).root

def budget (c : Cycle) (p : Path) (n : Nat) : Path :=
  let a := initial c p
  let b := regular c p
  ⟨a.root, a.used + n * b.used, a.calls + n * b.calls, a.grants ++ copies b.grants n⟩

private theorem addRound (c : Cycle) (p : Path) (n : Nat)
    (stable : (regular c p).root = (initial c p).root) :
    extend (budget c p n) (regular c p) = budget c p (n+1) := by
  simp [extend, budget, Nat.succ_mul, stable, Nat.add_assoc, copies]

/-- n counts the repetitions after one complete traversal. -/
theorem rounds (c : Cycle) (s : State K) (n : Nat)
    (stable : (regular c s.path).root = (initial c s.path).root) :
    walk (copies c.edges (n+1)) s =
      ⟨pack c.last.slot (advance c (compact s.regs) (n+1)) (tokens s.regs),
       budget c s.path n⟩ := by
  induction n with
  | zero =>
    simp only [copies, List.nil_append, one, advance]
    simp [budget, initial, copies]
  | succ n ih =>
    rw [copies, show ∀ a b, walk (a ++ b) s = walk b (walk a s) from
      fun a b => List.foldl_append, ih, one]
    simp only [unpack, transport, advance]
    rw [← addRound c s.path n stable]
    rfl

/-- All accepted branch shapes have the same continuation test for
    nonnegative integer counters. The local index may change at each hop. -/
def entry : List Edge → Nat → Nat
  | [], j => j
  | e :: _, _ => e.counter

def linked : List Edge → Nat → Prop
  | [], _ => True
  | e :: es, j =>
    (∀ x (m : Nat), x[e.counter]? = some (↑m + 1 : Int) →
       (e.update x)[entry es j]? = some (↑m : Int)) ∧ linked es j

private theorem entryAppend (a b : List Edge) (j : Nat) :
    entry (a ++ b) j = entry a (entry b j) := by
  cases a <;> rfl

private theorem linkAppend (a b : List Edge) (j : Nat)
    (ha : linked a (entry b j)) (hb : linked b j) : linked (a ++ b) j := by
  induction a with
  | nil => exact hb
  | cons e es ih =>
    simp only [List.cons_append, linked, entryAppend] at *
    exact ⟨ha.1, ih ha.2⟩

private theorem linkCopies (es : List Edge) (n j : Nat)
    (back : entry es j = j) (steps : linked es j) :
    entry (copies es n) j = j ∧ linked (copies es n) j := by
  induction n with
  | zero => exact ⟨rfl, trivial⟩
  | succ n ih =>
    rw [copies, entryAppend, back]
    exact ⟨ih.1, linkAppend _ _ _ (by rw [back]; exact ih.2) steps⟩

def checked (limit : Nat) : List Edge → State K → Option (State K)
  | [], s => if s.path.used ≤ limit then some s else none
  | e :: es, s =>
    if s.path.used ≤ limit ∧ 0 < ((compact s.regs)[e.counter]?).getD 0 then
      checked limit es (hop s e)
    else none

private theorem monotone (es : List Edge) (s : State K) :
    s.path.used ≤ (walk es s).path.used := by
  induction es generalizing s with
  | nil => exact Nat.le_refl _
  | cons e es ih => exact Nat.le_trans (Nat.le_add_right _ _) (ih (hop s e))

/-- A single final budget check suffices for a linked countdown. -/
theorem countdown (es : List Edge) (s : State K) (limit j left : Nat)
    (links : linked es j)
    (start : (compact s.regs)[entry es j]? = some (↑(es.length + left) : Int)) :
    (compact (walk es s).regs)[j]? = some (↑left : Int) ∧
    checked limit es s =
      if (walk es s).path.used ≤ limit then some (walk es s) else none := by
  induction es generalizing s with
  | nil => exact ⟨by simpa [walk, entry] using start, rfl⟩
  | cons e es ih =>
    have pos : (compact s.regs)[e.counter]? = some (↑(es.length + left) + 1 : Int) := by
      simp only [entry, List.length_cons, Nat.succ_add, Int.natCast_succ] at start
      exact start
    obtain ⟨step, rest⟩ := links
    obtain ⟨counter, run⟩ := ih (hop s e) rest
      (by simpa only [hop, unpack] using step _ _ pos)
    refine ⟨counter, ?_⟩
    rw [checked, run]
    have bound := monotone (e :: es) s
    change s.path.used ≤ (walk es (hop s e)).path.used at bound
    change _ = if (walk es (hop s e)).path.used ≤ limit then
      some (walk es (hop s e)) else none
    rw [pos]
    simp only [Option.getD_some]
    split
    · rfl
    · split <;> first | rfl | omega

private theorem checkedAppend (a b : List Edge) (s : State K) (limit : Nat) :
    checked limit (a ++ b) s = (checked limit a s).bind (checked limit b) := by
  induction a generalizing s with
  | nil =>
    rw [List.nil_append, checked]
    split
    · rfl
    · rename_i full
      cases b <;> simp [checked, full]
  | cons e es ih =>
    rw [List.cons_append, checked, checked]
    split
    · exact ih (hop s e)
    · rfl

/-- A successful exact evaluation of the compact recurrence can replace
    whole traversals. Even the partially executed next traversal and a
    suffix observing all arguments and guard identities see the same state.
    A depth rejection here is local to the speculative route. -/
theorem handoff {R : Type} (c : Cycle) (s : State K) (k : K) (j n left limit : Nat)
    (values : List Int) (residual : List Edge) (suffix : State K → Option R)
    (unique : tokens s.regs = [k])
    (back : entry c.edges j = j) (steps : linked c.edges j)
    (start : (compact s.regs)[j]? = some (↑((n+1) * c.edges.length + left) : Int))
    (stable : (regular c s.path).root = (initial c s.path).root)
    (exactValues : values = advance c (compact s.regs) (n+1)) :
    values[j]? = some (↑left : Int) ∧
    (checked limit (copies c.edges (n+1) ++ residual) s).bind suffix =
      if (budget c s.path n).used ≤ limit then
        (checked limit residual ⟨pack c.last.slot values [k], budget c s.path n⟩).bind suffix
      else none := by
  obtain ⟨eq, links⟩ := linkCopies c.edges (n+1) j back steps
  obtain ⟨last, ok⟩ := countdown (copies c.edges (n+1)) s limit j left links
    (by rw [eq, total]; exact start)
  rw [rounds c s n stable, ← exactValues, unique] at last ok
  rw [unpack] at last
  refine ⟨last, ?_⟩
  rw [checkedAppend, ok]
  split <;> rfl

/-- A scalar exit that cannot see guard identities may take this smaller
    state. Its type still exposes the number of allocated identifiers. -/
structure Totals (K : Type) where
  regs : Args K
  root : Nat
  used : Nat
  calls : Nat
  guards : Nat

def forget (s : State K) : Totals K :=
  ⟨s.regs, s.path.root, s.path.used, s.path.calls, s.path.grants.length⟩

/-- No list of repeated grants is needed for this observation. -/
theorem countOnly (c : Cycle) (p : Path) (n : Nat) (xs : Args K) :
    forget ⟨xs, budget c p n⟩ =
      let a := initial c p
      let b := regular c p
      ⟨xs, a.root, a.used + n * b.used, a.calls + n * b.calls,
        a.grants.length + n * b.grants.length⟩ := by
  simp [forget, budget, total]

def countHop (s : Totals K) (e : Edge) : Totals K :=
  ⟨pack e.slot (e.update (compact s.regs)) (tokens s.regs),
    (e.enter s.root).1, s.used + (e.enter s.root).2, s.calls + 1,
    s.guards + e.guard.toList.length⟩

def checkedCount (limit : Nat) : List Edge → Totals K → Option (Totals K)
  | [], s => if s.used ≤ limit then some s else none
  | e :: es, s =>
    if s.used ≤ limit ∧ 0 < ((compact s.regs)[e.counter]?).getD 0 then
      checkedCount limit es (countHop s e)
    else none

/-- Projecting the ledger before the leftover hops is valid if the
    suffix itself factors through the projection. -/
theorem scalarSuffix {R : Type} (s : State K) (limit : Nat) (es : List Edge)
    (suffix : Totals K → Option R) :
    (checked limit es s).bind (fun u => suffix (forget u)) =
    (checkedCount limit es (forget s)).bind suffix := by
  induction es generalizing s with
  | nil =>
    by_cases h : s.path.used ≤ limit <;> simp [checked, checkedCount, forget, h]
  | cons e es ih =>
    have agree : countHop (forget s) e = forget (hop s e) := by
      simp [countHop, forget, hop, charge, extend]
    rw [checked, checkedCount, agree]
    by_cases h : s.path.used ≤ limit ∧ 0 < ((compact s.regs)[e.counter]?).getD 0
    · simpa [forget, h] using ih (hop s e)
    · simp [forget, h]

#print axioms unpack
#print axioms transport
#print axioms lookup
#print axioms one
#print axioms total
#print axioms rounds
#print axioms countdown
#print axioms handoff
#print axioms countOnly
#print axioms scalarSuffix

end WideRoute
