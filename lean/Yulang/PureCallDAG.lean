import Std

/-!
# Closed calls with structural results (§§3.2, 3.3, 3.5)

Inputs and outputs are flattened products of immutable leaves. Names,
layouts, methods and field offsets have already been resolved. Each
function is closed apart from its argument and calls to earlier functions.
The fragment has no reference operations, casts, effects or recursion.

The expansion interpreter enters the body at each invocation and checks
the frame budget there. The summary table stores only one source per
output leaf and the number of frames needed. It contains no executable
closures. The depth bound is an implementation guard. The theorems do
not assume a particular budget or certify extraction from Rust syntax.
-/
namespace Yulang.PureCallDAG

abbrev Scope := List (Nat × Nat)

/-- Only earlier functions with the requested input and output widths
can be named. Two calls may use the same index. -/
inductive Index : Scope → Nat → Nat → Type where
  | here : Index ((n, m) :: scope) n m
  | prior : Index scope n m → Index (signature :: scope) n m

inductive Body (α : Type) (scope : Scope) (n : Nat) : Nat → Type where
  | input : Body α scope n n
  | closed (values : Vector α m) : Body α scope n m
  | pair (left : Body α scope n i) (right : Body α scope n j) : Body α scope n (i + j)
  | select (slots : Vector (Fin i) m) (source : Body α scope n i) : Body α scope n m
  | call (target : Index scope i m) (arg : Body α scope n i) : Body α scope n m

inductive Program (α : Type) : Scope → Type where
  | empty : Program α []
  | add (earlier : Program α scope) (site : Nat) (body : Body α scope n m) :
      Program α ((n, m) :: scope)

inductive Table (Cell : Nat → Nat → Type) : Scope → Type where
  | empty : Table Cell []
  | push (earlier : Table Cell scope) (value : Cell n m) : Table Cell ((n, m) :: scope)

variable {α : Type} {scope : Scope} {n m i : Nat}

def Table.get {Cell : Nat → Nat → Type} :
    {scope : Scope} → Table Cell scope → Index scope n m → Cell n m
  | _, .push _ value, .here => value
  | _, .push earlier _, .prior target => earlier.get target

abbrev Eval (α : Type) (n m : Nat) := Nat → Vector α n → Except Nat (Vector α m)

/-- Evaluate arguments and all tuple components in source order, even
when the result discards their values. Only entering a body consumes a
frame. The first failure carries that body's site. -/
def Body.expand (env : Table (Eval α) scope) : {m : Nat} → Body α scope n m → Eval α n m
  | _, .input, _, x => .ok x
  | _, .closed v, _, _ => .ok v
  | _, .pair a b, d, x => (a.expand env d x).bind fun l =>
      (b.expand env d x).bind fun r => .ok (l ++ r)
  | _, .select slots a, d, x => (a.expand env d x).bind fun v =>
      .ok (slots.map fun k => v[k.val])
  | _, .call f a, d, x => (a.expand env d x).bind fun v => env.get f d v

def Program.expand : {scope : Scope} → Program α scope → Table (Eval α) scope
  | _, .empty => .empty
  | _, .add earlier site body =>
    let env := earlier.expand
    env.push fun
      | 0, _ => .error site
      | d + 1, x => body.expand env d x

inductive Port (α : Type) (n : Nat) where
  | input (slot : Fin n)
  | closed (value : α)

def Port.read (x : Vector α n) : Port α n → α
  | .input k => x[k.val]
  | .closed v => v

def Port.substitute (actual : Vector (Port α n) i) : Port α i → Port α n
  | .input k => actual[k.val]
  | .closed v => .closed v

structure Summary (α : Type) (n m : Nat) where
  sources : Vector (Port α n) m
  frames : Nat

def Summary.read (s : Summary α n m) (x : Vector α n) : Vector α m :=
  s.sources.map (Port.read x)

/-- The callee's frame count already includes its entry. The argument
finishes before entry, so both computations use the same frame budget. -/
def Summary.apply (f : Summary α i m) (a : Summary α n i) : Summary α n m :=
  ⟨f.sources.map (Port.substitute a.sources), max a.frames f.frames⟩

theorem apply_read (f : Summary α i m) (a : Summary α n i) (x : Vector α n) :
    (f.apply a).read x = f.read (a.read x) := by
  apply Vector.ext
  intro j hj
  simp only [Summary.apply, Summary.read, Vector.getElem_map]
  cases f.sources[j] <;> simp [Port.substitute, Port.read]

def Body.summarize (table : Table (Summary α) scope) : {m : Nat} → Body α scope n m → Summary α n m
  | _, .input => ⟨Vector.ofFn Port.input, 0⟩
  | _, .closed v => ⟨v.map Port.closed, 0⟩
  | _, .pair a b =>
    let l := a.summarize table
    let r := b.summarize table
    ⟨l.sources ++ r.sources, max l.frames r.frames⟩
  | _, .select slots a =>
    let v := a.summarize table
    ⟨slots.map (fun k => v.sources[k.val]), v.frames⟩
  | _, .call f a => (table.get f).apply (a.summarize table)

def Program.summarize : {scope : Scope} → Program α scope → Table (Summary α) scope
  | _, .empty => .empty
  | _, .add earlier _ body =>
    let table := earlier.summarize
    let s := body.summarize table
    table.push { s with frames := s.frames + 1 }

def Exact (f : Eval α n m) (s : Summary α n m) : Prop :=
  ∀ d x, (f d x).toOption = if s.frames ≤ d then some (s.read x) else none

private theorem bind {A B : Type} (r : Except Nat A) (k : A → Except Nat B) :
    (r.bind k).toOption = r.toOption.bind (fun v => (k v).toOption) := by
  cases r <;> rfl

theorem body_exact (env : Table (Eval α) scope) (table : Table (Summary α) scope)
    (exact : ∀ {i j} (f : Index scope i j), Exact (env.get f) (table.get f))
    (body : Body α scope n m) : Exact (body.expand env) (body.summarize table) := by
  intro d x
  induction body with
  | input =>
    simp [Body.expand, Body.summarize, Summary.read, Except.toOption]
    apply Vector.ext
    intro j hj
    simp [Port.read]
  | closed v =>
    simp [Body.expand, Body.summarize, Summary.read, Except.toOption]
    apply Vector.ext
    intro j hj
    simp [Port.read]
  | pair a b ha hb =>
    simp only [Body.expand, bind, ha, hb, Body.summarize, Summary.read, Vector.map_append,
      Nat.max_le]
    by_cases left : (a.summarize table).frames ≤ d <;>
      by_cases right : (b.summarize table).frames ≤ d <;>
      simp [left, right, Except.toOption]
  | select slots a ha =>
    simp only [Body.expand, bind, ha, Body.summarize, Summary.read]
    by_cases within : (a.summarize table).frames ≤ d
    · simp [within, Except.toOption]
    · simp [within]
  | call f a ha =>
    simp only [Body.expand, bind, ha, Body.summarize, apply_read]
    unfold Summary.apply
    by_cases within : (a.summarize table).frames ≤ d
    · simp [within, Nat.max_le, exact f d]
    · simp [within, Nat.max_le]

/-- The summary of every function is exact on all inputs and all
budgets, regardless of fan-out or repeated uses of an earlier body. -/
theorem table_exact (p : Program α scope) (target : Index scope n m) :
    Exact (p.expand.get target) (p.summarize.get target) := by
  induction p generalizing n m with
  | empty => cases target
  | add earlier site body ih =>
    cases target with
    | prior f => exact ih f
    | here =>
      intro d x
      cases d with
      | zero => simp [Program.expand, Program.summarize, Table.get, Except.toOption]
      | succ d =>
        simpa only [Program.expand, Program.summarize, Table.get, Nat.succ_le_succ_iff,
          Summary.read] using body_exact earlier.expand earlier.summarize (fun f => ih f) body d x

private theorem entered (p : Program α scope) (target : Index scope n m) :
    0 < (p.summarize.get target).frames := by
  induction p generalizing n m with
  | empty => cases target
  | add earlier site body ih =>
    cases target with
    | prior f => exact ih f
    | here => exact Nat.succ_pos _

/-- The absolute depth guard accepts exactly the successful expansions,
including at the limit and when the caller has no frames left. -/
theorem guard_exact (p : Program α scope) (target : Index scope n m)
    (used limit : Nat) (x : Vector α n) :
    used + (p.summarize.get target).frames ≤ limit ↔
      ∃ v, p.expand.get target (limit - used) x = .ok v := by
  have positive := entered p target
  have h := table_exact p target (limit - used) x
  cases e : p.expand.get target (limit - used) x with
  | ok v =>
    have fits : (p.summarize.get target).frames ≤ limit - used := by
      apply Decidable.byContradiction
      intro nope
      rw [e, ite_eq_right nope] at h
      contradiction
    exact ⟨fun _ => ⟨v, rfl⟩, fun _ => by omega⟩
  | error site =>
    have fails : ¬ (p.summarize.get target).frames ≤ limit - used := by
      intro fits
      rw [e, ite_eq_left fits] at h
      contradiction
    constructor
    · omega
    · rintro ⟨_, h'⟩
      contradiction

/-- Falling back on a miss preserves the original failing site. -/
def dispatch (p : Program α scope) (target : Index scope n m) (d : Nat) (x : Vector α n) :
    Except Nat (Vector α m) :=
  let s := p.summarize.get target
  if s.frames ≤ d then .ok (s.read x) else p.expand.get target d x

theorem dispatch_exact (p : Program α scope) (target : Index scope n m)
    (d : Nat) (x : Vector α n) :
    dispatch p target d x = p.expand.get target d x := by
  unfold dispatch
  dsimp only
  split
  · rename_i within
    have h := table_exact p target d x
    rw [ite_eq_left within] at h
    cases e : p.expand.get target d x <;> simp [e, Except.toOption] at h
    exact congrArg Except.ok h.symm
  · rfl

/-!
Count body entries in a successful expansion. This counts each invocation,
even when the same function occurs twice in one body. The table computes
the count without unrolling the call tree. This is not a machine cost model.
-/
abbrev Counts := Table (fun _ _ => Nat)

def Body.entries (earlier : Counts scope) : {m : Nat} → Body α scope n m → Nat
  | _, .input | _, .closed _ => 0
  | _, .pair a b => a.entries earlier + b.entries earlier
  | _, .select _ a => a.entries earlier
  | _, .call f a => a.entries earlier + earlier.get f

def Program.entries : {scope : Scope} → Program α scope → Counts scope
  | _, .empty => .empty
  | _, .add earlier _ body =>
    let counts := earlier.entries
    counts.push (body.entries counts + 1)

namespace Forwarding

def previous : Nat → Scope
  | 0 => []
  | k + 1 => (1, 1) :: previous k

/-- One identity, then one declaration per level applying the previous
function twice to the same flow of values. -/
def twice (α : Type) : (k : Nat) → Program α ((1, 1) :: previous k)
  | 0 => .add .empty 0 .input
  | k + 1 => .add (twice α k) (k + 1) (.call .here (.call .here .input))

/-- The number of body entries grows exponentially, the required stack
depth grows by one per declaration and the output still has one source. -/
theorem twice_exact (α : Type) (k : Nat) :
    (twice α k).summarize.get .here = ⟨#v[.input 0], k + 1⟩ ∧
    (twice α k).entries.get .here + 1 = 2 ^ (k + 1) := by
  induction k with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    constructor
    · simp only [twice, previous, Program.summarize, Body.summarize, Table.get,
        Summary.apply, Nat.zero_max, Nat.max_self]
      rw [ih.1]
      congr 1
      apply Vector.ext
      intro j hj
      have : j = 0 := by omega
      subst j
      simp [Port.substitute]
    · simp only [twice, previous, Program.entries, Body.entries, Table.get, Nat.zero_add]
      rw [Nat.pow_succ, ← ih.2]
      omega

end Forwarding

namespace Examples

-- The projection swaps the input leaves and includes a constant. It
-- discards the first component, which still needs a frame at site 4.
def dropped : Program Nat [(2, 3), (2, 1)] :=
  .add (.add .empty 4 (.select #v[0] .input)) 12
    (.select #v[3, 2, 1] (.pair (.call .here .input) (.pair .input (.closed #v[7]))))

theorem strict_projection :
    dispatch dropped .here 1 #v[10, 20] = .error 4 ∧
    dispatch dropped .here 2 #v[10, 20] = .ok #v[7, 20, 10] := by
  constructor
  · rfl
  · rw [dispatch_exact]
    simp only [dropped, Program.expand, Table.get, Body.expand, Except.bind, Except.ok.injEq]
    apply Vector.ext
    intro j hj
    have : j = 0 ∨ j = 1 ∨ j = 2 := by omega
    rw [Vector.getElem_map]
    rw [Vector.getElem_append_right _ (by rcases this with rfl | rfl | rfl <;> decide +revert)]
    rcases this with rfl | rfl | rfl <;> simp
    rfl

end Examples

end Yulang.PureCallDAG
