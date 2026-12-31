import Std

/-!
The short conditional block selects one checked edge. Its parameters are
copied in order, then the back edge reads one or two words from a single
snapshot. A final destination may overwrite its own source.

The premises are the absence of clobbers of later sources and agreement
of a successful edge with one ordinary call. The ordinary call can fail or
have effects. This model leaves recognition of the block, arithmetic checks
and the correspondence with the Rust register file to the implementation.
-/
namespace Yulang.ShortEdges

abbrev Bank := UInt8 → Int64
abbrev Row := Int64 × Int64

structure Param where
  dst : UInt8
  yes : UInt8
  no : UInt8

def Param.src (p : Param) (test : Bool) := if test then p.yes else p.no

def write (bank : Bank) (dst : UInt8) (value : Int64) : Bank :=
  fun i => if i = dst then value else bank i

def safe (test : Bool) : List Param → Prop
  | [] => True
  | p :: ps => (∀ q ∈ ps, q.src test ≠ p.dst) ∧ safe test ps

def move (test : Bool) (ps : List Param) (bank : Bank) :=
  ps.foldl (fun live p => write live p.dst (live (p.src test))) bank

def parallel (test : Bool) (ps : List Param) (bank : Bank) :=
  ps.foldl (fun live p => write live p.dst (bank (p.src test))) bank

theorem snapshot (test : Bool) (ps : List Param) (bank : Bank) (ok : safe test ps) :
    move test ps bank = parallel test ps bank := by
  unfold move parallel
  suffices ∀ live : Bank, (∀ q ∈ ps, live (q.src test) = bank (q.src test)) →
      ps.foldl (fun b p => write b p.dst (b (p.src test))) live =
      ps.foldl (fun b p => write b p.dst (bank (p.src test))) live from
    this bank (fun _ _ => rfl)
  induction ps with
  | nil => exact fun _ _ => rfl
  | cons p ps ih =>
    intro live ready
    obtain ⟨fresh, rest⟩ := ok
    rw [List.foldl_cons, List.foldl_cons, ready p List.mem_cons_self]
    apply ih rest
    intro q hq
    rw [write, ite_eq_right (fresh q hq)]
    exact ready q (List.mem_cons_of_mem p hq)

inductive Window (α : Type) where
  | one (x : α)
  | two (x y : α)

abbrev State := Window Int64

def read (sink : Window UInt8) (bank : Bank) : State :=
  match sink with
  | .one x => .one (bank x)
  | .two x y => .two (bank x) (bank y)

structure Choice where
  test : State → Row → Bool
  edge : Bool → State → Row → Option Bank
  params : List Param
  sink : Window UInt8

def step (c : Choice) (s : State) (r : Row) : Option State := do
  let t := c.test s r
  let bank ← c.edge t s r
  return read c.sink (move t c.params bank)

variable {M : Type → Type} [Monad M] (c : Choice) (call : State → Row → M State)

/-- The other edge is unconstrained, even if it would reject this row. -/
def Agrees : Prop :=
  ∀ s r bank, c.edge (c.test s r) s r = some bank →
    call s r = pure (read c.sink (parallel (c.test s r) c.params bank))

theorem selected (ok : ∀ t, safe t c.params) (agree : Agrees c call)
    (s : State) (r : Row) (out : State) (hit : step c s r = some out) :
    call s r = pure out := by
  unfold step at hit
  dsimp only at hit
  cases edge : c.edge (c.test s r) s r with
  | none =>
    rw [edge] at hit
    contradiction
  | some bank =>
    rw [edge] at hit
    change some (read c.sink (move (c.test s r) c.params bank)) = some out at hit
    rw [← Option.some.inj hit, snapshot _ _ _ (ok _)]
    exact agree _ _ _ edge

/-- Publication happens only at the end. Any miss, including one after
a successful prefix, restarts the ordinary traversal at its original seed. -/
theorem publish [LawfulMonad M] (ok : ∀ t, safe t c.params) (agree : Agrees c call)
    (seed : State) (rows : List Row) :
    (match rows.foldlM (step c) seed with
    | some out => pure out
    | none => rows.foldlM call seed) = rows.foldlM call seed := by
  cases done : rows.foldlM (step c) seed with
  | none => rfl
  | some out =>
    change pure out = _
    induction rows generalizing seed with
    | nil =>
      change some seed = some out at done
      cases done
      rfl
    | cons r rows ih =>
      change (step c seed r >>= rows.foldlM (step c)) = some out at done
      cases hit : step c seed r with
      | none =>
        rw [hit] at done
        contradiction
      | some next =>
        rw [hit] at done
        change pure out = (call seed r >>= rows.foldlM call)
        rw [selected c call ok agree _ _ _ hit, pure_bind]
        exact ih next done

#print axioms snapshot
#print axioms selected
#print axioms publish

end Yulang.ShortEdges
