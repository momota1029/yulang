import Yulang.ReturnedArguments

/-!
# Strict calls that yield another closure (§3.4, §4.7)

Each stage can have its own common strict prefix. On completing that
prefix the producer must run, even if the returned closure will take
more arguments. Calls within a prefix may be grouped. Calls on opposite
sides of a producer cannot be grouped by that rule.

We relate the trace of any finite chain of saturated stages to separate
procedure calls, then check a reusable procedure's register interface.
Environments and the producer bodies are given. In particular we assume
that allocation, capture and compilation implement these bodies, and do
not infer a source-level type or a finite family from the program here.
-/

namespace Yulang.ProducerStages
open Fresh Fresh.Effect Fresh.ScriptHandler ReturnedArguments

variable {n : Nat} {E X Y V : Type}

/-- The new environment includes the result closure and all saved values.
The two groups of arguments can have an arbitrary split point. -/
structure Stage (n : Nat) (E X : Type) where
  widths : List Nat
  saved : E → List X
  left : E → List (Supplier n X)
  right : E → List (Supplier n X)
  body : E → List X → Trace n E
  full : ∀ e, (saved e).length + (left e ++ right e).length = width widths

def single (s : Stage n E X) (e : E) :=
  supply (width s.widths) (s.body e) (s.saved e) (s.left e ++ s.right e)

def produce (s : Stage n E X) (e : E) :=
  ((gather (s.saved e) (s.left e)).bind fun args =>
    gather args (s.right e)).bind (s.body e)

theorem complete (s : Stage n E X) (e : E) :
    single s e = (produce s e).bind (fun v => .ret (.returned v)) := by
  rw [single, saturated _ _ _ _ (s.full e), gather_append]
  rfl

def direct (finish : E → Trace n Y) :
    List (Stage n E X) → E → Trace n (Option Y)
  | [], e => (finish e).bind (fun y => .ret (some y))
  | s :: rest, e => (single s e).bind fun
    | .waiting _ => .ret none
    | .returned v => direct finish rest v

def calls (finish : E → Trace n Y) :
    List (Stage n E X) → E → Trace n Y
  | [], e => finish e
  | s :: rest, e => (produce s e).bind (calls finish rest)

/-- Each continuation starts from the closure actually returned on that
branch. A later application can neither discard nor replay a producer. -/
theorem order (finish : E → Trace n Y) (stages : List (Stage n E X)) (e : E) :
    direct finish stages e =
      (calls finish stages e).bind (fun y => .ret (some y)) := by
  induction stages generalizing e with
  | nil => rfl
  | cons s rest ih =>
      simp only [direct, complete, calls, Trace.assoc, Trace.bind, ih]

/-- A caller saving the intermediate closure and another caller applying
it later can use the same compiled prefix. -/
theorem split (finish : E → Trace n Y) (first more : List (Stage n E X)) (e : E) :
    calls finish (first ++ more) e =
      (calls Trace.ret first e).bind (calls finish more) := by
  induction first generalizing e with
  | nil => rfl
  | cons s rest ih =>
      simp only [List.cons_append, calls, Trace.assoc]
      exact congrArg (Trace.bind (produce s e)) (funext ih)

namespace Replay
open ScriptTail (Move)

def privateCell (first limit i : Nat) : Bool := first ≤ i && i < limit

/-- The result table is a fresh slot after the arguments. Each subsequent
invocation may use different sources. The caller receives the result in a
slot outside the procedure, after its value has been read. -/
abbrev Valid (parent first stop limit result dest : Nat) (moves : List Move) : Prop :=
  parent < first ∧ first < stop ∧ stop ≤ result ∧ result < limit ∧ limit ≤ dest ∧
  first ∈ moves.map Prod.fst ∧ (moves.map Prod.fst).Nodup ∧
  ∀ i ∈ moves.map Prod.fst, first ≤ i ∧ i < stop

def check (parent first stop limit result dest : Nat) (moves : List Move) : Bool :=
  decide (Valid parent first stop limit result dest moves)

theorem check_iff (parent first stop limit result dest : Nat) (moves : List Move) :
    check parent first stop limit result dest moves = true ↔
      Valid parent first stop limit result dest moves := by
  simp [check]

theorem earlier {parent first stop limit result dest : Nat} {moves : List Move}
    (ok : check parent first stop limit result dest moves = true) :
    parent < result := by
  rcases (check_iff ..).mp ok with ⟨a, b, c, _⟩
  omega

theorem enter {parent first stop limit result dest : Nat} {moves : List Move}
    (ok : check parent first stop limit result dest moves = true)
    (blank : V) (caller : Cells V) :
    let start := ScriptCall.invoke (privateCell first limit) blank caller moves
    (∀ i j, (i,j) ∈ moves → start i = caller j) ∧
    (∀ i, stop ≤ i → i < limit → start i = blank) ∧
    start parent = caller parent := by
  rcases (check_iff ..).mp ok with ⟨outside, _, lo, hi, _, _, unique, args⟩
  have h := ScriptCall.enter (privateCell first limit) blank caller moves unique (by
    intro i m
    have := args i m
    simp only [privateCell, Bool.and_eq_true, decide_eq_true_eq]
    omega)
  refine ⟨h.1, ?_, h.2.2 parent (by simp [privateCell, Nat.not_le.mpr outside])⟩
  intro i start last
  apply h.2.1
  · exact fun m => (Nat.not_lt.mpr start) (args i m).2
  · simp only [privateCell, Bool.and_eq_true, decide_eq_true_eq]
    omega

theorem deliver {parent first stop limit result dest : Nat} {moves : List Move}
    (ok : check parent first stop limit result dest moves = true)
    (caller final : Cells V) :
    let after := ScriptCall.deliver (privateCell first limit) caller final result dest
    after dest = final result ∧
    (∀ i, first ≤ i → i < limit → after i = caller i) ∧
    (∀ i, i ≠ dest → (i < first ∨ limit ≤ i) → after i = final i) := by
  rcases (check_iff ..).mp ok with ⟨_, _, _, _, beyond, _⟩
  refine ⟨by simp [ScriptCall.deliver, restart], ?_, ?_⟩
  · intro i lo hi
    have ne : i ≠ dest := by omega
    simp [ScriptCall.deliver, restart, ne, privateCell, lo, hi]
  · intro i ne out
    have outside : privateCell first limit i = false := by
      rcases out with lo | hi
      · simp [privateCell, Nat.not_le.mpr lo]
      · simp [privateCell, Nat.not_lt.mpr hi]
    simp [ScriptCall.deliver, restart, ne, outside]

end Replay
end Yulang.ProducerStages
