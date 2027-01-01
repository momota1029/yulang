import Std

/-!
# Compiling the arrow skeleton of a scheme

An atom is an input, an output or a hole delegated to the original opener.
All operations may change the entire state, including fresh identifiers,
the current instance and the graph. The caller decides whether the root
is eligible for a direct target before running the shared program.
-/
namespace Yulang.OpeningProgram

variable {Atom Row State Value Target : Type}

inductive Tree (Atom Row : Type) where
  | atom (a : Atom)
  | arrow (dom : Tree Atom Row) (row : Row) (cod : Tree Atom Row)

structure Ops (Atom Row State Value Target : Type) where
  atom : Atom → Bool → State → Value × State
  name : Row → Value → State → Value × State
  finish : Row → Bool → Value → Value → State → Value × State
  direct : Row → Bool → Value → Value → State → Target × State
  value : Value → Target

variable (ops : Ops Atom Row State Value Target)

/-- Ordinary recursive opening at either polarity. -/
def eval : Tree Atom Row → Bool → State → Value × State
  | .atom a, pos, s => ops.atom a pos s
  | .arrow dom row cod, pos, s =>
    let (arg, s) := eval dom (!pos) s
    let (input, s) := ops.name row arg s
    let (output, s) := eval cod pos s
    ops.finish row pos input output s

def target (direct : Bool) (t : Tree Atom Row) (pos : Bool) (s : State) : Target × State :=
  match direct, t with
  | true, .arrow dom row cod =>
    let (arg, s) := eval ops dom (!pos) s
    let (input, s) := ops.name row arg s
    let (output, s) := eval ops cod pos s
    ops.direct row pos input output s
  | _, _ =>
    let (v, s) := eval ops t pos s
    (ops.value v, s)

inductive Cmd (Atom Row : Type) where
  | atom (a : Atom) (pos : Bool)
  | name (row : Row)
  | finish (row : Row) (pos : Bool)

abbrev Code (Atom Row : Type) := List (Cmd Atom Row)

def emit : Tree Atom Row → Bool → Code Atom Row → Code Atom Row
  | .atom a, pos, tail => .atom a pos :: tail
  | .arrow dom row cod, pos, tail =>
    emit dom (!pos) (.name row :: emit cod pos (.finish row pos :: tail))

def run : Code Atom Row → State → List Value → Option (List Value × State)
  | [], s, vs => some (vs, s)
  | .atom a pos :: tail, s, vs =>
    let (v, s) := ops.atom a pos s
    run tail s (v :: vs)
  | .name row :: tail, s, v :: vs =>
    let (input, s) := ops.name row v s
    run tail s (input :: vs)
  | .finish row pos :: tail, s, output :: input :: vs =>
    let (v, s) := ops.finish row pos input output s
    run tail s (v :: vs)
  | _, _, _ => none

/-- A subtree pushes one value. Any suffix runs in exactly the state
the recursive opener would have produced. -/
theorem emit_exact (t : Tree Atom Row) (pos : Bool) (s : State) (vs : List Value)
    (tail : Code Atom Row) :
    run ops (emit t pos tail) s vs =
      let (v, s') := eval ops t pos s
      run ops tail s' (v :: vs) := by
  induction t generalizing pos s vs tail with
  | atom => rfl
  | arrow dom row cod left right =>
    simp only [emit, left, right, run, eval]

/-- Only the root finish is separate. Both modes use identical code. -/
structure Program (Atom Row : Type) where
  code : Code Atom Row
  root : Option (Row × Bool)

def compile : Tree Atom Row → Bool → Program Atom Row
  | .atom a, pos => ⟨[.atom a pos], none⟩
  | .arrow dom row cod, pos =>
    ⟨emit dom (!pos) (.name row :: emit cod pos []), some (row, pos)⟩

def execute (direct : Bool) (p : Program Atom Row) (s : State) (vs : List Value) :
    Option ((Target × State) × List Value) :=
  match p.root, run ops p.code s vs with
  | none, some (v :: rest, s') => some ((ops.value v, s'), rest)
  | some (row, pos), some (output :: input :: rest, s') =>
    if direct then some (ops.direct row pos input output s', rest)
    else
      let (v, s'') := ops.finish row pos input output s'
      some ((ops.value v, s''), rest)
  | _, _ => none

theorem execute_exact (direct : Bool) (t : Tree Atom Row) (pos : Bool)
    (s : State) (vs : List Value) :
    execute ops direct (compile t pos) s vs = some (target ops direct t pos s, vs) := by
  cases t with
  | atom => cases direct <;> rfl
  | arrow dom row cod =>
    cases direct <;> simp only [execute, compile, emit_exact, run, target, eval] <;> rfl

def arrows : Tree Atom Row → Nat
  | .atom _ => 0
  | .arrow dom _ cod => arrows dom + arrows cod + 1

theorem emit_length (t : Tree Atom Row) (pos : Bool) (tail : Code Atom Row) :
    (emit t pos tail).length = 3 * arrows t + 1 + tail.length := by
  induction t generalizing pos tail with
  | atom => simp [emit, arrows, Nat.add_comm]
  | arrow dom row cod left right =>
    rw [emit, left, List.length_cons, right, List.length_cons, arrows]
    omega

/-- One command per opaque atom, two per arrow including the external
finish. This counts the skeleton only, with no bound on the cost of a hole. -/
theorem compile_length (t : Tree Atom Row) (pos : Bool) :
    let p := compile t pos
    p.code.length + (if p.root.isSome then 1 else 0) = 3 * arrows t + 1 := by
  cases t with
  | atom => rfl
  | arrow dom row cod =>
    simp only [compile, emit_length, List.length_cons, List.length_nil, arrows,
      Option.isSome_some, ↓reduceIte]
    omega

end Yulang.OpeningProgram
