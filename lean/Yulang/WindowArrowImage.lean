import Yulang.WindowArrowSimulation
import Yulang.Binary64

/-!
# A finite code image for higher-order calls

`Object.external` and `Item.external` now carry a code address. A body
is a full recursive program. Its argument is the job in slot zero, with
all functions of the image (including this one) in the remaining slots.
Reading a function or passing it as a callback never evaluates its body.

The encoding of addresses as natural-valued integers under `external`
is local to this interpreter. A literal integer is still a leaf. There
is no source-level conversion from an integer to a callable object.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Image

open Inference (Base)
open Directed (raw)

inductive Word where
  | int (value : Int)
  | str (value : String)
  | bool (value : Bool)
  | unit
  | rat (value : Rat)
  | float (value : Binary64.Value)

instance : DecidableEq Word := by
  intro x y
  cases x <;> cases y
  case unit.unit => exact isTrue rfl
  case int.int a b => exact decidable_of_iff (a = b) ⟨congrArg Word.int,Word.int.inj⟩
  case str.str a b => exact decidable_of_iff (a = b) ⟨congrArg Word.str,Word.str.inj⟩
  case bool.bool a b => exact decidable_of_iff (a = b) ⟨congrArg Word.bool,Word.bool.inj⟩
  case rat.rat a b => exact decidable_of_iff (a = b) ⟨congrArg Word.rat,Word.rat.inj⟩
  case float.float a b => exact decidable_of_iff (a = b) ⟨congrArg Word.float,Word.float.inj⟩
  all_goals exact isFalse (fun h => nomatch h)

def tag : Word → Base
  | .int _ => .int
  | .str _ => .str
  | .bool _ => .bool
  | .unit => .unit
  | .rat _ => .rat
  | .float _ => .float

def truth : Word → Bool
  | .bool b => b
  | _ => false

def address (i : Nat) := Word.int (.ofNat i)

variable {n : Nat} {Key : Type}

abbrev Library (n : Nat) (Key : Type) := Array (Program n Key Word)

def fetch (lib : Library n Key) : Word → Option (Program n Key Word)
  | .int (.ofNat i) => lib[i]?
  | _ => none

def slots (lib : Library n Key) := List.range lib.size

def references (ids : List Nat) : List (Job n Key Word) :=
  ids.map fun i => .value (.external (address i))

def machine (lib : Library n Key) : Machine n Key Word :=
  let names := references (slots lib)
  ⟨tag, truth, fun h x =>
    match fetch lib h with
    | some body => .code body (x :: names)
    | none => .stuck⟩

def handles (ids : List Nat) : List (Work n Key Word) :=
  ids.map fun i => .value (.external (address i))

/-- Build the environment once. In particular, a recursive call does
not traverse the table of functions, the argument or the continuation. -/
structure Runtime (n : Nat) (Key : Type) where
  lib : Library n Key
  globals : List (Work n Key Word)
  installed : globals = handles (slots lib)

def prepare (lib : Library n Key) : Runtime n Key :=
  ⟨lib, handles (slots lib), rfl⟩

variable (R : Runtime n Key)

def invoke (h : Word) (x : Work n Key Word) : Work n Key Word :=
  match fetch R.lib h with
  | some body => .code body (x :: R.globals)
  | none => .stuck

def call : Item n Key Word → Work n Key Word → Work n Key Word
  | .closure body env, x => .eval body (x :: env)
  | .resume k, x => .frame x (.resume k)
  | .external h, x => invoke R h x
  | .abort, x => .frame x .abort
  | _, _ => .stuck

theorem read_handles (ids : List Nat) :
    ((handles (n := n) (Key := Key) ids).map Work.read) = references ids := by
  simp [handles, references, Function.comp_def, Work.read, Item.read]

theorem load_references (ids : List Nat) :
    ((references (n := n) (Key := Key) ids).map load) = handles ids := by
  simp [handles, references, Function.comp_def, load, encode]

theorem invoke_eq (h : Word) (x : Work n Key Word) :
    (invoke R h x).read = (machine R.lib).invoke h x.read := by
  simp only [invoke, machine]
  cases fetch R.lib h <;> simp [Work.read, R.installed, read_handles]

theorem call_eq (v : Item n Key Word) (x : Work n Key Word) :
    (call R v x).read = ArrowPackets.call (machine R.lib) v.read x.read := by
  cases v <;> simp [call, ArrowPackets.call, Item.read, Work.read, Plain.read, invoke_eq]

/-- The body receives precisely this argument work and the already
prepared function table, with no normalization or readback. -/
theorem enter_body (i : Nat) {body : Program n Key Word} (get : R.lib[i]? = some body)
    (x : Work n Key Word) :
    call R (.external (address i)) x = .code body (x :: R.globals) := by
  simp [call, invoke, address, fetch, get]

/-- Keep the ordinary transitions of the segmented machine. Function
application goes to the code image. No reference jobs occur here. -/
def accept (outer : Stack n Key Word) :
    Plain n Key Word → Item n Key Word → State n Key Word
  | .group tail env, v => ⟨.code tail (.value v :: env), outer⟩
  | .apply arg, v => ⟨call R v arg, outer⟩
  | .letE body env, v => ⟨.eval body (.value v :: env), outer⟩
  | .branch yes no, .leaf d => ⟨if truth d then yes else no, outer⟩
  | .left y, v => ⟨y, push (.right v) outer⟩
  | .right x, v => ⟨.value (.pair x v), outer⟩
  | .fst, .pair x _ => ⟨.value x, outer⟩
  | .snd, .pair _ y => ⟨.value y, outer⟩
  | .first i tail, v => ⟨tail, push (.rest i v) outer⟩
  | .rest i v, tail => ⟨.value (.record i v tail), outer⟩
  | .field i, v => ⟨((v.lookup i).map Work.value).getD .stuck, outer⟩
  | .variant i, v => ⟨.value (.variant i v), outer⟩
  | .emit i, v => ⟨.ask (raw i) v [], outer⟩
  | .resume k, v => reply k v outer
  | .abort, .leaf a => ⟨.abort a, outer⟩
  | _, _ => ⟨.stuck, outer⟩

def complete (v : Item n Key Word) : Stack n Key Word → Pulse n Key Word
  | [] => .done v
  | .block [] .seam :: rest => complete v rest
  | .block [] (.boundary _) :: rest => .step ⟨.value v, rest⟩
  | .block [] (.handle _ ret _ env) :: rest => .step ⟨.eval ret (.value v :: env), rest⟩
  | .block (p :: ps) h :: rest => .step (accept R (.block ps h :: rest) p v)

variable [DecidableEq Key]

def focus : Work n Key Word → Stack n Key Word → Pulse n Key Word
  | .value v, s => complete R v s
  | .ask m d k, s => (dispatch m k s).act d
  | .eval e env, s => .step ⟨enter env e, s⟩
  | .code (.finish e) env, s => .step ⟨.eval e env, s⟩
  | .code (.group rhs tail) env, s => .step ⟨.fix rhs env, push (.group tail env) s⟩
  | .fix e env, s => .step ⟨.eval e (.fix e env :: env), s⟩
  | .frame y p, s => focus y (push p s)
  | .seal y h, s => focus y (.block [] h :: s)
  | .stuck, _ => .error
  | .abort a, _ => if tag a = .str then .abort a else .error

def tick (s : State n Key Word) := focus R s.focus s.stack

omit [DecidableEq Key] in
theorem accept_eq (outer : Stack n Key Word) (p : Plain n Key Word) (v : Item n Key Word) :
    (accept R outer p v).read = (Windows.accept (machine R.lib) outer p v).read := by
  cases p with
  | apply x => simp [accept, Windows.accept, State.read, call_eq, Windows.call_eq]
  | branch | fst | snd | abort => cases v <;> rfl
  | _ => rfl

omit [DecidableEq Key] in
theorem complete_eq (v : Item n Key Word) (s : Stack n Key Word) :
    (complete R v s).read = (Windows.complete (machine R.lib) v s).read := by
  induction s with
  | nil => rfl
  | cons g s ih =>
    obtain ⟨ps,h⟩ := g
    cases ps with
    | nil =>
      cases h with
      | seam => exact ih
      | _ => rfl
    | cons p ps => simp only [complete, Windows.complete, Pulse.read, accept_eq]

theorem focus_eq (x : Work n Key Word) (s : Stack n Key Word) :
    (focus R x s).read = (Windows.focus (machine R.lib) x s).read := by
  cases x with
  | value v => exact complete_eq R v s
  | frame y p => exact focus_eq y (push p s)
  | «seal» y h => exact focus_eq y (.block [] h :: s)
  | code p => cases p <;> rfl
  | _ => rfl

theorem tick_eq (s : State n Key Word) :
    (tick R s).read = (Windows.tick (machine R.lib) s).read :=
  focus_eq R _ _

/-- The concrete machine starts a body by a single lookup. Simulate it
directly against the frame machine, for all states and all code images. -/
theorem tick_exact (s : State n Key Word) :
    Shows (machine R.lib) s.read (tick R s).read := by
  rw [tick_eq]
  exact Windows.tick_exact _ _

end Yulang.UnifiedInference.ArrowPackets.Windows.Image
