import Yulang.WindowByteStack
import Yulang.WindowByteFlat

/-!
# Array-backed continuations and closures

A cell stores an ordinary frame, a boundary or a handler. There is no
physical seam cell. Saved continuations use the same descriptors even
when stored recursively inside a tuple, an environment or another frame.

`Valid` checks only the representation. In particular, `stuck`, a missing
handle and a bad argument are all valid representations. Type safety
must follow separately from inference.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open OperationalTyping (Boundary)
open Directed (Occurrence)
open Image (Word)
open Byte (Addr PC)

variable {n : Nat} {Key : Type}

mutual
inductive Item (n : Nat) (Key : Type) where
  | leaf (a : Word)
  | pair (x y : Item n Key)
  | emptyRecord
  | record (i : Nat) (x tail : Item n Key)
  | variant (i : Nat) (x : Item n Key)
  | closure (body : Addr n Key Word) (env : List (Work n Key))
  | resume (stack : List (Storage.Window (Cell n Key)))
  | external (handle : Word)
  | abort

inductive Work (n : Nat) (Key : Type) where
  | value (v : Item n Key)
  | ask (m : Occurrence n Key) (d : Item n Key) (stack : List (Storage.Window (Cell n Key)))
  | eval (e : Addr n Key Word) (env : List (Work n Key))
  | code (program : PC n Key Word) (env : List (Work n Key))
  | fix (rhs : Addr n Key Word) (env : List (Work n Key))
  | frame (x : Work n Key) (cell : Cell n Key)
  | stuck
  | abort (diagnostic : Word)

inductive Cell (n : Nat) (Key : Type) where
  | group (tail : PC n Key Word) (env : List (Work n Key))
  | apply (x : Work n Key)
  | letE (body : Addr n Key Word) (env : List (Work n Key))
  | branch (yes no : Work n Key)
  | left (y : Work n Key)
  | right (x : Item n Key)
  | fst
  | snd
  | first (i : Nat) (tail : Work n Key)
  | rest (i : Nat) (x : Item n Key)
  | field (i : Nat)
  | variant (i : Nat)
  | emit (key : Key)
  | resume (stack : List (Storage.Window (Cell n Key)))
  | abort

  | boundary (b : Boundary n Key)
  | handle (key : Key) (ret arm : Addr n Key Word) (env : List (Work n Key))
end

abbrev Stack (n : Nat) (Key : Type) := Storage.Stack (Cell n Key)
abbrev Saved (n : Nat) (Key : Type) := Storage.Saved (Cell n Key)

structure State (n : Nat) (Key : Type) where
  focus : Work n Key
  stack : Stack n Key

inductive Pulse (n : Nat) (Key : Type) where
  | done (x : Item n Key)
  | request (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key)
  | step (s : State n Key)
  | error
  | abort (diagnostic : Word)

abbrev Feed (n : Nat) (Key : Type) := Action (Item n Key) (Work n Key)

mutual
def Item.read : Item n Key → Object n Key Word
  | .leaf x => .leaf x
  | .pair x y => .pair x.read y.read
  | .emptyRecord => .emptyRecord
  | .record i x t => .record i x.read t.read
  | .variant i x => .variant i x.read
  | .closure body env => .closure body.read (env.map Work.read)
  | .resume k => .resume (readSaved k)
  | .external x => .external x
  | .abort => .abort

def Work.read : Work n Key → Job n Key Word
  | .value x => .value x.read
  | .ask m d k => .ask m d.read (readSaved k)
  | .eval e env => .eval e.read (env.map Work.read)
  | .code p env => .code p.read (env.map Work.read)
  | .fix e env => .fix e.read (env.map Work.read)
  | .frame x f => .chain x.read f.read
  | .stuck => .stuck
  | .abort x => .abort x

def Cell.read : Cell n Key → Frame n Key Word
  | .group p env => .group p.read (env.map Work.read)
  | .apply x => .apply x.read
  | .letE e env => .letE e.read (env.map Work.read)
  | .branch yes no => .branch yes.read no.read
  | .left y => .left y.read
  | .right x => .right x.read
  | .fst => .fst
  | .snd => .snd
  | .first i x => .first i x.read
  | .rest i x => .rest i x.read
  | .field i => .field i
  | .variant i => .variant i
  | .emit k => .emit k
  | .resume k => .resume (readSaved k)
  | .abort => .abort

  | .boundary b => .boundary b
  | .handle k r a env => .handle k r.read a.read (env.map Work.read)

def readSaved : Saved n Key → List (Frame n Key Word)
  | [] => []
  | w :: rest => readWindow w ++ readSaved rest

def readWindow : Storage.Window (Cell n Key) → List (Frame n Key Word)
  | ⟨arr,lo,hi⟩ => ((readArray arr).take hi).drop lo

def readArray : Array (Cell n Key) → List (Frame n Key Word)
  | ⟨xs⟩ => xs.map Cell.read
end

theorem saved_eq (k : Saved n Key) : readSaved k = (Storage.saved k).map Cell.read := by
  induction k with
  | nil => simp [readSaved,Storage.saved]
  | cons w rest ih =>
    rcases w with ⟨⟨xs⟩,lo,hi⟩
    simp only [readSaved,readWindow,readArray,ih,Storage.saved,Storage.Window.cells,
      List.flatMap_cons,List.map_append,List.map_drop,List.map_take]

def State.read (s : State n Key) :=
  Windows.attach (s.stack.cells.map Cell.read) s.focus.read

def Pulse.read : Pulse n Key → Head n Key Word
  | .done x => .done x.read
  | .request m x k => .request m x.read (readSaved k)
  | .step s => .step s.read
  | .error => .error
  | .abort d => .abort d

def Cell.wall : Cell n Key → Bool
  | .boundary .. | .handle .. => true
  | _ => false

/-- Wall-free windows are allowed. If a wall exists it starts the window. -/
def Shape (xs : List (Cell n Key)) : Prop :=
  ∀ f ∈ xs.tail, Cell.wall f = false

mutual
inductive Item.Valid : Item n Key → Prop where
  | leaf {a} : Item.Valid (.leaf a)
  | pair {x y} : Item.Valid x → Item.Valid y → Item.Valid (.pair x y)
  | emptyRecord : Item.Valid .emptyRecord
  | record {i x t} : Item.Valid x → Item.Valid t → Item.Valid (.record i x t)
  | variant {i x} : Item.Valid x → Item.Valid (.variant i x)
  | closure {body env} : (∀ v ∈ env, Work.Valid v) → Item.Valid (.closure body env)
  | resume {k} : SavedValid k → Item.Valid (.resume k)
  | external {h} : Item.Valid (.external h)
  | abort : Item.Valid .abort

inductive Work.Valid : Work n Key → Prop where
  | value {v} : Item.Valid v → Work.Valid (.value v)
  | ask {m d k} : Item.Valid d → SavedValid k → Work.Valid (.ask m d k)
  | eval {e env} : (∀ v ∈ env, Work.Valid v) → Work.Valid (.eval e env)
  | code {p env} : (∀ v ∈ env, Work.Valid v) → Work.Valid (.code p env)
  | fix {e env} : (∀ v ∈ env, Work.Valid v) → Work.Valid (.fix e env)
  | frame {x f} : Work.Valid x → Cell.Valid f → Work.Valid (.frame x f)
  | stuck : Work.Valid .stuck
  | abort {d} : Work.Valid (.abort d)

inductive Cell.Valid : Cell n Key → Prop where
  | group {p env} : (∀ v ∈ env, Work.Valid v) → Cell.Valid (.group p env)
  | apply {x} : Work.Valid x → Cell.Valid (.apply x)
  | letE {e env} : (∀ v ∈ env, Work.Valid v) → Cell.Valid (.letE e env)
  | branch {x y} : Work.Valid x → Work.Valid y → Cell.Valid (.branch x y)
  | left {x} : Work.Valid x → Cell.Valid (.left x)
  | right {x} : Item.Valid x → Cell.Valid (.right x)
  | fst : Cell.Valid .fst
  | snd : Cell.Valid .snd
  | first {i t} : Work.Valid t → Cell.Valid (.first i t)
  | rest {i x} : Item.Valid x → Cell.Valid (.rest i x)
  | field {i} : Cell.Valid (.field i)
  | variant {i} : Cell.Valid (.variant i)
  | emit {i} : Cell.Valid (.emit i)
  | resume {k} : SavedValid k → Cell.Valid (.resume k)
  | abort : Cell.Valid .abort
  | boundary {b} : Cell.Valid (.boundary b)
  | handle {i r a env} : (∀ v ∈ env, Work.Valid v) → Cell.Valid (.handle i r a env)

inductive SavedValid : Saved n Key → Prop where
  | mk {k} : Storage.Ready Shape k → (∀ f ∈ Storage.saved k, Cell.Valid f) → SavedValid k
end

def StackValid (s : Stack n Key) : Prop :=
  s.Valid Shape ∧ ∀ f ∈ s.cells, Cell.Valid f

def State.Valid (s : State n Key) := s.focus.Valid ∧ StackValid s.stack

def Pulse.Valid : Pulse n Key → Prop
  | .done x => x.Valid
  | .request _ d k => d.Valid ∧ SavedValid k
  | .step t => t.Valid
  | .error | .abort _ => True

theorem SavedValid.nil : SavedValid (n := n) (Key := Key) [] :=
  ⟨fun _ h => False.elim (List.not_mem_nil h),fun _ h => False.elim (List.not_mem_nil h)⟩

theorem StackValid.empty : StackValid (n := n) (Key := Key) .empty :=
  ⟨Storage.Stack.empty_valid Shape,by rw [Storage.Stack.empty_eq]; simp⟩

def EnvValid (env : List (Work n Key)) := ∀ x ∈ env, Work.Valid x

theorem EnvValid.cons {x : Work n Key} {env : List (Work n Key)}
    (a : x.Valid) (b : EnvValid env) : EnvValid (x::env) := by
  intro y mem
  rcases List.mem_cons.mp mem with rfl | h
  · exact a
  · exact b _ h

theorem EnvValid.get {env : List (Work n Key)} (h : EnvValid env) (i : Nat) :
    (env[i]?.getD .stuck).Valid := by
  cases eq : env[i]? with
  | none => exact .stuck
  | some x => exact h x (List.mem_of_getElem? eq)

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
