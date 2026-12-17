import Yulang.WindowByteEager

/-!
# Register transfers for application and return

The finite command tables classify the input. Each row below additionally
specifies the operand layout, stack edit, and source of the next job.
The interpreter instantiates the slots with actual addresses, environments,
values and saved windows. The Rust emitter instantiates the same rows with
register names. No bytecode lookup, stack edit or callback happens while
constructing a row.

`none` from the feed table means refusal. By contrast, a call of an
inappropriate value is accepted and installs the stuck job. An external
nonnegative integer schedules a read even when there will be no entry.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls

open Control (Command ItemTag PlainTag WallTag PulseTag FeedTag)
open Trace (Jump Plan)

/-- Address and program registers are distinct. A pending argument keeps
its environment. Recording a value as an argument requires an explicit
`Arg.value`, which cannot stand for the job of a delayed argument. -/
structure Slots where
  addr : Type
  pc : Type
  env : Type
  job : Type
  val : Type
  saved : Type
  label : Type
  key : Type
  word : Type

variable {r : Slots}

inductive Arg (r : Slots) where
  | job (x : r.job)
  | value (v : r.val)

inductive Save (r : Slots) where
  | resume (k : r.saved)
  | abort
  | right (v : r.val)
  | rest (i : r.label) (v : r.val)

inductive Edit (r : Slots) where
  | eval (a : r.addr) (env : r.env) (x : Arg r)
  | code (p : r.pc) (env : r.env) (x : Arg r)
  | push (cell : Save r) (x : r.job)
  | global (w : r.word) (x : r.job)
  | choose (v : r.val) (yes no : r.job)
  | pair (x y : r.val)
  | project (first : Bool) (v : r.val)
  | record (i : r.label) (v tail : r.val)
  | field (i : r.label) (v : r.val)
  | variant (i : r.label) (v : r.val)
  | request (k : r.key) (v : r.val)
  | restore (k : r.saved) (v : r.val)
  | raise (v : r.val)
  | value (v : r.val)

/-- Only callable items expose an operand in the function position. -/
def Callee (r : Slots) : ItemTag → Type
  | .Closure => r.addr × r.env
  | .Resume => r.saved
  | .External => r.word
  | _ => Unit

def invoke (x : r.job) : (t : ItemTag) → Callee r t → Option (Command × Edit r)
  | .Closure, (a,e) => some (.CallClosure,.eval a e (.job x))
  | .Resume, k => some (.CallResume,.push (.resume k) x)
  | .External, i => some (.CallGlobal,.global i x)
  | .Abort, _ => some (.CallAbort,.push .abort x)
  | _, _ => none

/-- Plain arguments kept as suspended jobs in the model are emitted as
addresses together with the environment of the instruction. -/
def Wait (r : Slots) : PlainTag → Type
  | .Group => r.pc × r.env
  | .Apply | .Left => r.job
  | .LetE => r.addr × r.env
  | .Branch => r.job × r.job
  | .Right => r.val
  | .First => r.label × r.job
  | .Rest => r.label × r.val
  | .Field | .Variant => r.label
  | .Emit => r.key
  | .Resume => r.saved
  | .Fst | .Snd | .Abort => Unit

inductive Return (r : Slots) where
  | forward (f : r.val) (x : r.job)
  | edit (cmd : Command) (action : Edit r)

def accept (v : r.val) : (t : PlainTag) → Wait r t → Return r
  | .Group, (p,e) => .edit .BindGroup (.code p e (.value v))
  | .Apply, x => .forward v x
  | .LetE, (a,e) => .edit .BindLet (.eval a e (.value v))
  | .Branch, (x,y) => .edit .Choose (.choose v x y)
  | .Left, y => .edit .EvalRight (.push (.right v) y)
  | .Right, x => .edit .Pair (.pair x v)
  | .Fst, _ => .edit .Fst (.project true v)
  | .Snd, _ => .edit .Snd (.project false v)
  | .First, (i,y) => .edit .EvalRest (.push (.rest i v) y)
  | .Rest, (i,x) => .edit .Record (.record i x v)
  | .Field, i => .edit .Field (.field i v)
  | .Variant, i => .edit .Variant (.variant i v)
  | .Emit, k => .edit .Request (.request k v)
  | .Resume, k => .edit .Reply (.restore k v)
  | .Abort, _ => .edit .Raise (.raise v)

def Wall (r : Slots) : WallTag → Type
  | .Handle => r.addr × r.env
  | _ => Unit

/-- A plain window has no separate seam cell to pop. -/
def cross (v : r.val) : (t : WallTag) → Wall r t → Option (Command × Edit r)
  | .Boundary, _ => some (.ExitBoundary,.value v)
  | .Handle, (a,e) => some (.HandleReturn,.eval a e (.value v))
  | .Seam, _ => none

def Observed (r : Slots) : PulseTag → Type
  | .Done => r.val
  | .Request => r.val × r.saved
  | _ => Unit

def Input (r : Slots) : FeedTag → Type
  | .Answer => r.val
  | _ => r.job

inductive Exchange (r : Slots) where
  | answer (k : r.saved) (v : r.val)
  | call (f : r.val) (x : r.job)
  | resume (k : r.saved) (x : r.job)

/-- Calling the captured continuation evaluates a job before restoring
its windows. An answer installs the actual value immediately. -/
def exchange (r : Slots) :
    (p : PulseTag) → (i : FeedTag) → Observed r p → Input r i → Option (Command × Exchange r)
  | .Request, .Answer, (_,k), v => some (.Answer,.answer k v)
  | .Done, .CallResult, v, x => some (.ApplyResult,.call v x)
  | .Request, .CallPayload, (v,_), x => some (.ApplyPayload,.call v x)
  | .Request, .CallResume, (_,k), x => some (.ApplyResume,.resume k x)
  | _, _, _, _ => none

variable {n : Nat} {Key : Type}

abbrev values (n : Nat) (Key : Type) : Slots :=
  ⟨Control.Location n Key,Control.Group n Key,Env n Key,Work n Key,Item n Key,
    Saved n Key,Nat,Key,Image.Word⟩

def Arg.read : Arg (values n Key) → Work n Key
  | .job x => x
  | .value v => .value v

def Save.read : Save (values n Key) → Cell n Key
  | .resume k => .resume k
  | .abort => .abort
  | .right v => .right v
  | .rest i v => .rest i v

def Edit.install (s : Stack n Key) : Edit (values n Key) → Jump n Key
  | .eval a env x => .ready ⟨.eval a (x.read :: env),s⟩
  | .code p env x => .ready ⟨.code p (x.read :: env),s⟩
  | .push cell x => .ready ⟨x,s.push cell.read⟩
  | .global (.int (.ofNat i)) x => .invoke i x s
  | .choose (.leaf w) x y => .ready ⟨if Image.truth w then x else y,s⟩
  | .pair x y => .ready ⟨.value (.pair x y),s⟩
  | .project first (.pair x y) => .ready ⟨.value (if first then x else y),s⟩
  | .record i x y => .ready ⟨.value (.record i x y),s⟩
  | .field i v => .ready ⟨((Item.lookup i v).map Work.value).getD .stuck,s⟩
  | .variant i v => .ready ⟨.value (.variant i v),s⟩
  | .request k v => .ready ⟨.ask (Directed.raw k) v [],s⟩
  | .restore k v => .ready ⟨.value v,s.restore k⟩
  | .raise (.leaf w) => .ready ⟨.abort w,s⟩
  | .value v => .ready ⟨.value v,s⟩
  | _ => .ready ⟨.stuck,s⟩

def item : Item n Key → ItemTag
  | .leaf _ => .Leaf
  | .pair .. => .Pair
  | .emptyRecord => .EmptyRecord
  | .record .. => .Record
  | .variant .. => .Variant
  | .closure .. => .Closure
  | .resume _ => .Resume
  | .external _ => .External
  | .abort => .Abort

def callee : (v : Item n Key) → Callee (values n Key) (item v)
  | .closure a env => (a,env)
  | .resume k => k
  | .external w => w
  | .leaf _ | .pair .. | .emptyRecord | .record .. | .variant .. | .abort => ()

def select (cmd : Command) (s : Stack n Key)
    (slot : Option (Command × Edit (values n Key))) : Jump n Key :=
  match slot with
  | none => .ready ⟨.stuck,s⟩
  | some (op,edit) =>
    if Command.book.ord cmd = Command.book.ord op then edit.install s
    else .ready ⟨.stuck,s⟩

def apply (cmd : Command) (v : Item n Key) (x : Work n Key) (s : Stack n Key) :=
  select cmd s (invoke (r := values n Key) x (item v) (callee v))

def start (v : Item n Key) (x : Work n Key) (s : Stack n Key) :=
  apply (Control.callRow (item v)) v x s

def receive (s : Stack n Key) (v : Item n Key) (t : PlainTag) (fields : Wait (values n Key) t) :=
  let cmd := Control.returnTable t (item v)
  match accept (r := values n Key) v t fields with
  | .edit op edit => select cmd s (some (op,edit))
  | .forward f x => apply cmd f x s

def exit (s : Stack n Key) (v : Item n Key) (t : WallTag) (fields : Wall (values n Key) t) :=
  select (Control.completeTable t) s (cross (r := values n Key) v t fields)

def pop (s : Stack n Key) (v : Item n Key) : Cell n Key → Jump n Key
  | .group p e => receive s v .Group (p,e)
  | .apply x => receive s v .Apply x
  | .letE a e => receive s v .LetE (a,e)
  | .branch x y => receive s v .Branch (x,y)
  | .left x => receive s v .Left x
  | .right x => receive s v .Right x
  | .fst => receive s v .Fst ()
  | .snd => receive s v .Snd ()
  | .first i x => receive s v .First (i,x)
  | .rest i x => receive s v .Rest (i,x)
  | .field i => receive s v .Field i
  | .variant i => receive s v .Variant i
  | .emit k => receive s v .Emit k
  | .resume k => receive s v .Resume k
  | .abort => receive s v .Abort ()
  | .boundary _ => exit s v .Boundary ()
  | .handle _ a _ e => exit s v .Handle (a,e)

def finish (v : Item n Key) (s : Stack n Key) : Plan n Key :=
  match s.pop with
  | none => .ready (.done v)
  | some (cell,t) => .jump (pop t v cell)

def pulse : Pulse n Key → PulseTag
  | .step _ => .Step
  | .request .. => .Request
  | .done _ => .Done
  | .error => .Error
  | .abort _ => .Abort

def observe : (h : Pulse n Key) → Observed (values n Key) (pulse h)
  | .request _ v k => (v,k)
  | .done v => v
  | .step _ | .error | .abort _ => ()

def kind : Feed n Key → FeedTag
  | .answer _ => .Answer
  | .callResult _ => .CallResult
  | .callPayload _ => .CallPayload
  | .callResume _ => .CallResume

def input : (f : Feed n Key) → Input (values n Key) (kind f)
  | .answer v => v
  | .callResult x | .callPayload x | .callResume x => x

def Exchange.install : Exchange (values n Key) → Jump n Key
  | .answer k v => (Edit.restore (r := values n Key) k v).install .empty
  | .call v x => start v x .empty
  | .resume k x => start (.resume k) x .empty

def feed (h : Pulse n Key) (f : Feed n Key) : Option (Jump n Key) := do
  let (op,tx) ← exchange (values n Key) (pulse h) (kind f) (observe h) (input f)
  guard (Command.book.ord (Control.feedTable (pulse h) (kind f)) = Command.book.ord op)
  pure tx.install

def continueWith (h : Pulse n Key) : Option (Feed n Key) → Option (Jump n Key)
  | some f => feed h f
  | none => match h with
    | .step s => some (.ready s)
    | _ => none

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls
