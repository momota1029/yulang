import Yulang.WindowByteData

/-!
# The instruction interpreter

One pulse inspects at most one code location. Focusing peels ordinary
frames and delimiters without touching their code. A closure application
moves an address into the next state and an external call enters through
the prepared code table. A shallow handler stores the skipped segments
without reading the bodies of unrelated handlers. No transition expands
an instruction into a source tree.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode

open Directed (Occurrence Capturable raw)
open Image (Word tag truth)
open Byte (Addr PC Op Entry)

variable {n : Nat} {Key : Type}

def push (frame : Plain n Key) : Stack n Key → Stack n Key
  | [] => [.block [frame] .seam]
  | .block ps wall :: rest => .block (frame :: ps) wall :: rest

def restore (k outer : Stack n Key) : Stack n Key := k.reverseAux outer

def reply (k : Stack n Key) (x : Item n Key) (outer : Stack n Key := []) :
    State n Key := ⟨.value x, restore k outer⟩

def inside (ps : List (Plain n Key)) (k : Stack n Key) : Stack n Key :=
  match ps with
  | [] => k
  | _ :: _ => .block ps .seam :: k

inductive Selection (n : Nat) (Key : Type) where
  | escape (m : Occurrence n Key) (k : Stack n Key)
  | caught (k : Stack n Key) (arm : Addr n Key Word)
      (env : List (Work n Key)) (outer : Stack n Key)

def Selection.act (d : Item n Key) : Selection n Key → Pulse n Key
  | .escape m k => .request m d k
  | .caught k arm env outer => .step ⟨.eval arm (.value d :: .value (.resume k) :: env),outer⟩

variable [DecidableEq Key] in
def dispatch (m : Occurrence n Key) (k : Stack n Key) :
    Stack n Key → Selection n Key
  | [] => .escape m k
  | g@(.block _ .seam) :: rest => dispatch m (g :: k) rest
  | g@(.block _ (.boundary b)) :: rest => dispatch (b.transform m) (g :: k) rest
  | g@(.block ps (.handle key _ arm env)) :: rest =>
    if Capturable [key] m then .caught (inside ps k) arm env rest
    else dispatch m (g :: k) rest

def Item.lookup (label : Nat) : Item n Key → Option (Item n Key)
  | .record i x tail => if label = i then some x else tail.lookup label
  | _ => none

def enter (env : List (Work n Key)) : Op n Key Word (Addr n Key Word) → Work n Key
  | .var i => env[i]?.getD .stuck
  | .lit a => .value (.leaf a)
  | .lam e => .value (.closure e env)
  | .app f x => .frame (.eval f env) (.apply (.eval x env))
  | .letE x y => .frame (.eval x env) (.letE y env)
  | .branch c x y => .frame (.eval c env) (.branch (.eval x env) (.eval y env))
  | .pair x y => .frame (.eval x env) (.left (.eval y env))
  | .fst x => .frame (.eval x env) .fst
  | .snd x => .frame (.eval x env) .snd
  | .emptyRecord => .value .emptyRecord
  | .record i x r => .frame (.eval x env) (.first i (.eval r env))
  | .field i x => .frame (.eval x env) (.field i)
  | .variant i x => .frame (.eval x env) (.variant i)
  | .request k x => .frame (.eval x env) (.emit k)
  | .boundary b x => .seal (.eval x env) (.boundary b)
  | .handler k x r a => .seal (.eval x env) (.handle k r a env)

variable (R : Runtime n Key)

def target : Word → Option (PC n Key Word)
  | .int (.ofNat i) => R.lib[i]?
  | _ => none

def invoke (h : Word) (x : Work n Key) : Work n Key :=
  match target R h with
  | some body => .code body (x :: R.globals)
  | none => .stuck

def call : Item n Key → Work n Key → Work n Key
  | .closure body env, x => .eval body (x :: env)
  | .resume k, x => .frame x (.resume k)
  | .external h, x => invoke R h x
  | .abort, x => .frame x .abort
  | _, _ => .stuck

def accept (outer : Stack n Key) :
    Plain n Key → Item n Key → State n Key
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

def complete (v : Item n Key) : Stack n Key → Pulse n Key
  | [] => .done v
  | .block [] .seam :: rest => complete v rest
  | .block [] (.boundary _) :: rest => .step ⟨.value v, rest⟩
  | .block [] (.handle _ ret _ env) :: rest => .step ⟨.eval ret (.value v :: env), rest⟩
  | .block (p :: ps) h :: rest => .step (accept R (.block ps h :: rest) p v)

variable [DecidableEq Key]

def focus : Work n Key → Stack n Key → Pulse n Key
  | .value v, s => complete R v s
  | .ask m d k, s => (dispatch m k s).act d
  | .eval e env, s => .step ⟨enter env e.fetch, s⟩
  | .code p env, s =>
    match p.fetch with
    | .finish e => .step ⟨.eval e env, s⟩
    | .group rhs tail => .step ⟨.fix rhs env, push (.group tail env) s⟩
  | .fix e env, s => .step ⟨.eval e (.fix e env :: env), s⟩
  | .frame y p, s => focus y (push p s)
  | .seal y h, s => focus y (.block [] h :: s)
  | .stuck, _ => .error
  | .abort a, _ => if tag a = .str then .abort a else .error

def tick (s : State n Key) := focus R s.focus s.stack

def drive : Nat → State n Key → Pulse n Key
  | 0, s => tick R s
  | extra + 1, s =>
    match tick R s with
    | .step t => drive extra t
    | observation => observation

def feed : Pulse n Key → Feed n Key → Option (State n Key)
  | .request _ _ k, .answer v => some (reply k v)
  | .done v, .callResult x => some ⟨call R v x, []⟩
  | .request _ d _, .callPayload x => some ⟨call R d x, []⟩
  | .request _ _ k, .callResume x => some ⟨call R (.resume k) x, []⟩
  | _, _ => none

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode
