import Yulang.WindowBytePhysicalReplay

/-!
# Install frames directly on the active stack

The new machine does not construct a pending frame job. Decode has the
stack and can push or open a delimiter immediately. Resume and abort
also push their return cell before evaluating the argument. These are
all the creation points, including exchanges outside the normal loop.

The input universe of the original theorem is larger than the loadable
jobs. In particular, a caller can supply a closure with arbitrary frame
jobs in its environment. Only the compatibility entry point exposes
such jobs. The fast entry point skips even this operation.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open Image (Word truth)
open Directed (raw)
open Byte (Addr Op)
open Trace (Jump Plan)

variable {n : Nat} {Key : Type}

/-- Proof view, also used by the compatibility entry point. The top
of an imported job can contain arbitrarily many pending cells. -/
def expose : Work n Key → Stack n Key → State n Key
  | .frame y f, s => expose y (push s f)
  | x, s => ⟨x,s⟩

def normalize (s : State n Key) := expose s.focus s.stack

def pulse : Pulse n Key → Pulse n Key
  | .step s => .step (normalize s)
  | h => h

theorem expose_read (x : Work n Key) (s : Stack n Key) :
    (expose x s).read = (State.mk x s).read := by
  cases x with
  | frame x f =>
    rw [expose,expose_read x]
    simp only [State.read,push_eq,List.map_append,List.map_singleton,attach_one,Work.read]
  | _ => rfl

theorem normalize_read (s : State n Key) : (normalize s).read = s.read :=
  expose_read _ _

theorem pulse_read (h : Pulse n Key) : (pulse h).read = h.read := by
  cases h <;> simp only [pulse,Pulse.read,normalize_read]

theorem expose_valid {x : Work n Key} {s : Stack n Key}
    (vx : x.Valid) (vs : StackValid s) : (expose x s).Valid := by
  cases vx with
  | @frame a b y f => rw [expose]; exact expose_valid (x := a) y (vs.push f)
  | _ => exact ⟨by constructor <;> assumption,vs⟩

theorem normalized (x : Work n Key) (s : Stack n Key) :
    normalize (expose x s) = expose x s := by
  cases x with
  | frame y f => exact normalized y (push s f)
  | _ => rfl

theorem pulse_inspect (h : Pulse n Key) : Trace.inspect (pulse h) = Trace.inspect h := by
  cases h <;> rfl

/-- Eager decode. All ordinary cells advance the private top. Only a
boundary or a handler starts a new window. -/
def enter (env : Env n Key) (s : Stack n Key) :
    Op n Key Word (Addr n Key Word) → State n Key
  | .var i => ⟨env[i]?.getD .stuck,s⟩
  | .lit a => ⟨.value (.leaf a),s⟩
  | .lam e => ⟨.value (.closure e env),s⟩
  | .app f x => ⟨.eval f env,s.push (.apply (.eval x env))⟩
  | .letE x y => ⟨.eval x env,s.push (.letE y env)⟩
  | .branch c x y => ⟨.eval c env,s.push (.branch (.eval x env) (.eval y env))⟩
  | .pair x y => ⟨.eval x env,s.push (.left (.eval y env))⟩
  | .fst x => ⟨.eval x env,s.push .fst⟩
  | .snd x => ⟨.eval x env,s.push .snd⟩
  | .emptyRecord => ⟨.value .emptyRecord,s⟩
  | .record i x r => ⟨.eval x env,s.push (.first i (.eval r env))⟩
  | .field i x => ⟨.eval x env,s.push (.field i)⟩
  | .variant i x => ⟨.eval x env,s.push (.variant i)⟩
  | .request k x => ⟨.eval x env,s.push (.emit k)⟩
  | .boundary b x => ⟨.eval x env,s.delimiter (.boundary b)⟩
  | .handler k x r a => ⟨.eval x env,s.delimiter (.handle k r a env)⟩

theorem enter_eq (env : Env n Key) (s : Stack n Key) (op : Op n Key Word (Addr n Key Word)) :
    normalize (enter env s op) = normalize ⟨Physical.enter env op,s⟩ := by
  cases op <;> rfl

def invoke : Item n Key → Work n Key → Stack n Key → Jump n Key
  | .closure a env, x, s => .ready ⟨.eval a (x :: env),s⟩
  | .resume k, x, s => .ready ⟨x,s.push (.resume k)⟩
  | .external (.int (.ofNat i)), x, s => .invoke i x s
  | .abort, x, s => .ready ⟨x,s.push .abort⟩
  | _, _, s => .ready ⟨.stuck,s⟩

def accept (outer : Stack n Key) : Cell n Key → Item n Key → Jump n Key
  | .group tail env, v => .ready ⟨.code tail (.value v :: env), outer⟩
  | .apply arg, v => invoke v arg outer
  | .letE body env, v => .ready ⟨.eval body (.value v :: env), outer⟩
  | .branch yes no, .leaf d => .ready ⟨if truth d then yes else no, outer⟩
  | .left y, v => .ready ⟨y, outer.push (.right v)⟩
  | .right x, v => .ready ⟨.value (.pair x v), outer⟩
  | .fst, .pair x _ => .ready ⟨.value x, outer⟩
  | .snd, .pair _ y => .ready ⟨.value y, outer⟩
  | .first i tail, v => .ready ⟨tail, outer.push (.rest i v)⟩
  | .rest i v, tail => .ready ⟨.value (.record i v tail), outer⟩
  | .field i, v => .ready ⟨((v.lookup i).map Work.value).getD .stuck, outer⟩
  | .variant i, v => .ready ⟨.value (.variant i v), outer⟩
  | .emit i, v => .ready ⟨.ask (raw i) v [], outer⟩
  | .boundary _, v => .ready ⟨.value v,outer⟩
  | .handle _ ret _ env, v => .ready ⟨.eval ret (.value v :: env),outer⟩
  | .resume k, v => .ready (reply k v outer)
  | .abort, .leaf a => .ready ⟨.abort a, outer⟩
  | _, _ => .ready ⟨.stuck, outer⟩

def finish (globals : Env n Key) :
    (p : Plan n Key) → p.need.Response → Pulse n Key
  | .ready h, _ => h
  | .jump j, op => .step (j.finish globals op)
  | .term _ env s, op => .step (enter env s op)
  | .code _ env s, e =>
    match e with
    | .finish a => .step ⟨.eval a env,s⟩
    | .group a p => .step ⟨.fix a env,s.push (.group p env)⟩

/-- `none` continues a suspended computation. Failed exchanges have no
result state and make no memory request. -/
def respond (h : Pulse n Key) (input : Option (Feed n Key)) : Option (Jump n Key) :=
  match h,input with
  | .step s, none => some (.ready s)
  | .request _ _ k, some (.answer v) => some (.ready (reply k v))
  | .done v, some (.callResult x) => some (invoke v x .empty)
  | .request _ d _, some (.callPayload x) => some (invoke d x .empty)
  | .request _ _ k, some (.callResume x) => some (invoke (.resume k) x .empty)
  | _, _ => none

def complete (v : Item n Key) (s : Stack n Key) : Plan n Key :=
  match s.pop with
  | none => .ready (.done v)
  | some (f,t) => .jump (accept t f v)


def jump : Jump n Key → Jump n Key
  | .ready s => .ready (normalize s)
  | .invoke i x s => .invoke i x s

theorem jump_need (j : Jump n Key) : (jump j).need = j.need := by
  cases j <;> rfl

theorem invoke_eq (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    jump (invoke v x s) = jump (Trace.invoke v x s) := by
  cases v with
  | external w => cases w with
    | int i => cases i <;> rfl
    | _ => rfl
  | _ => rfl

theorem accept_eq (outer : Stack n Key) (p : Cell n Key) (v : Item n Key) :
    jump (accept outer p v) = jump (Trace.accept outer p v) := by
  cases p with
  | apply x => exact invoke_eq v x outer
  | branch | fst | snd | abort => cases v <;> rfl
  | _ => rfl

def plan : Plan n Key → Plan n Key
  | .jump j => .jump (jump j)
  | t => t

theorem plan_need (p : Plan n Key) : (plan p).need = p.need := by
  cases p with
  | jump j => exact jump_need j
  | _ => rfl

theorem complete_eq (v : Item n Key) (s : Stack n Key) :
    plan (complete v s) = plan (Trace.complete v s) := by
  unfold complete Trace.complete
  cases s.pop with
  | none => rfl
  | some a =>
    obtain ⟨f,t⟩ := a
    exact congrArg Plan.jump (accept_eq t f v)

theorem respond_eq (h : Pulse n Key) (f : Option (Feed n Key)) :
    (respond h f).map jump = (Trace.respond (pulse h) f).map jump := by
  cases f with
  | none =>
    cases h <;> try rfl
    next s => exact congrArg (some ∘ Jump.ready) (normalized s.focus s.stack).symm
  | some f =>
    cases h <;> cases f <;> first | rfl | exact congrArg some (invoke_eq _ _ _)

variable (R : Runtime n Key)

def execute (p : Plan n Key) := finish R.globals p (p.need.read R.table)

theorem jump_run (j : Jump n Key) :
    normalize ((jump j).run R) = normalize (j.run R) := by
  cases j with
  | ready s => exact normalized _ _
  | invoke => rfl

theorem plan_run (p : Plan n Key) :
    pulse ((plan p).run R) = pulse (p.run R) := by
  cases p with
  | jump j => exact congrArg Pulse.step (jump_run R j)
  | _ => rfl

theorem execute_eq (p : Plan n Key) :
    pulse (execute R p) = pulse (p.run R) := by
  cases p with
  | term a env s => exact congrArg Pulse.step (enter_eq env s a.fetch)
  | code p env s =>
    simp only [execute,finish,Plan.run,Plan.finish,Plan.need,Control.Demand.read]
    cases p.fetch <;> rfl
  | _ => rfl

def advance (h : Pulse n Key) (f : Option (Feed n Key)) :=
  (respond h f).map (Jump.run R)

def exchangeCost (h : Pulse n Key) (f : Option (Feed n Key)) :=
  ((respond h f).map fun j => j.need.count).getD 0

theorem advance_eq {h k : Pulse n Key} (eq : pulse h = pulse k)
    (f : Option (Feed n Key)) :
    (advance R h f).map normalize = (Trace.advance R k f).map normalize := by
  have same : (respond h f).map jump = (Trace.respond k f).map jump := by
    rw [respond_eq,eq]
    cases f with
    | none =>
      cases k <;> try rfl
      next s => exact congrArg (some ∘ Jump.ready) (normalized s.focus s.stack)
    | some f => cases k <;> cases f <;> rfl
  simpa only [advance,Trace.advance,Option.map_map,Function.comp_def,jump_run] using
    congrArg (fun x => x.map (fun j : Jump n Key => normalize (j.run R))) same

theorem exchange_eq {h k : Pulse n Key} (eq : pulse h = pulse k)
    (f : Option (Feed n Key)) : exchangeCost h f = Trace.exchangeCost k f := by
  have same : ((respond h f).map fun j => j.need.count) =
      ((Trace.respond (pulse h) f).map fun j => j.need.count) := by
    simpa only [Option.map_map,Function.comp_def,jump_need] using
      congrArg (fun x => x.map (fun j : Jump n Key => j.need.count)) (respond_eq h f)
  rw [exchangeCost,Trace.exchangeCost,same,eq]
  cases k <;> cases f <;> rfl

variable [DecidableEq Key]

/-- Nonrecursive control. The frame case is unreachable on direct jobs
and can be removed along with the corresponding Work variant. -/
def node : Work n Key → Stack n Key → Plan n Key
  | .value v, s => complete v s
  | .ask m d k, s => .ready (dispatch m d k s)
  | .eval a env, s => .term a env s
  | .code p env, s => .code p env s
  | .fix a env, s => .ready (.step ⟨.eval a (.fix a env :: env),s⟩)
  | .stuck, _ | .frame .., _ => .ready .error
  | .abort a, _ => .ready (if Image.tag a = .str then .abort a else .error)

def direct (s : State n Key) := node s.focus s.stack

def schedule (s : State n Key) := direct (normalize s)

theorem expose_plan (x : Work n Key) (s : Stack n Key) :
    plan (direct (expose x s)) = plan (Trace.schedule x s) := by
  cases x with
  | frame y f => rw [expose,Trace.schedule]; exact expose_plan y (push s f)
  | value v => exact complete_eq v s
  | _ => rfl

theorem schedule_eq {s t : State n Key} (rep : normalize s = normalize t) :
    plan (schedule s) = plan (Trace.schedule t.focus t.stack) := by
  rw [schedule,rep]
  exact expose_plan t.focus t.stack

theorem tick_eq {s t : State n Key} (rep : normalize s = normalize t) :
    pulse (execute R (schedule s)) = pulse ((Trace.schedule t.focus t.stack).run R) ∧
    (schedule s).need = (Trace.schedule t.focus t.stack).need := by
  constructor
  · rw [execute_eq,← plan_run, schedule_eq rep,plan_run]
  · rw [← plan_need,schedule_eq rep,plan_need]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
