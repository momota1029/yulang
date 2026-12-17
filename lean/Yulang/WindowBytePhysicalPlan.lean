import Yulang.WindowByteFetch

/-!
# First-order demands for the physical machine

Planning has no runtime table argument. The only library lookup is a
pending invocation with a nonnegative slot. Its response may still be a
miss. Dispatch cuts the actual array stack without issuing a code demand.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace

open Image (Word truth)
open Directed (raw)
open Control (Demand Location Group)

variable {n : Nat} {Key : Type}

inductive Jump (n : Nat) (Key : Type) where
  | ready (s : State n Key)
  | invoke (i : Nat) (arg : Work n Key) (outer : Stack n Key)

def Jump.need : Jump n Key → Demand n Key
  | .ready _ => .idle
  | .invoke i .. => .library i

def Jump.finish (globals : Env n Key) :
    (t : Jump n Key) → t.need.Response → State n Key
  | .ready s, _ => s
  | .invoke _ x outer, target =>
    match target with
    | some body => ⟨.code body (x :: globals),outer⟩
    | none => ⟨.stuck,outer⟩

def Jump.run (R : Runtime n Key) (t : Jump n Key) :=
  t.finish R.globals (t.need.read R.table)

def invoke : Item n Key → Work n Key → Stack n Key → Jump n Key
  | .closure a env, x, s => .ready ⟨.eval a (x :: env),s⟩
  | .resume k, x, s => .ready ⟨.frame x (.resume k),s⟩
  | .external (.int (.ofNat i)), x, s => .invoke i x s
  | .abort, x, s => .ready ⟨.frame x .abort,s⟩
  | _, _, s => .ready ⟨.stuck,s⟩

def accept (outer : Stack n Key) : Cell n Key → Item n Key → Jump n Key
  | .group tail env, v => .ready ⟨.code tail (.value v :: env), outer⟩
  | .apply arg, v => invoke v arg outer
  | .letE body env, v => .ready ⟨.eval body (.value v :: env), outer⟩
  | .branch yes no, .leaf d => .ready ⟨if truth d then yes else no, outer⟩
  | .left y, v => .ready ⟨y, push outer (.right v)⟩
  | .right x, v => .ready ⟨.value (.pair x v), outer⟩
  | .fst, .pair x _ => .ready ⟨.value x, outer⟩
  | .snd, .pair _ y => .ready ⟨.value y, outer⟩
  | .first i tail, v => .ready ⟨tail, push outer (.rest i v)⟩
  | .rest i v, tail => .ready ⟨.value (.record i v tail), outer⟩
  | .field i, v => .ready ⟨((v.lookup i).map Work.value).getD .stuck, outer⟩
  | .variant i, v => .ready ⟨.value (.variant i v), outer⟩
  | .emit i, v => .ready ⟨.ask (raw i) v [], outer⟩
  | .boundary _, v => .ready ⟨.value v,outer⟩
  | .handle _ ret _ env, v => .ready ⟨.eval ret (.value v :: env),outer⟩
  | .resume k, v => .ready (reply k v outer)
  | .abort, .leaf a => .ready ⟨.abort a, outer⟩
  | _, _ => .ready ⟨.stuck, outer⟩

inductive Plan (n : Nat) (Key : Type) where
  | ready (p : Pulse n Key)
  | jump (j : Jump n Key)
  | term (a : Location n Key) (env : Env n Key) (s : Stack n Key)
  | code (p : Group n Key) (env : Env n Key) (s : Stack n Key)

def Plan.need : Plan n Key → Demand n Key
  | .ready _ => .idle
  | .jump j => j.need
  | .term a .. => .term a
  | .code p .. => .code p

def Plan.finish (globals : Env n Key) :
    (p : Plan n Key) → p.need.Response → Pulse n Key
  | .ready h, _ => h
  | .jump j, op => .step (j.finish globals op)
  | .term _ env s, op => .step ⟨enter env op,s⟩
  | .code _ env s, e =>
    match e with
    | .finish a => .step ⟨.eval a env,s⟩
    | .group a p => .step ⟨.fix a env,push s (.group p env)⟩

def Plan.run (R : Runtime n Key) (p : Plan n Key) :=
  p.finish R.globals (p.need.read R.table)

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

variable (R : Runtime n Key)

theorem invoke_eq (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    (invoke v x s).run R = ⟨call R v x,s⟩ := by
  cases v with
  | external w =>
    cases w with
    | int i =>
      cases i with
      | ofNat i =>
        simp only [invoke,Jump.run,Jump.finish,Jump.need,Demand.read,call,
          Physical.invoke,target]
        cases R.table.lib[i]? <;> rfl
      | negSucc => rfl
    | _ => rfl
  | _ => rfl

theorem accept_eq (s : Stack n Key) (p : Cell n Key) (v : Item n Key) :
    (accept s p v).run R = Physical.accept R s p v := by
  cases p with
  | apply x => exact invoke_eq R v x s
  | branch | fst | snd | abort => cases v <;> rfl
  | _ => rfl

theorem complete_eq (v : Item n Key) (s : Stack n Key) :
    (complete v s).run R = Physical.complete R v s := by
  unfold complete Physical.complete
  cases s.pop with
  | none => rfl
  | some a =>
    obtain ⟨f,t⟩ := a
    exact congrArg Pulse.step (accept_eq R t f v)

variable [DecidableEq Key]

def schedule : Work n Key → Stack n Key → Plan n Key
  | .value v, s => complete v s
  | .ask m d k, s => .ready (dispatch m d k s)
  | .eval a env, s => .term a env s
  | .code p env, s => .code p env s
  | .fix a env, s => .ready (.step ⟨.eval a (.fix a env :: env),s⟩)
  | .frame y f, s => schedule y (push s f)
  | .stuck, _ => .ready .error
  | .abort a, _ => .ready (if Image.tag a = .str then .abort a else .error)

theorem schedule_eq (x : Work n Key) (s : Stack n Key) :
    (schedule x s).run R = focus R x s := by
  cases x with
  | value v => rw [schedule,focus,complete_eq]
  | frame x f => rw [schedule,focus,schedule_eq x]
  | code p env =>
    simp only [schedule,Plan.run,Plan.finish,Plan.need,Demand.read,focus]
    cases p.fetch <;> rfl
  | _ => rw [schedule,focus]; rfl

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace
