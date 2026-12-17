import Yulang.WindowByteCapture

/-!
# Running code with private and shared arrays

`tick` and `feed` work directly on physical data, including when the
argument to a closure itself contains one or more resumptions. All
recursive invocations reuse the prepared global environment. The
interpreter never reconstructs a term, a list of cells or a seam.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Directed (Occurrence Capturable raw)
open Image (Word tag truth)
open Byte (Addr PC Op Entry)

variable {n : Nat} {Key : Type}

def reply (k : Saved n Key) (v : Item n Key) (s : Stack n Key := .empty) :
    State n Key := ⟨.value v,s.restore k⟩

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
  | .boundary b x => .frame (.eval x env) (.boundary b)
  | .handler k x r a => .frame (.eval x env) (.handle k r a env)

def handles (ids : List Nat) : List (Work n Key) :=
  ids.map fun i => .value (.external (Image.address i))

structure Runtime (n : Nat) (Key : Type) where
  table : Bytecode.Runtime n Key
  globals : List (Work n Key)
  installed : globals = handles (List.range table.lib.size)

def prepare (R : Bytecode.Runtime n Key) : Runtime n Key :=
  ⟨R,handles (List.range R.lib.size),rfl⟩

variable (R : Runtime n Key)

def invoke (h : Word) (x : Work n Key) : Work n Key :=
  match Bytecode.target R.table h with
  | some body => .code body (x :: R.globals)
  | none => .stuck

def call : Item n Key → Work n Key → Work n Key
  | .closure body env, x => .eval body (x :: env)
  | .resume k, x => .frame x (.resume k)
  | .external h, x => invoke R h x
  | .abort, x => .frame x .abort
  | _, _ => .stuck

def accept (outer : Stack n Key) :
    Cell n Key → Item n Key → State n Key
  | .group tail env, v => ⟨.code tail (.value v :: env), outer⟩
  | .apply arg, v => ⟨call R v arg, outer⟩
  | .letE body env, v => ⟨.eval body (.value v :: env), outer⟩
  | .branch yes no, .leaf d => ⟨if truth d then yes else no, outer⟩
  | .left y, v => ⟨y, push outer (.right v)⟩
  | .right x, v => ⟨.value (.pair x v), outer⟩
  | .fst, .pair x _ => ⟨.value x, outer⟩
  | .snd, .pair _ y => ⟨.value y, outer⟩
  | .first i tail, v => ⟨tail, push outer (.rest i v)⟩
  | .rest i v, tail => ⟨.value (.record i v tail), outer⟩
  | .field i, v => ⟨((v.lookup i).map Work.value).getD .stuck, outer⟩
  | .variant i, v => ⟨.value (.variant i v), outer⟩
  | .emit i, v => ⟨.ask (raw i) v [], outer⟩
  | .boundary _, v => ⟨.value v,outer⟩
  | .handle _ ret _ env, v => ⟨.eval ret (.value v :: env),outer⟩
  | .resume k, v => reply k v outer
  | .abort, .leaf a => ⟨.abort a, outer⟩
  | _, _ => ⟨.stuck, outer⟩

def complete (v : Item n Key) (s : Stack n Key) : Pulse n Key :=
  match s.pop with
  | none => .done v
  | some (f,t) => .step (accept R t f v)

section
variable [DecidableEq Key]

def focus : Work n Key → Stack n Key → Pulse n Key
  | .value v, s => complete R v s
  | .ask m d k, s => dispatch m d k s
  | .eval e env, s => .step ⟨enter env e.fetch, s⟩
  | .code p env, s =>
    match p.fetch with
    | .finish e => .step ⟨.eval e env, s⟩
    | .group rhs tail => .step ⟨.fix rhs env, push s (.group tail env)⟩
  | .fix e env, s => .step ⟨.eval e (.fix e env :: env), s⟩
  | .frame y p, s => focus y (push s p)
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
  | .done v, .callResult x => some ⟨call R v x, .empty⟩
  | .request _ d _, .callPayload x => some ⟨call R d x, .empty⟩
  | .request _ _ k, .callResume x => some ⟨call R (.resume k) x, .empty⟩
  | _, _ => none

end

variable {s : Stack n Key} {v : Item n Key} {k : Saved n Key} {x : Work n Key}

theorem reply_valid (vk : SavedValid k) (vv : v.Valid) (vs : StackValid s) :
    (reply k v s).Valid := ⟨.value vv,vs.restore vk⟩

theorem Item.lookup_valid {v : Item n Key} (i : Nat) (h : v.Valid) :
    (((v.lookup i).map Work.value).getD .stuck).Valid := by
  cases h with
  | record a b =>
    simp only [lookup]; split
    · exact .value a
    · exact lookup_valid i b
  | _ => exact .stuck

theorem enter_valid (e : Op n Key Word (Addr n Key Word)) {env : List (Work n Key)}
    (h : EnvValid env) : (enter env e).Valid := by
  cases e with
  | var i => exact h.get i
  | lit => exact .value .leaf
  | lam => exact .value (.closure h)
  | emptyRecord => exact .value .emptyRecord
  | _ => simp only [enter]; apply Work.Valid.frame (.eval h)
         constructor <;> first | exact h | exact Work.Valid.eval h

theorem Runtime.globals_valid : EnvValid R.globals := by
  rw [R.installed]
  intro x mem
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp mem
  exact .value .external

theorem call_valid (a : v.Valid) (b : x.Valid) : (call R v x).Valid := by
  cases a with
  | closure h => exact .eval (EnvValid.cons b h)
  | resume h => exact .frame b (.resume h)
  | external =>
    rw [call,invoke]; split
    · exact .code (EnvValid.cons b R.globals_valid)
    · exact .stuck
  | abort => exact .frame b .abort
  | _ => exact .stuck

theorem accept_valid {f : Cell n Key} (vs : StackValid s)
    (vf : f.Valid) (vv : v.Valid) : (accept R s f v).Valid := by
  cases vf with
  | group h => exact ⟨.code (EnvValid.cons (.value vv) h),vs⟩
  | apply h => exact ⟨call_valid R vv h,vs⟩
  | letE h | handle h => exact ⟨.eval (EnvValid.cons (.value vv) h),vs⟩
  | branch a b =>
    cases vv <;> try exact ⟨.stuck,vs⟩
    rw [accept]; split
    · exact ⟨a,vs⟩
    · exact ⟨b,vs⟩
  | left h => exact ⟨h,vs.push (.right vv)⟩
  | right h => exact ⟨.value (.pair h vv),vs⟩
  | fst | snd =>
    cases vv <;> first | exact ⟨.stuck,vs⟩ | exact ⟨.value (by assumption),vs⟩
  | first h => exact ⟨h,vs.push (.rest vv)⟩
  | rest h => exact ⟨.value (.record h vv),vs⟩
  | field => exact ⟨Item.lookup_valid _ vv,vs⟩
  | variant => exact ⟨.value (.variant vv),vs⟩
  | emit => exact ⟨.ask vv .nil,vs⟩
  | boundary => exact ⟨.value vv,vs⟩
  | resume h => exact reply_valid h vv vs
  | abort =>
    cases vv <;> first | exact ⟨.stuck,vs⟩ | exact ⟨.abort,vs⟩

def FeedValid : Feed n Key → Prop
  | .answer v => v.Valid
  | .callResult x | .callPayload x | .callResume x => x.Valid

def decode : Feed n Key → Windows.Input n Key Word
  | .answer v => .answer v.read
  | .callResult x => .callResult x.read
  | .callPayload x => .callPayload x.read
  | .callResume x => .callResume x.read

theorem feed_valid {p : Pulse n Key} {f : Feed n Key} {t : State n Key}
    (vp : p.Valid) (vf : FeedValid f) (hit : feed R p f = some t) : t.Valid := by
  cases p <;> cases f <;> simp only [feed,Option.some.injEq,reduceCtorEq] at hit <;>
    try contradiction
  all_goals subst t
  · exact ⟨call_valid R vp vf,.empty⟩
  · exact reply_valid vp.2 vf .empty
  · exact ⟨call_valid R vp.1 vf,.empty⟩
  · exact ⟨call_valid R (.resume vp.2) vf,.empty⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
