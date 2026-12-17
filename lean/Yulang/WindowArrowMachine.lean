import Yulang.WindowArrow

/-!
# One pulse of the segmented machine

Only a boundary, a handler or a return seam closes a segment. A request
examines these descriptors without folding over the ordinary frames.
A shallow resumption retains the interior of the matching segment but
never the handler itself. Applying it copies the spine of descriptors,
without traversing their lists of ordinary frames.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows

open Directed (Occurrence Capturable raw)

variable {n : Nat} {Key Atom : Type}

structure State (n : Nat) (Key Atom : Type) where
  focus : Work n Key Atom
  stack : Stack n Key Atom

inductive Pulse (n : Nat) (Key Atom : Type) where
  | done (x : Item n Key Atom)
  | request (m : Occurrence n Key) (d : Item n Key Atom) (k : Stack n Key Atom)
  | step (s : State n Key Atom)
  | error
  | abort (diagnostic : Atom)

def start (j : Job n Key Atom) : State n Key Atom := ⟨load j, []⟩

def restore (k outer : Stack n Key Atom) : Stack n Key Atom := k.reverseAux outer

def reply (k : Stack n Key Atom) (x : Item n Key Atom) (outer : Stack n Key Atom := []) :
    State n Key Atom := ⟨.value x, restore k outer⟩

def inside (ps : List (Plain n Key Atom)) (k : Stack n Key Atom) : Stack n Key Atom :=
  match ps with
  | [] => k
  | _ :: _ => .block ps .seam :: k

inductive Selection (n : Nat) (Key Atom : Type) where
  | escape (m : Occurrence n Key) (k : Stack n Key Atom)
  | caught (k : Stack n Key Atom) (arm : Term n Key Atom)
      (env : List (Work n Key Atom)) (outer : Stack n Key Atom)

def Selection.act (d : Item n Key Atom) : Selection n Key Atom → Pulse n Key Atom
  | .escape m k => .request m d k
  | .caught k arm env outer => .step ⟨.eval arm (.value d :: .value (.resume k) :: env),outer⟩

variable [DecidableEq Key] in
def dispatch (m : Occurrence n Key) (k : Stack n Key Atom) :
    Stack n Key Atom → Selection n Key Atom
  | [] => .escape m k
  | g@(.block _ .seam) :: rest => dispatch m (g :: k) rest
  | g@(.block _ (.boundary b)) :: rest => dispatch (b.transform m) (g :: k) rest
  | g@(.block ps (.handle key _ arm env)) :: rest =>
    if Capturable [key] m then .caught (inside ps k) arm env rest
    else dispatch m (g :: k) rest

def Item.lookup (label : Nat) : Item n Key Atom → Option (Item n Key Atom)
  | .record i x tail => if label = i then some x else tail.lookup label
  | _ => none

variable (M : Machine n Key Atom)

/-- External code can inspect even the concrete structure of a Job.
Export the exact original representation at that boundary. -/
def call : Item n Key Atom → Work n Key Atom → Work n Key Atom
  | .closure body env, x => .eval body (x :: env)
  | .resume k, x => .frame x (.resume k)
  | .external h, x => load (M.invoke h x.read)
  | .abort, x => .frame x .abort
  | _, _ => .stuck

def accept (outer : Stack n Key Atom) :
    Plain n Key Atom → Item n Key Atom → State n Key Atom
  | .group tail env, v => ⟨.code tail (.value v :: env), outer⟩
  | .apply arg, v => ⟨call M v arg, outer⟩
  | .letE body env, v => ⟨.eval body (.value v :: env), outer⟩
  | .branch yes no, .leaf d => ⟨if M.truth d then yes else no, outer⟩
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

def complete (v : Item n Key Atom) : Stack n Key Atom → Pulse n Key Atom
  | [] => .done v
  | .block [] .seam :: rest => complete v rest
  | .block [] (.boundary _) :: rest => .step ⟨.value v, rest⟩
  | .block [] (.handle _ ret _ env) :: rest => .step ⟨.eval ret (.value v :: env), rest⟩
  | .block (p :: ps) h :: rest => .step (accept M (.block ps h :: rest) p v)

def enter (env : List (Work n Key Atom)) : Term n Key Atom → Work n Key Atom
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

variable [DecidableEq Key]

def focus : Work n Key Atom → Stack n Key Atom → Pulse n Key Atom
  | .value v, s => complete M v s
  | .ask m d k, s => (dispatch m k s).act d
  | .eval e env, s => .step ⟨enter env e, s⟩
  | .code (.finish e) env, s => .step ⟨.eval e env, s⟩
  | .code (.group rhs tail) env, s => .step ⟨.fix rhs env, push (.group tail env) s⟩
  | .fix e env, s => .step ⟨.eval e (.fix e env :: env), s⟩
  | .frame y p, s => focus y (push p s)
  | .seal y h, s => focus y (.block [] h :: s)
  | .stuck, _ => .error
  | .abort a, _ => if M.tag a = .str then .abort a else .error

def tick (s : State n Key Atom) := focus M s.focus s.stack

omit [DecidableEq Key] in
theorem active_restore (k outer : Stack n Key Atom) :
    active (restore k outer) = active outer ++ saved k := by
  simp [active, saved, restore]

omit [DecidableEq Key] in
theorem saved_inside (ps : List (Plain n Key Atom)) (k : Stack n Key Atom) :
    saved (inside ps k) = (ps.map Plain.read).reverse ++ saved k := by
  cases ps <;> simp [inside, saved, Segment.read, Wall.read]

def Selection.continuation : Selection n Key Atom → Stack n Key Atom
  | .escape _ k | .caught k .. => k

/-- Number of segment heads consulted by dispatch, including the matching
one. A seam is counted too. No ordinary frame in a skipped block is visited. -/
def probes (m : Occurrence n Key) : Stack n Key Atom → Nat
  | [] => 0
  | .block _ .seam :: rest => probes m rest + 1
  | .block _ (.boundary b) :: rest => probes (b.transform m) rest + 1
  | .block _ (.handle key ..) :: rest =>
    if Capturable [key] m then 1 else probes m rest + 1

theorem dispatch_cost (m : Occurrence n Key) (k s : Stack n Key Atom) :
    probes m s ≤ s.length ∧
    (dispatch m k s).continuation.length ≤ k.length + probes m s ∧
    k.length + probes m s ≤ (dispatch m k s).continuation.length + 1 := by
  induction s generalizing k m with
  | nil => simp [probes, dispatch, Selection.continuation]
  | cons g s ih =>
    obtain ⟨ps,h⟩ := g
    cases h with
    | seam =>
      specialize ih m (.block ps .seam :: k)
      simp only [probes, dispatch, List.length_cons] at *
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih.2
    | boundary b =>
      specialize ih (b.transform m) (.block ps (.boundary b) :: k)
      simp only [probes, dispatch, List.length_cons] at *
      refine ⟨Nat.succ_le_succ ih.1, ?_⟩
      rw [← Nat.add_assoc, Nat.add_right_comm]
      exact ih.2
    | handle key ret arm env =>
      by_cases c : Capturable [key] m
      · cases ps <;> simp [probes, dispatch, c, Selection.continuation, inside]
      · specialize ih m (.block ps (.handle key ret arm env) :: k)
        simp only [probes, dispatch, List.length_cons, c, ite_false] at *
        refine ⟨Nat.succ_le_succ ih.1, ?_⟩
        rw [← Nat.add_assoc, Nat.add_right_comm]
        exact ih.2

end Yulang.UnifiedInference.ArrowPackets.Windows
