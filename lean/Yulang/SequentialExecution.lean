import Yulang.AdaptiveUnfolding

/-!
# Sequential execution of resolved recursive code

A machine state contains the original syntax, suspended arguments, and a
typed stack expressed by nested `chain` constructors. No state is a cut.
One transition evaluates one redex, returns a value, or presents a request.
An unfolding depth in a recursive reference is a label for the comparison
proof. The machine never tests a depth or consults an unfolding budget.
-/
namespace Yulang.UnifiedInference.SequentialExecution

open Directed OperationalTyping
open RecursiveExecution (Code)
open PartialEvaluation (Val Result thenDo continueWith done stop)

mutual
inductive Job (n : Nat) (Key Atom : Type) : Shape → Type where
  | value : Object n Key Atom s → Job n Key Atom s
  | ask : Occurrence n Key → Atom → (Atom → Job n Key Atom s) → Job n Key Atom s
  | eval (e : Expr n Key Atom Γ s) (env : ∀ {t}, Var Γ t → Job n Key Atom t) :
      Job n Key Atom s
  | fix (depth : Nat) (rhs : Expr n Key Atom (a :: Γ) a)
      (env : ∀ {t}, Var Γ t → Job n Key Atom t) : Job n Key Atom a
  | code (program : Code n Key Atom Γ s) (env : ∀ {t}, Var Γ t → Job n Key Atom t) :
      Job n Key Atom s
  | chain : Job n Key Atom a → Frame n Key Atom a b → Job n Key Atom b

inductive Object (n : Nat) (Key Atom : Type) : Shape → Type where
  | atom : Atom → Object n Key Atom .atom
  | pair : Object n Key Atom a → Object n Key Atom b → Object n Key Atom (.pair a b)
  | closure (body : Expr n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Job n Key Atom t) : Object n Key Atom (.arrow a b)
  | resume : (Atom → Job n Key Atom a) → Object n Key Atom (.arrow .atom a)

inductive Frame (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | apply : Job n Key Atom a → Frame n Key Atom (.arrow a b) b
  | left : Job n Key Atom b → Frame n Key Atom a (.pair a b)
  | right : Object n Key Atom a → Frame n Key Atom b (.pair a b)
  | fst : Frame n Key Atom (.pair a b) a
  | snd : Frame n Key Atom (.pair a b) b
  | letE (body : Expr n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Job n Key Atom t) : Frame n Key Atom a b
  | emit : Key → Frame n Key Atom .atom .atom
  | boundary : Boundary n Key → Frame n Key Atom a a
  | handle (key : Key) (ret : Expr n Key Atom (a :: Γ) b)
      (arm : Expr n Key Atom (.atom :: .arrow .atom a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Job n Key Atom t) : Frame n Key Atom a b
  | resume : (Atom → Job n Key Atom a) → Frame n Key Atom .atom a
  | group (tail : Code n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Job n Key Atom t) : Frame n Key Atom a b
end

variable {n : Nat} {Key Atom : Type} {Γ : List Shape} {a b c s : Shape}

abbrev Store (n : Nat) (Key Atom : Type) (Γ : List Shape) :=
  ∀ {t}, Var Γ t → Job n Key Atom t

def empty : Store n Key Atom [] := fun x => nomatch x

def extend (job : Job n Key Atom s) (env : Store n Key Atom Γ) : Store n Key Atom (s :: Γ) :=
  fun {_} i => match i with
    | .here => job
    | .there j => env j

def start (program : Code n Key Atom [] s) : Job n Key Atom s := .code program empty


def call : Object n Key Atom (.arrow a b) → Job n Key Atom a → Job n Key Atom b
  | .closure body env, arg => .eval body (extend arg env)
  | .resume f, arg => .chain arg (.resume f)

def accept : Frame n Key Atom a b → Object n Key Atom a → Job n Key Atom b
  | .apply arg, f => call f arg
  | .left r, l => .chain r (.right l)
  | .right l, r => .value (.pair l r)
  | .fst, .pair l _ => .value l
  | .snd, .pair _ r => .value r
  | .letE body env, v => .eval body (extend (.value v) env)
  | .emit key, .atom d => .ask (raw key) d (fun z => .value (.atom z))
  | .boundary _, v => .value v
  | .handle _ ret _ env, v => .eval ret (extend (.value v) env)
  | .resume f, .atom z => f z
  | .group tail env, v => .code tail (extend (.value v) env)

variable [DecidableEq Key]

/-- Only the matching frame disappears on capture. A forwarded request
keeps the skipped frame in each copy of its continuation. -/
def route (m : Occurrence n Key) (d : Atom) (f : Atom → Job n Key Atom a) :
    Frame n Key Atom a b → Job n Key Atom b
  | .boundary bd => .ask (bd.transform m) d (fun z => .chain (f z) (.boundary bd))
  | .handle key ret arm env =>
    if Capturable [key] m then
      .eval arm (extend (.value (.atom d)) (extend (.value (.resume f)) env))
    else .ask m d (fun z => .chain (f z) (.handle key ret arm env))
  | frame => .ask m d (fun z => .chain (f z) frame)

inductive Label where
  | ordinary
  | unfoldAt (depth : Nat)

def Label.required : Label → Nat
  | .ordinary => 0
  | .unfoldAt depth => depth + 1

inductive Head (n : Nat) (Key Atom : Type) (s : Shape) where
  | finished : Object n Key Atom s → Head n Key Atom s
  | request : Occurrence n Key → Atom → (Atom → Job n Key Atom s) → Head n Key Atom s
  | step : Label → Job n Key Atom s → Head n Key Atom s

def push (frame : Frame n Key Atom a b) : Head n Key Atom a → Head n Key Atom b
  | .finished v => .step .ordinary (accept frame v)
  | .request m d f => .step .ordinary (route m d f frame)
  | .step l j => .step l (.chain j frame)

def enter (env : Store n Key Atom Γ) : Expr n Key Atom Γ s → Job n Key Atom s
  | .var i => env i
  | .lit v => .value (.atom v)
  | .lam _ body => .value (.closure body env)
  | .app f arg => .chain (.eval f env) (.apply (.eval arg env))
  | .pair x y => .chain (.eval x env) (.left (.eval y env))
  | .fst x => .chain (.eval x env) .fst
  | .snd x => .chain (.eval x env) .snd
  | .letE x body => .chain (.eval x env) (.letE body env)
  | .request key x => .chain (.eval x env) (.emit key)
  | .boundary bd x => .chain (.eval x env) (.boundary bd)
  | .handler key _ x ret arm => .chain (.eval x env) (.handle key ret arm env)
  | .widen _ x => .eval x env

/-- Exactly one redex, including a lookup or a beta step. Descent through
an already installed stack finds the redex, without evaluating another one. -/
def next {s : Shape} : Job n Key Atom s → Head n Key Atom s
  | .value v => .finished v
  | .ask m d f => .request m d f
  | .eval e env => .step .ordinary (enter env e)
  | .fix depth rhs env =>
    .step (.unfoldAt depth) (.eval rhs (extend (.fix (depth + 1) rhs env) env))
  | .code (.finish e) env => .step .ordinary (.eval e env)
  | .code (.group rhs tail) env => .step .ordinary (.chain (.fix 0 rhs env) (.group tail env))
  | .chain j frame => push frame (next j)


/-! Interpret machine data in an unfolding of height k. The running
machine above is independent of this comparison. -/

mutual
def view (k : Nat) {s : Shape} : Job n Key Atom s → Result n Key Atom s
  | .value v => done (read k v)
  | .ask m d f => .request m d (fun z => view k (f z))
  | .eval e env => PartialEvaluation.run ⟨fun i => view k (env i)⟩ e
  | .fix depth rhs env =>
    RecursiveExecution.unroll ⟨fun i => view k (env i)⟩ rhs (k - depth)
  | .code code env => RecursiveExecution.run k ⟨fun i => view k (env i)⟩ code
  | .chain j frame => install k frame (view k j)

def read (k : Nat) {s : Shape} : Object n Key Atom s → Val n Key Atom s
  | .atom z => z
  | .pair x y => (read k x, read k y)
  | .closure e env => fun arg =>
    PartialEvaluation.run (Env.cons arg ⟨fun i => view k (env i)⟩) e
  | .resume f => fun arg => thenDo arg (fun z => view k (f z))

def install (k : Nat) {a b : Shape} : Frame n Key Atom a b →
    Result n Key Atom a → Result n Key Atom b
  | .apply arg, t => thenDo t (fun f => f (view k arg))
  | .left r, t => thenDo t fun x => thenDo (view k r) (fun y => done (x, y))
  | .right l, t => thenDo t (fun y => done (read k l, y))
  | .fst, t => thenDo t (fun p => done p.1)
  | .snd, t => thenDo t (fun p => done p.2)
  | .letE e env, t => thenDo t (fun v =>
      PartialEvaluation.run (Env.cons (done v) ⟨fun i => view k (env i)⟩) e)
  | .emit key, t => thenDo t (fun v => .request (raw key) v done)
  | .boundary bd, t => t.mapRequests bd.transform
  | .handle key ret arm env, t =>
    Computation.shallowHandle [key]
      (continueWith fun v =>
        PartialEvaluation.run (Env.cons (done v) ⟨fun i => view k (env i)⟩) ret)
      (fun _ d resume =>
        PartialEvaluation.run (Env.cons (s := .atom) (done d)
          (Env.cons (s := .arrow .atom _) (done (fun arg => thenDo arg resume))
            ⟨fun i => view k (env i)⟩)) arm) t
  | .resume f, t => thenDo t (fun z => view k (f z))
  | .group tail env, t => thenDo t (fun v =>
      RecursiveExecution.run k (Env.cons (done v) ⟨fun i => view k (env i)⟩) tail)
end


theorem view_start (k : Nat) (program : Code n Key Atom [] s) :
    view k (start program) = RecursiveExecution.run k Env.nil program := by
  rw [start, view]
  have h : (⟨fun i => view k (empty i)⟩ : Env (Result n Key Atom) []) = Env.nil := by
    congr
    funext _ i
    exact nomatch i
  rw [h]

theorem view_extend (k : Nat) (x : Job n Key Atom s) (env : Store n Key Atom Γ) :
    (⟨fun i => view k (extend x env i)⟩ : Env (Result n Key Atom) (s :: Γ)) =
      Env.cons (view k x) ⟨fun i => view k (env i)⟩ := by
  unfold Env.cons
  congr
  funext _ i
  cases i <;> rfl

theorem view_call (k : Nat) (f : Object n Key Atom (.arrow a b)) (arg : Job n Key Atom a) :
    view k (call f arg) = read k f (view k arg) := by
  cases f <;> simp only [call, view, read, install, view_extend]

theorem view_accept (k : Nat) (fr : Frame n Key Atom a b) (v : Object n Key Atom a) :
    view k (accept fr v) = install k fr (done (read k v)) := by
  cases fr
  case fst => cases v <;> rfl
  case snd => cases v <;> rfl
  case emit => cases v <;> rfl
  case resume => cases v <;> rfl
  case apply => exact view_call _ _ _
  all_goals simp only [accept, view, install, view_extend] <;> rfl

theorem view_route (k : Nat) (fr : Frame n Key Atom a b)
    (m : Occurrence n Key) (d : Atom) (f : Atom → Job n Key Atom a) :
    view k (route m d f fr) = install k fr (.request m d (fun z => view k (f z))) := by
  cases fr
  case handle =>
    simp only [route, install, Computation.shallowHandle]
    split <;> simp only [view, view_extend, read, install] <;> rfl
  all_goals rfl

theorem install_stop (k : Nat) (fr : Frame n Key Atom a b) : install k fr stop = stop := by
  cases fr <;> rfl

theorem view_enter (k : Nat) (e : Expr n Key Atom Γ s) (env : Store n Key Atom Γ) :
    view k (enter env e) = view k (.eval e env) := by cases e <;> rfl

def inspect (k : Nat) : Head n Key Atom s → Result n Key Atom s
  | .finished v => done (read k v)
  | .request m d f => .request m d (fun z => view k (f z))
  | .step label j => if label.required ≤ k then view k j else stop

theorem inspect_push (k : Nat) (fr : Frame n Key Atom a b) (h : Head n Key Atom a) :
    inspect k (push fr h) = install k fr (inspect k h) := by
  cases h with
  | finished => exact view_accept _ _ _
  | request => exact view_route _ _ _ _ _
  | step l j =>
    simp only [push, inspect, view]
    split
    · rfl
    · exact (install_stop _ _).symm

/-- Exact commutation with a single real reduction. Only a recursive
unfolding outside the comparison bound can introduce a new cut. -/
theorem inspect_next (k : Nat) {s : Shape} (j : Job n Key Atom s) :
    inspect k (next j) = view k j := by
  cases j with
  | value | ask => rfl
  | eval => exact view_enter _ _ _
  | code code env => cases code <;> rfl
  | chain j fr => rw [next, inspect_push, inspect_next k j, view]
  | fix depth rhs env =>
    simp only [next, inspect, Label.required, view, view_extend]
    split
    · have h : k - depth = k - (depth + 1) + 1 := by omega
      rw [h, RecursiveExecution.unroll]
    · have h : k - depth = 0 := by omega
      rw [h, RecursiveExecution.unroll]
termination_by structural j

open RecursiveExecution (Exchange Replay Permitted)
open PartialEvaluation (Good Member)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationPackets (Interface Protocol Fits)

/-- Any finite stretch of execution. There may be many internal steps
between two exchanges, or no exchanges at all. -/
inductive Walk : Job n Key Atom s → List (Exchange n Key Atom) → Job n Key Atom s → Prop
  | here : Walk j [] j
  | step : next j = .step l x → Walk x log y → Walk j log y
  | answer {e : Exchange n Key Atom} {f : Atom → Job n Key Atom s} :
      next j = .request e.mark e.payload f →
      Walk (f e.reply) log y → Walk j (e :: log) y

variable {j x y : Job n Key Atom s} {log : List (Exchange n Key Atom)}
  {σ : Interface n Key Atom} {ty : CoreComp n Key}

theorem view_step {l : Label} {k : Nat}
    (h : next j = .step l x) (enough : l.required ≤ k) : view k j = view k x := by
  rw [← inspect_next k j, h, inspect, ite_eq_left enough]

theorem Walk.replay (h : Walk j log y) :
    ∃ k₀, ∀ k, k₀ ≤ k → Replay (view k j) log (view k y) := by
  induction h with
  | here => exact ⟨0, fun _ _ => .done⟩
  | @step j l x _ _ actual _ ih =>
    obtain ⟨base, rest⟩ := ih
    refine ⟨max base l.required, fun k large => ?_⟩
    rw [view_step actual (Nat.le_trans (Nat.le_max_right _ _) large)]
    exact rest _ (Nat.le_trans (Nat.le_max_left _ _) large)
  | answer req _ ih =>
    obtain ⟨base, rest⟩ := ih
    refine ⟨base, fun k large => ?_⟩
    rw [← inspect_next k, req, inspect]
    exact .step (rest k large)

def Typed (σ : Interface n Key Atom) (ty : CoreComp n Key) (j : Job n Key Atom s) :=
  ∃ k₀, ∀ k, k₀ ≤ k → Good σ ty (view k j)

theorem Walk.preserve (h : Walk j log y) (typed : Typed σ ty j)
    (answers : Permitted σ log) : Typed σ ty y := by
  obtain ⟨base, rest⟩ := h.replay
  obtain ⟨start, ok⟩ := typed
  refine ⟨max base start, fun k enough => ?_⟩
  obtain ⟨same, allow⟩ := (rest k (Nat.le_trans (Nat.le_max_left _ _) enough)).project σ []
  have valid := RecursiveExecution.valid_follow _ (ok k (Nat.le_trans (Nat.le_max_right _ _) enough))
    (allow.mpr ⟨answers, trivial⟩)
  rw [same] at valid
  exact valid

/-- A real step to another typed state, a typed result (including a
closure), or a signed request with a typed continuation for every
permitted reply. There is no case for an exhausted unfolding. -/
def Progress (σ : Interface n Key Atom) (ty : CoreComp n Key) (j : Job n Key Atom s) :=
  match next j with
  | .step _ x => Typed σ ty x
  | .finished v => ∃ k₀, ∀ k, k₀ ≤ k → Member σ ty.1 s (read k v)
  | .request m d f =>
    ty.2 m ∧ Fits (σ.input m.key) (σ.describe d) ∧
      ∀ z, Fits (σ.output m.key) (σ.describe z) → Typed σ ty (f z)

theorem Typed.progress (typed : Typed σ ty j) : Progress σ ty j := by
  unfold Progress
  cases h : next j with
  | step => exact Walk.preserve (.step h .here) typed (by simp [Permitted])
  | finished v =>
    obtain ⟨base, ok⟩ := typed
    refine ⟨base, fun k enough => ?_⟩
    have hv := ok k enough
    rw [← inspect_next, h, inspect] at hv
    exact hv
  | request m d f =>
    obtain ⟨base, ok⟩ := typed
    have immediate := ok base (Nat.le_refl _)
    rw [← inspect_next, h, inspect] at immediate
    refine ⟨immediate.1, immediate.2.1, fun z hz => ⟨base, fun k enough => ?_⟩⟩
    have hv := ok k enough
    rw [← inspect_next, h, inspect] at hv
    exact hv.2.2 z hz

theorem closed {α : Type} {δ : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {src : RecursiveExecution.Program n Key Atom}
    {out : RecursiveExecution.Artifact n Key Atom [] α} {ρ : α → CoreComp n Key}
    {state : Job n Key Atom out.layout.shape}
    (ok : RecursiveExecution.infer δ p [] [] src = some out)
    (typed : Instance out.scheme ρ ty)
    (steps : Walk (start out.code) log state)
    (answers : Permitted (p.eval ρ) log) : Progress (p.eval ρ) ty state := by
  apply Typed.progress
  refine steps.preserve ⟨0, fun k _ => ?_⟩ answers
  rw [view_start]
  exact RecursiveExecution.valid δ p src [] [] out ρ ty Env.nil k ok typed
    ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩

end Yulang.UnifiedInference.SequentialExecution
