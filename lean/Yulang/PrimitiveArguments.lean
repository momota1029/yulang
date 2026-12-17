import Yulang.SequentialTyping

/-!
# Calling a host primitive on structured data

A host primitive may read the public data of a strict argument.
It sees an opaque token for each callback. Compilation to the existing
sequential machine uses one ordinary projection for each product edge,
and the machine's strict packet operation for each leaf. No extra
instruction or primitive call on an unevaluated argument is needed.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Primitives

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open PartialEvaluation (Member Val Good Result thenDo done)
open OperationPackets (Interface)
open TypedRun (Tracks Related Executes)

variable {n : Nat} {Key Atom : Type} {Γ : List Shape} {a b s : Shape} {k : Nat}

abbrev Payload (Atom : Type) (a : Shape) := RecursiveExecution.Limit.Data Atom a

/-- Supply all data fields left to right to a curried function. -/
def inputs : Shape → Shape → Shape
  | .atom, b => .arrow .atom b
  | .pair l r, b => inputs l (inputs r b)
  | .arrow .., b => b

def collect : (a b : Shape) → (Payload Atom a → Object n Key Atom b) →
    Object n Key Atom (inputs a b)
  | .atom, _, f => .resume (fun z => .value (f z))
  | .pair l r, b, f => collect l (inputs r b) (fun x => collect r b (fun y => f (x, y)))
  | .arrow .., _, f => f ()

def feed : (a b : Shape) → {Γ : List Shape} → Var Γ a → Var Γ (inputs a b) → Expr n Key Atom Γ b
  | .atom, _, _, x, f => .app (.var f) (.var x)
  | .pair l r, b, _, x, f =>
    .letE (.fst (.var x))
      (.letE (feed l (inputs r b) .here (.there f))
        (.letE (.snd (.var (.there (.there x)))) (feed r b .here (.there .here))))
  | .arrow .., _, _, _, f => .var f

def visible : {a : Shape} → Object n Key Atom a → Payload Atom a
  | .atom, .atom z => z
  | .pair _ _, .pair x y => (visible x, visible y)
  | .arrow .., _ => ()

variable [DecidableEq Key]

private theorem lookup {i : Var Γ a} {env : Store n Key Atom Γ} {j : Job n Key Atom a}
    (h : env i = j) : Steps k (.eval (.var i) env) j :=
  .step (l := .ordinary) (by rw [← h]; rfl) (Nat.zero_le _) .here

theorem feed_exact (x : Var Γ a) (f : Var Γ (inputs a b))
    (env : Store n Key Atom Γ) (v : Object n Key Atom a) (g : Payload Atom a → Object n Key Atom b)
    (arg : env x = .value v) (fn : env f = .value (collect a b g)) :
    Steps k (.eval (feed a b x f) env) (.value (g (visible v))) := by
  induction a generalizing Γ b with
  | atom =>
    cases v
    exact .step (l := .ordinary) rfl (Nat.zero_le _)
      (((lookup fn).accept rfl (.apply (.eval (.var x) env))).append
        ((lookup arg).accept rfl (.resume (fun z => .value (g z)))))
  | arrow => exact lookup fn
  | pair l r left right =>
    cases v with
    | pair vl vr =>
      have fstPath : Steps k (.eval (.fst (.var x)) env) (.value vl) :=
        .step (l := .ordinary) rfl (Nat.zero_le _) ((lookup arg).accept rfl .fst)
      have part := left (b := inputs r b) .here (.there f) (extend (.value vl) env)
        vl (fun z => collect r b (fun y => g (z, y))) rfl fn
      let e : Store n Key Atom (inputs r b :: l :: Γ) :=
        extend (.value (collect r b (fun y => g (visible vl, y)))) (extend (.value vl) env)
      have sndPath : Steps k (.eval (.snd (.var (.there (.there x)))) e) (.value vr) :=
        .step (l := .ordinary) rfl (Nat.zero_le _) ((lookup (env := e)
          (i := .there (.there x)) arg).accept rfl .snd)
      have tailPath := right (b := b) .here (.there .here) (extend (.value vr) e)
        vr (fun y => g (visible vl, y)) rfl rfl
      refine .step (l := .ordinary) rfl (Nat.zero_le _) ?_
      refine (fstPath.accept rfl _).append (.step (l := .ordinary) rfl (Nat.zero_le _) ?_)
      refine (part.accept rfl _).append (.step (l := .ordinary) rfl (Nat.zero_le _) ?_)
      exact (sndPath.accept rfl _).append tailPath

theorem visible_eq (v : Object n Key Atom s) :
    visible v = RecursiveExecution.Limit.read s (read 0 v) := by
  induction s with
  | atom => cases v; rfl
  | arrow => rfl
  | pair _ _ left right =>
    cases v
    exact Prod.ext (left _) (right _)

/-- A thunk over the original argument delays the operation until all
projections have been collected. Its argument slot is never read. -/
def defer (j : Job n Key Atom b) : Object n Key Atom (.arrow a b) :=
  .closure (.var (.there .here)) (extend j empty)

def bundle (f : Payload Atom a → Job n Key Atom b) :
    Store n Key Atom [inputs a (.arrow a b)] :=
  extend (.value (collect a (.arrow a b) (fun z => defer (f z)))) empty

def invoke (a b : Shape) : Expr n Key Atom [a,a,inputs a (.arrow a b)] b :=
  .app (feed a (.arrow a b) .here (.there (.there .here))) (.var .here)

def packed (f : Payload Atom a → Job n Key Atom b) : Object n Key Atom (.arrow a b) :=
  .closure (.letE (.var .here) (invoke a b)) (bundle f)

def primitive : (a : Shape) → (Payload Atom a → Job n Key Atom b) →
    Object n Key Atom (.arrow a b)
  | .atom, f => .resume f
  | .pair _ _, f => packed f
  | .arrow _ _, f => packed f

theorem invoke_exact (v : Object n Key Atom a) (j : Job n Key Atom a)
    (f : Payload Atom a → Job n Key Atom b) :
    Steps k (accept (.letE (invoke a b) (extend j (bundle f))) v) (f (visible v)) := by
  let env : Store n Key Atom [a,a,inputs a (.arrow a b)] :=
    extend (.value v) (extend j (bundle f))
  have readArg := feed_exact (k := k) (b := .arrow a b) .here (.there (.there .here))
    env v (fun z => defer (f z)) rfl rfl
  exact .step (l := .ordinary) rfl (Nat.zero_le _)
    ((readArg.accept rfl (.apply (.eval (.var .here) env))).append
      (.step (l := .ordinary) rfl (Nat.zero_le _) .here))

/-- At the call site there is one evaluation of the argument. Neither
the lookup of its projections nor the host itself can intercept a
request emitted while that argument evaluates. -/
theorem primitive_exact (f : Payload Atom a → Job n Key Atom b) (j : Job n Key Atom a) :
    ∃ fr : Frame n Key Atom a b,
      Steps k (call (primitive a f) j) (.chain j fr) ∧
      (∀ v, Steps k (accept fr v) (f (visible v))) ∧
      ∀ m d g, route m d g fr = .ask m d (fun z => .chain (g z) fr) := by
  cases a with
  | atom => exact ⟨.resume f, .here, fun v => by cases v; exact .here, fun _ _ _ => rfl⟩
  | _ =>
    refine ⟨.letE (invoke _ b) (extend j (bundle f)), ?_, fun v => invoke_exact v j f,
      fun _ _ _ => rfl⟩
    exact .step (l := .ordinary) rfl (Nat.zero_le _)
      (.step (l := .ordinary) rfl (Nat.zero_le _) .here)

variable {api : Interface n Key Atom} {ty : CoreType n Key}
  {source target : CoreComp n Key} {j : Job n Key Atom a} {t : Result n Key Atom a}

section Domain

/-!
A typed argument may contain a callback related only on *machine*
inputs. The semantic type of an arrow quantifies over a larger domain.
To use the host's semantic typing judgement we exhibit a witness in
that domain with the same public data. The dummy function used below
does not occur in the executable machine, its input, or its result.
-/

private def witness : (s : Shape) → Payload Atom s → Val n Key Atom s
  | .atom, z => z
  | .pair l r, d => (witness l d.1, witness r d.2)
  | .arrow .., _ => fun _ => PartialEvaluation.stop

omit [DecidableEq Key] in
private theorem witness_read (x : Payload Atom s) :
    RecursiveExecution.Limit.read (n := n) (Key := Key) s (witness s x) = x := by
  induction s with
  | atom => rfl
  | arrow => cases x; rfl
  | pair _ _ l r => exact Prod.ext (l x.1) (r x.2)

private theorem witness_mem {v : Object n Key Atom s} {w : Val n Key Atom s}
    (rel : Related k api ty s v w) :
    Member api ty s (witness s (RecursiveExecution.Limit.read s w)) := by
  induction ty generalizing s
  all_goals cases s
  all_goals try cases v <;> exact PartialEvaluation.atom_iff.mpr (TypedRun.atom_iff.mp rel).2
  all_goals try exact False.elim rel
  all_goals try trivial
  case union.pair left right _ _ => exact Or.imp left right rel
  case union.arrow left right _ _ => exact Or.imp left right rel
  case inter.pair left right _ _ => exact ⟨left rel.1, right rel.2⟩
  case inter.arrow left right _ _ => exact ⟨left rel.1, right rel.2⟩
  case pair.pair left right _ _ =>
    cases v
    exact ⟨left rel.1, right rel.2⟩
  case arrow.arrow => exact fun _ _ => trivial

private def replace (t : Result n Key Atom a) : Result n Key Atom a :=
  thenDo t (fun v => done (witness a (RecursiveExecution.Limit.read a v)))

private theorem replaced (ok : Executes k api source j t) : Good api source (replace t) := by
  induction ok with
  | cut => trivial
  | value _ _ rel => exact witness_mem rel
  | request _ _ mem ok _ ih => exact ⟨mem, ok, ih⟩

omit [DecidableEq Key] in
private theorem replace_eq (f : Payload Atom a → Result n Key Atom b) (t : Result n Key Atom a) :
    thenDo (replace t) (fun v => f (RecursiveExecution.Limit.read a v)) =
    thenDo t (fun v => f (RecursiveExecution.Limit.read a v)) := by
  induction t with
  | pure value =>
    cases value with
    | none => rfl
    | some v => exact congrArg f (witness_read _)
  | request _ _ _ ih => exact congrArg (Computation.request _ _) (funext ih)

theorem outcome (f : Payload Atom a → Result n Key Atom b) (ok : Executes k api source j t)
    (typed : ∀ x : Result n Key Atom a, Good api source x →
      Good api target (thenDo x (fun v => f (RecursiveExecution.Limit.read a v)))) :
    Good api target (thenDo t (fun v => f (RecursiveExecution.Limit.read a v))) := by
  rw [← replace_eq]
  exact typed (replace t) (replaced ok)

end Domain

/-- Sequential realization of the host at all typed call sites.
The output is justified from semantic membership of the primitive.
No extra inclusion between the argument and result rows is assumed. -/
theorem strict (f : Payload Atom a → Result n Key Atom b) (g : Payload Atom a → Job n Key Atom b)
    (body : ∀ d, Good api target (f d) → Executes k api target (g d) (f d))
    (ok : Executes k api source j t)
    (typed : ∀ x : Result n Key Atom a, Good api source x →
      Good api target (thenDo x (fun v => f (RecursiveExecution.Limit.read a v)))) :
    Executes k api target (call (primitive a g) j)
      (thenDo t (fun v => f (RecursiveExecution.Limit.read a v))) := by
  have out := outcome f ok typed
  obtain ⟨fr, init, values, forward⟩ := primitive_exact (k := k) g j
  apply Tracks.prepend init
  clear init
  induction ok with
  | cut path hit => exact .cut (path.chain _) (by rw [next, hit, push])
  | @value _ _ v w path last rel =>
    have accepted := values v
    rw [visible_eq, show RecursiveExecution.Limit.read a (read 0 v) =
      RecursiveExecution.Limit.read a w from rel.same] at accepted
    exact (body _ out).prepend ((path.accept last fr).append accepted)
  | request path req _ _ _ ih =>
    have routeStep := path.route req fr
    rw [forward] at routeStep
    exact .request routeStep rfl out.1 out.2.1 (fun z good => ih z good (out.2.2 z good))

open PartialEvaluation (run)

private theorem feed_run (k : Nat) (x : Var Γ a) (f : Var Γ (inputs a b))
    (env : Env (Result n Key Atom) Γ) (v : Val n Key Atom a)
    (g : Payload Atom a → Object n Key Atom b)
    (arg : env x = done v) (fn : env f = done (read k (collect a b g))) :
    run env (feed a b x f) = done (read k (g (RecursiveExecution.Limit.read a v))) := by
  induction a generalizing Γ b with
  | atom =>
    change thenDo (env f) (fun h => h (env x)) = _
    rw [arg, fn]
    rfl
  | arrow => exact fn
  | pair l r left right =>
    let e := Env.cons (s := l) (done v.1) env
    let side := fun y => g (RecursiveExecution.Limit.read l v.1, y)
    let mid := Env.cons (s := inputs r b) (done (read k (collect r b side))) e
    have leftRun := left (b := inputs r b) .here (.there f) e v.1
      (fun z => collect r b (fun y => g (z, y))) rfl fn
    have rightRun := right (b := b) .here (.there .here)
      (Env.cons (s := r) (done v.2) mid) v.2 side rfl rfl
    have first : run env (.fst (.var x)) = done v.1 := by rw [run, run, arg]; rfl
    have second : run mid (.snd (.var (.there (.there x)))) = done v.2 := by
      have same : mid (.there (.there x)) = env x := rfl
      rw [run, run, same, arg]
      rfl
    rw [feed, run, first]
    change run e (.letE _ _) = _
    rw [run, leftRun]
    change run mid (.letE _ _) = _
    rw [run, second]
    exact rightRun

private theorem packed_read (k : Nat) (f : Payload Atom a → Job n Key Atom b) :
    read k (packed f) = fun t =>
      thenDo t (fun v => view k (f (RecursiveExecution.Limit.read a v))) := by
  funext t
  let env : Env (Result n Key Atom) [inputs a (.arrow a b)] :=
    ⟨fun i => view k (bundle f i)⟩
  change thenDo t (fun v => run (Env.cons (done v) (Env.cons t env)) (invoke a b)) = _
  apply congrArg (thenDo t)
  funext v
  let e := Env.cons (s := a) (done v) (Env.cons (s := a) t env)
  have exactFeed := feed_run k (b := .arrow a b) .here (.there (.there .here))
    e v (fun z => defer (f z)) rfl rfl
  change run e (invoke a b) = _
  rw [invoke, run, exactFeed]
  rfl

/-- Exact equality for *all* partial argument traces. No restrictions
on the type of replies or on foreign callbacks are needed here. -/
theorem primitive_read (k : Nat) (f : Payload Atom a → Job n Key Atom b) :
    read k (primitive a f) = fun t =>
      thenDo t (fun v => view k (f (RecursiveExecution.Limit.read a v))) := by
  cases a with
  | atom => rfl
  | _ => exact packed_read k f

end Yulang.UnifiedInference.SequentialExecution.Primitives
