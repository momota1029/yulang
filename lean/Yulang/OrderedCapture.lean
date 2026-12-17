import Yulang.PartialEvaluation

/-! §5.2–5.4. Refinements of the handler rule for finite observations.

A strict request separates the effects of evaluating its payload from the
effects latent in its continuation. A different fact, a pathwise bound of
one visible occurrence, lets a later handler exclude its own trigger from
the raw continuation. Neither follows from idempotent row membership.
-/
namespace Yulang.UnifiedInference.OrderedCapture

open Directed OperationalTyping
open InfiniteOperationalCorrespondence (CoreType)
open OperationPackets (Interface Fits)
open InfiniteRowHygiene (joinRow residualRow emptyRow)
open RecursiveRows (SetRow)
open PartialEvaluation (Trace Result Val run done thenDo continueWith Meets Member Good)

variable {n : Nat} {Key Atom A B : Type} {σ : Interface n Key Atom}
variable {keys : List Key} {r l : SetRow n Key} {p : A → Prop} {q : B → Prop}
variable [DecidableEq Key]

/-- Evaluation of the payload may forward requests, including protected
occurrences of the very same operation. Upon reaching a visible request
the arm receives exactly the suffix, without the handler installed.
An exhausted unfolding still cuts off evaluation. -/
theorem strict {m : Occurrence n Key} {before : Trace n Key Atom Atom}
    {after : Atom → Trace n Key Atom A}
    {ret : A → Trace n Key Atom B}
    {arm : Occurrence n Key → Atom → (Atom → Trace n Key Atom A) → Trace n Key Atom B}
    (hit : Capturable keys m)
    (pre : Meets σ (residualRow keys r) (fun d => Fits (σ.input m.key) (σ.describe d)) before)
    (body : ∀ d, Fits (σ.input m.key) (σ.describe d) → Meets σ l q (arm m d after)) :
    Meets σ (joinRow (residualRow keys r) l) q
      (Computation.shallowHandle keys (continueWith ret) arm
        (thenDo (thenDo before (fun d => .request m d done)) after)) := by
  induction before with
  | pure d =>
    cases d with
    | none => trivial
    | some d =>
      change Meets _ _ _ (Computation.shallowHandle _ _ _ (.request m d after))
      rw [Computation.shallowHandle, ite_eq_left hit]
      exact (body d pre).mono (fun _ => Or.inr) (fun _ => id)
  | request o d resume ih =>
    simp only [thenDo, Computation.bind, Computation.shallowHandle, pre.1.2, ↓reduceIte]
    exact ⟨Or.inl pre.1, pre.2.1, fun x hx => ih x (pre.2.2 x hx)⟩

/-- The rule directly on the §6 evaluator, for an arm returning its k.
The immediate row contains only the prefix. The arrow's row includes
the argument computation and the entire suffix, even a second request
of the same key. The suffix is checked at every legal response. -/
theorem return_continuation {Γ : List Shape} {s : Shape}
    (env : Env (Result n Key Atom) Γ) (key : Key)
    (target : VTy n Key (.arrow .atom s)) (payload : Expr n Key Atom Γ .atom)
    (body : Expr n Key Atom (.atom :: Γ) s)
    (ret : Expr n Key Atom (s :: Γ) (.arrow .atom s))
    (argRow : SetRow n Key) {t : CoreType n Key}
    (pre : Meets σ (residualRow [key] r) (fun d => Fits (σ.input key) (σ.describe d))
      (run env payload))
    (post : ∀ x, Fits (σ.output key) (σ.describe x) →
      Good σ (t, l) (run (Env.cons (s := .atom) (done x) env) body)) :
    Good σ (.arrow (σ.output key) argRow t (joinRow argRow l), residualRow [key] r)
      (run env (.handler key target (.letE (.request key payload) body)
        ret (.var (.there .here)))) := by
  simp only [run, Env.cons_there, Env.cons_here]
  have hit : Capturable [key] (raw key : Occurrence n Key) :=
    ⟨List.mem_singleton_self _, fun _ => rfl⟩
  exact (strict (l := emptyRow) (q := Member σ (.arrow (σ.output key) argRow t
      (joinRow argRow l)) (.arrow .atom s))
      (ret := fun v => run (Env.cons (s := s) (done v) env) ret)
      (arm := fun _ _ k => done (fun arg => thenDo arg k))
      (after := fun x => run (Env.cons (s := .atom) (done x) env) body)
      hit pre (fun _ _ arg h => h.bind (fun x hx =>
        post x ((PartialEvaluation.atom_iff).mp hx)))).mono
      (fun _ h => h.elim id False.elim) (fun _ => id)

/-- A pathwise upper bound counts only requests visible at this
handler. This is a bound before handling, per invocation. It places no
restriction on how often an arm uses its continuation. -/
def Bounded (σ : Interface n Key Atom) (keys : List Key) :
    Trace n Key Atom A → Nat → Prop
  | .pure _, _ => True
  | .request o _ k, limit =>
    let cost := if Capturable keys o then 1 else 0
    cost ≤ limit ∧ ∀ x, Fits (σ.output o.key) (σ.describe x) →
      Bounded σ keys (k x) (limit - cost)

theorem Bounded.mono {i j : Nat} {a : Trace n Key Atom A}
    (h : Bounded σ keys a i) (le : i ≤ j) : Bounded σ keys a j := by
  induction a generalizing i j with
  | pure => trivial
  | request o d k ih =>
    exact ⟨Nat.le_trans h.1 le, fun x hx =>
      ih x (h.2 x hx) (Nat.sub_le_sub_right le _)⟩

theorem Bounded.request (o : Occurrence n Key) (d : Atom) :
    Bounded σ keys (.request o d (done (A := Atom))) 1 := by
  refine ⟨?_, fun _ _ => trivial⟩
  split <;> decide

/-- Sequential composition adds the bounds before row union can
coalesce two evaluations of the same operation. -/
theorem Bounded.bind {i j : Nat} {a : Trace n Key Atom A} {b : A → Trace n Key Atom B}
    (h : Bounded σ keys a i) (typed : Meets σ r p a)
    (next : ∀ v, p v → Bounded σ keys (b v) j) :
    Bounded σ keys (thenDo a b) (i + j) := by
  induction a generalizing i with
  | pure v =>
    cases v with
    | none => trivial
    | some v => exact (next v typed).mono (Nat.le_add_left j i)
  | request o d k ih =>
    refine ⟨Nat.le_trans h.1 (Nat.le_add_right i j), fun x hx => ?_⟩
    have bound := ih x (h.2 x hx) (typed.2.2 x hx)
    rw [Nat.sub_add_comm h.1]
    exact bound

theorem Bounded.zero {a : Trace n Key Atom A} (h : Bounded σ keys a 0)
    (typed : Meets σ r p a) : Meets σ (residualRow keys r) p a := by
  induction a with
  | pure v => cases v <;> exact typed
  | request o d k ih =>
    have miss : ¬ Capturable keys o := by
      intro hit
      have bad := h.1
      simp [hit] at bad
    exact ⟨⟨typed.1, miss⟩, typed.2.1, fun x hx =>
      ih x (by simpa only [Nat.zero_sub] using h.2 x hx) (typed.2.2 x hx)⟩

theorem Bounded.of_residual {a : Trace n Key Atom A}
    (typed : Meets σ (residualRow keys r) p a) : Bounded σ keys a 0 := by
  induction a with
  | pure => trivial
  | request o d k ih =>
    simp only [Bounded, typed.1.2, ↓reduceIte, Nat.sub_zero]
    exact ⟨Nat.le_refl _, fun x hx => ih x (typed.2.2 x hx)⟩

/-- A certificate for a single send between two stages whose rows
exclude the visible key. Both stages may still emit other requests. -/
theorem Bounded.single_send {m : Occurrence n Key} {before : Trace n Key Atom Atom}
    {after : Atom → Trace n Key Atom A}
    (pre : Meets σ (residualRow keys r) (fun d => Fits (σ.input m.key) (σ.describe d)) before)
    (post : ∀ x, Fits (σ.output m.key) (σ.describe x) →
      Meets σ (residualRow keys l) p (after x)) :
    Bounded σ keys (thenDo (thenDo before (fun d => .request m d done)) after) 1 := by
  have action := pre.bind (r := fun o => o = m)
    (q := fun x => Fits (σ.output m.key) (σ.describe x))
    (f := fun d => .request m d done) (fun _ h => ⟨rfl, h, fun _ hx => hx⟩)
  have first := (Bounded.of_residual pre).bind pre
    (fun d _ => Bounded.request m d)
  exact first.bind action (fun x hx => Bounded.of_residual (post x hx))

/-- Two identical visible requests can inhabit a singleton row.
With one legal answer, the bound fails and the resumed computation
actually emits an occurrence excluded by the residual row. -/
theorem two_requests {m : Occurrence n Key} {d x : Atom} (hit : Capturable keys m)
    (input : Fits (σ.input m.key) (σ.describe d))
    (reply : Fits (σ.output m.key) (σ.describe x)) :
    let twice : Trace n Key Atom Atom := .request m d (fun _ => .request m d done)
    Meets σ (fun o => o = m) (fun y => Fits (σ.output m.key) (σ.describe y)) twice ∧
      ¬ Bounded σ keys twice 1 ∧
      ¬ Meets σ (residualRow keys (fun o => o = m)) (fun _ => True)
        (Computation.shallowHandle keys (continueWith done) (fun _ _ k => k x) twice) := by
  refine ⟨⟨rfl, input, fun _ _ => ⟨rfl, input, fun _ hx => hx⟩⟩, ?_, ?_⟩
  · intro h
    have bad := (h.2 x reply).1
    simp [hit] at bad
  · simp only [Computation.shallowHandle, hit, ↓reduceIte]
    exact fun h => h.1.2 hit

/-- The first visible request spends the only available occurrence.
The raw continuation, and hence every well-typed resumption, can use
the residual row. The arm itself is free to emit new requests. -/
theorem handle_once {a : Trace n Key Atom A}
    {ret : A → Trace n Key Atom B}
    {arm : Occurrence n Key → Atom → (Atom → Trace n Key Atom A) → Trace n Key Atom B}
    (one : Bounded σ keys a 1) (typed : Meets σ r p a)
    (normal : ∀ v, p v → Meets σ l q (ret v))
    (operation : ∀ o d k, Capturable keys o →
      Fits (σ.input o.key) (σ.describe d) →
      (∀ x, Fits (σ.output o.key) (σ.describe x) →
        Meets σ (residualRow keys r) p (k x)) → Meets σ l q (arm o d k)) :
    Meets σ (joinRow (residualRow keys r) l) q
      (Computation.shallowHandle keys (continueWith ret) arm a) := by
  induction a with
  | pure v =>
    cases v with
    | none => trivial
    | some v => exact (normal v typed).mono (fun _ => Or.inr) (fun _ => id)
  | request o d k ih =>
    by_cases hit : Capturable keys o
    · rw [Computation.shallowHandle, ite_eq_left hit]
      refine (operation o d k hit typed.2.1 ?_).mono (fun _ => Or.inr) (fun _ => id)
      intro x hx
      have rest := one.2 x hx
      simp only [hit, ↓reduceIte, Nat.sub_self] at rest
      exact rest.zero (typed.2.2 x hx)
    · simp only [Computation.shallowHandle, hit, ↓reduceIte]
      refine ⟨Or.inl ⟨typed.1, hit⟩, typed.2.1, fun x hx => ih x ?_ (typed.2.2 x hx)⟩
      simpa only [hit, ↓reduceIte, Nat.sub_zero] using one.2 x hx

/-- A total arm that supplies a fixed, legal answer, as in the
handler around a resumed continuation. No new effects are introduced. -/
theorem resume_once {a : Trace n Key Atom A} {key : Key} {answer : Atom}
    (one : Bounded σ [key] a 1) (typed : Meets σ r p a)
    (reply : Fits (σ.output key) (σ.describe answer)) :
    Meets σ (residualRow [key] r) p
      (Computation.shallowHandle [key] (continueWith done) (fun _ _ k => k answer) a) := by
  refine (handle_once (ret := done) (arm := fun _ _ k => k answer)
    (l := residualRow [key] r) (q := p) one typed (fun _ h => h) ?_).mono
      (fun _ h => h.elim id id) (fun _ => id)
  intro o _ _ hit _ resume
  exact resume answer (by rw [List.mem_singleton.mp hit.1]; exact reply)

/-- Fix the handler itself. Only the computation placed inside it varies. -/
def answerWith (key : Key) (x : Atom) (a : Trace n Key Atom A) : Trace n Key Atom A :=
  Computation.shallowHandle [key] (continueWith done) (fun _ _ k => k x) a

/-- The same realizable input row and inhabited result predicate admit
both computations. Neither witness uses an exhausted unfolding. The
first invocation returns the chosen value, the second exposes a request
excluded by the residual. Both computations even use the same payload. -/
theorem same_row {m : Occurrence n Key} {key : Key} {d x : Atom} {v : A}
    (hit : Capturable [key] m) (member : r m)
    (input : Fits (σ.input m.key) (σ.describe d))
    (reply : Fits (σ.output key) (σ.describe x)) (value : p v) :
    let once : Trace n Key Atom A := .request m d (fun _ => done v)
    let twice : Trace n Key Atom A := .request m d (fun _ => once)
    Meets σ r p once ∧ Meets σ r p twice ∧
      answerWith key x once = done v ∧ answerWith key x twice = once ∧
      Meets σ (residualRow [key] r) p (answerWith key x once) ∧
      ¬ Meets σ (residualRow [key] r) p (answerWith key x twice) ∧
      ¬ Bounded σ [key] twice 1 := by
  have one : Meets σ r p (.request m d (fun _ => done v)) :=
    ⟨member, input, fun _ _ => value⟩
  simp only [answerWith, Computation.shallowHandle, hit, ↓reduceIte]
  refine ⟨one, ⟨member, input, fun _ _ => one⟩, trivial, trivial, value,
    fun h => h.1.2 hit, ?_⟩
  intro h
  have bad := (h.2 x (by rw [List.mem_singleton.mp hit.1]; exact reply)).1
  simp [hit] at bad

omit [DecidableEq Key] in
/-- An input packet witnesses realizability at every emitted occurrence. -/
private theorem transport {a : Trace n Key Atom A} (typed : Meets σ r p a)
    (keep : ∀ o d, r o → Fits (σ.input o.key) (σ.describe d) → l o) :
    Meets σ l p a := by
  induction a with
  | pure v => cases v <;> exact typed
  | request o d k ih =>
    exact ⟨keep o d typed.1 typed.2.1, typed.2.1, fun x hx => ih x (typed.2.2 x hx)⟩

/-- Exact characterization of all sound output rows when only the
input row and result predicate are available. A visible occurrence
can be repeated after the trigger. Every other occurrence, including a
protected occurrence of that key, can simply be forwarded. -/
theorem row_only_iff {key : Key} {x : Atom} {v : A} {out : A → Prop}
    (reply : Fits (σ.output key) (σ.describe x)) (value : p v) :
    (∀ a : Trace n Key Atom A, Meets σ r p a → Meets σ l out (answerWith key x a)) ↔
      (∀ y, p y → out y) ∧ (∀ o d, r o → Fits (σ.input o.key) (σ.describe d) → l o) := by
  constructor
  · intro sound
    refine ⟨fun y hy => sound (done y) hy, ?_⟩
    intro o d member input
    by_cases hit : Capturable [key] o
    · obtain ⟨_, twice, _, eq, _⟩ := same_row hit member input reply value
      have h := sound _ twice
      rw [eq] at h
      exact h.1
    · have h := sound (.request o d (fun _ => done v)) ⟨member, input, fun _ _ => value⟩
      simp only [answerWith, Computation.shallowHandle, hit, ↓reduceIte] at h
      exact h.1
  · rintro ⟨values, keep⟩ a typed
    refine Meets.mono (l := l) (p := p) ?_ (fun _ => id) values
    induction a with
    | pure v => cases v <;> exact typed
    | request o d k ih =>
      by_cases hit : Capturable [key] o
      · simp only [answerWith, Computation.shallowHandle, hit, ↓reduceIte]
        exact transport (typed.2.2 x (by rw [List.mem_singleton.mp hit.1]; exact reply)) keep
      · simp only [answerWith, Computation.shallowHandle, hit, ↓reduceIte]
        exact ⟨keep o d typed.1 typed.2.1, typed.2.1, fun y hy => ih y (typed.2.2 y hy)⟩

/-- In particular, fixing an arbitrary realizable result type does not
let a partial checker eliminate the visible key on any accepted input.
The checker may depend on the interface, handler and result type, but
must give the same judgment to all computations at that input type. -/
theorem checker_keeps_key {s : Shape} {t out : CoreType n Key} {v : Val n Key Atom s}
    {key : Key} {d x : Atom}
    (check : SetRow n Key → SetRow n Key → Prop)
    (sound : ∀ a b, check a b → ∀ c : Result n Key Atom s, Good σ (t, a) c →
      Good σ (s := s) (out, b) (answerWith key x c))
    (accepted : check r l) (member : r (raw key))
    (input : Fits (σ.input key) (σ.describe d))
    (reply : Fits (σ.output key) (σ.describe x)) (value : Member σ t s v) :
    l (raw key) :=
  ((row_only_iff (out := Member σ out s) reply value).mp (sound r l accepted)).2
    (raw key) d member input

/-- Two separate handler sites in the evaluator. The first returns
its continuation and the second surrounds an application of that
value. The later handler covers only the resumed suffix. Its bound
is needed for this invocation, not for the original computation
that also included the triggering request. -/
theorem capture_then_resume {Γ : List Shape} {s : Shape}
    (env : Env (Result n Key Atom) Γ) (key : Key)
    (closure : VTy n Key (.arrow .atom s)) (target : VTy n Key s)
    (payload : Expr n Key Atom Γ .atom)
    (body : Expr n Key Atom (.atom :: Γ) s)
    (ret : Expr n Key Atom (s :: Γ) (.arrow .atom s))
    (x answer : Atom) {t : CoreType n Key}
    (pre : Meets σ (residualRow [key] r) (fun d => Fits (σ.input key) (σ.describe d))
      (run env payload))
    (post : ∀ y, Fits (σ.output key) (σ.describe y) →
      Good σ (t, l) (run (Env.cons (s := .atom) (done y) env) body))
    (argument : Fits (σ.output key) (σ.describe x))
    (reply : Fits (σ.output key) (σ.describe answer))
    (one : Bounded σ [key] (run (Env.cons (s := .atom) (done x) env) body) 1) :
    Good σ (t, joinRow (residualRow [key] r) (residualRow [key] l))
      (run env (.letE
        (.handler key closure (.letE (.request key payload) body) ret (.var (.there .here)))
        (.handler key target (.app (.var .here) (.lit x)) (.var .here)
          (.app (.var (.there .here)) (.lit answer))))) := by
  let suffix := fun y => run (Env.cons (s := .atom) (done y) env) body
  have hit : Capturable [key] (raw key : Occurrence n Key) :=
    ⟨List.mem_singleton_self _, fun _ => rfl⟩
  have save := strict (l := emptyRow)
    (q := fun k : Val n Key Atom (.arrow .atom s) => k (done x) = suffix x)
    (ret := fun v => run (Env.cons (s := s) (done v) env) ret)
    (arm := fun _ _ k => done (fun arg => thenDo arg k))
    (after := suffix) hit pre (fun _ _ => rfl)
  have first := save.mono (r := residualRow [key] r) (q := fun k => k (done x) = suffix x)
    (fun _ h => h.elim id False.elim) (fun _ => id)
  simp only [run, Env.cons_there, Env.cons_here]
  refine first.bind ?_
  intro k equal
  change Meets σ (residualRow [key] l) (Member σ t s)
    (Computation.shallowHandle [key] (continueWith done) (fun _ _ f => f answer) (k (done x)))
  rw [equal]
  exact resume_once one (post x argument) reply

end Yulang.UnifiedInference.OrderedCapture
