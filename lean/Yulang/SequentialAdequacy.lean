import Yulang.SequentialExecution

/-!
# Adequacy of finite unfoldings for the sequential machine

Every finite approximation of closed code is reachable. A cut witnesses
an actual redex opening recursion at exactly the exhausted depth. A
logical relation for higher-order arguments proves this without assuming
that the original program terminates.
-/
namespace Yulang.UnifiedInference.SequentialExecution

open Directed OperationalTyping
open RecursiveExecution (Code Replay Exchange)
open PartialEvaluation (Val Result thenDo continueWith stop done)

variable {n : Nat} {Key Atom : Type} [DecidableEq Key] {Γ : List Shape}
  {a b s : Shape} {k : Nat}

/-- Internal steps of the original machine. The proof records that no
recursive redex on this segment has crossed the comparison bound yet. -/
inductive Steps (k : Nat) : Job n Key Atom s → Job n Key Atom s → Prop
  | here : Steps k j j
  | step : next j = .step l x → l.required ≤ k → Steps k x y → Steps k j y

section
variable {j x y : Job n Key Atom s} {l : Label}

theorem Steps.append (first : Steps k j x) (rest : Steps k x y) : Steps k j y := by
  induction first with
  | here => exact rest
  | step h ok _ ih => exact .step h ok (ih rest)

theorem Steps.walk (h : Steps k j x) : Walk j [] x := by
  induction h with
  | here => exact .here
  | step actual _ _ ih => exact .step actual ih

theorem Steps.equal (h : Steps k j x) : view k j = view k x := by
  induction h with
  | here => rfl
  | step actual ok _ ih => exact (view_step actual ok).trans ih

theorem Steps.chain (h : Steps k j x) (fr : Frame n Key Atom s b) :
    Steps k (.chain j fr) (.chain x fr) := by
  induction h with
  | here => exact .here
  | step actual ok _ ih => exact .step (by rw [next, actual, push]) ok ih

theorem Steps.accept (h : Steps k j x) {v : Object n Key Atom s}
    (endAt : next x = .finished v) (fr : Frame n Key Atom s b) :
    Steps k (.chain j fr) (accept fr v) :=
  (h.chain fr).append (.step (l := .ordinary) (by rw [next, endAt, push]) (Nat.zero_le _) .here)

theorem Steps.route (h : Steps k j x) {m : Occurrence n Key} {d : Atom} {f : Atom → Job n Key Atom s}
    (endAt : next x = .request m d f) (fr : Frame n Key Atom s b) :
    Steps k (.chain j fr) (route m d f fr) :=
  (h.chain fr).append (.step (l := .ordinary) (by rw [next, endAt, push]) (Nat.zero_le _) .here)

end

/-- A machine run realizing the given finite tree, including *all*
branches of each request. Replies carry no proof of typing here. -/
inductive Realizes (k : Nat) (p : Object n Key Atom s → Val n Key Atom s → Prop) :
    Job n Key Atom s → Result n Key Atom s → Prop
  | cut : Steps k j x → next x = .step (.unfoldAt k) y → Realizes k p j stop
  | value : Steps k j x → next x = .finished v → p v w → Realizes k p j (done w)
  | request {f : Atom → Job n Key Atom s} {g : Atom → Result n Key Atom s} :
      Steps k j x → next x = .request m d f →
      (∀ z, Realizes k p (f z) (g z)) → Realizes k p j (.request m d g)

variable {j x y : Job n Key Atom s} {l : Label}
variable {p : Object n Key Atom s → Val n Key Atom s → Prop}
  {q : Object n Key Atom b → Val n Key Atom b → Prop} {t : Result n Key Atom s}

theorem Realizes.prepend (front : Steps k j x) (h : Realizes k p x t) :
    Realizes k p j t := by
  cases h with
  | cut path step => exact .cut (front.append path) step
  | value path result rel => exact .value (front.append path) result rel
  | request path req rest => exact .request (front.append path) req rest

theorem Realizes.ordinary (step : next j = .step .ordinary x) (h : Realizes k p x t) :
    Realizes k p j t :=
  h.prepend (.step step (Nat.zero_le _) .here)

theorem Realizes.returned {v : Object n Key Atom s} {w : Val n Key Atom s} (rel : p v w) :
    Realizes k p (.value v) (done w) := .value .here rfl rel

theorem Realizes.bind (h : Realizes k p j t) (fr : Frame n Key Atom s b)
    (g : Val n Key Atom s → Result n Key Atom b)
    (ret : ∀ v w, p v w → Realizes k q (accept fr v) (g w))
    (fwd : ∀ m d f, route m d f fr = .ask m d (fun z => .chain (f z) fr)) :
    Realizes k q (.chain j fr) (thenDo t g) := by
  induction h with
  | cut path stop => exact .cut (path.chain fr) (by rw [next, stop, push])
  | value path endAt rel => exact (ret _ _ rel).prepend (path.accept endAt fr)
  | request path req _ ih =>
    have seen := path.route req fr
    rw [fwd] at seen
    exact .request seen rfl ih

theorem Realizes.boundary (h : Realizes k p j t) (bd : Boundary n Key) :
    Realizes k p (.chain j (.boundary bd)) (t.mapRequests bd.transform) := by
  induction h with
  | cut path stop => exact .cut (path.chain _) (by rw [next, stop, push])
  | value path endAt rel => exact .value (path.accept endAt _) rfl rel
  | request path req _ ih => exact .request (path.route req _) rfl ih

theorem Realizes.handle (h : Realizes k p j t) (key : Key)
    (ret : Expr n Key Atom (s :: Γ) b)
    (arm : Expr n Key Atom (.atom :: .arrow .atom s :: Γ) b)
    (env : Store n Key Atom Γ)
    (r : Val n Key Atom s → Result n Key Atom b)
    (op : Occurrence n Key → Atom → (Atom → Result n Key Atom s) → Result n Key Atom b)
    (onRet : ∀ v w, p v w → Realizes k q (.eval ret (extend (.value v) env)) (r w))
    (onOp : ∀ m d f g, (∀ z, Realizes k p (f z) (g z)) →
      Realizes k q (.eval arm (extend (.value (.atom d)) (extend (.value (.resume f)) env)))
        (op m d g)) :
    Realizes k q (.chain j (.handle key ret arm env))
      (Computation.shallowHandle [key] (continueWith r) op t) := by
  induction h with
  | cut path stop => exact .cut (path.chain _) (by rw [next, stop, push])
  | value path endAt rel => exact (onRet _ _ rel).prepend (path.accept endAt (.handle key ret arm env))
  | request path req rest ih =>
    have seen := path.route req (.handle key ret arm env)
    rw [route] at seen
    rw [Computation.shallowHandle]
    split
    · rename_i capture
      rw [ite_eq_left capture] at seen
      exact (onOp _ _ _ _ rest).prepend seen
    · rename_i pass
      rw [ite_eq_right pass] at seen
      exact .request seen rfl ih

/-- A base value agrees literally, a product componentwise, and a
closure on every related suspended argument. No inspection of the
identity of a host function is used. -/
def Matches (k : Nat) : (s : Shape) → Object n Key Atom s → Val n Key Atom s → Prop
  | .atom, .atom x, y => x = y
  | .pair a b, .pair x y, w => Matches k a x w.1 ∧ Matches k b y w.2
  | .arrow a b, f, g =>
    ∀ x t, Realizes k (Matches k a) x t → Realizes k (Matches k b) (call f x) (g t)

def Agrees (k : Nat) (env : Store n Key Atom Γ) (ρ : Env (Result n Key Atom) Γ) :=
  ∀ {s} (i : Var Γ s), Realizes k (Matches k s) (env i) (ρ i)

variable {env : Store n Key Atom Γ} {ρ : Env (Result n Key Atom) Γ}

theorem Agrees.extend (h : Agrees k env ρ) (arg : Realizes k (Matches k s) j t) :
    Agrees k (extend j env) (Env.cons t ρ) := by
  intro _ i
  cases i with
  | here => exact arg
  | there i => exact h i

theorem resume_matches {f : Atom → Job n Key Atom a} {g : Atom → Result n Key Atom a}
    (reply : ∀ z, Realizes k (Matches k a) (f z) (g z)) :
    Matches k (.arrow .atom a) (.resume f) (fun t => thenDo t g) := by
  intro j t h
  refine h.bind (.resume f) g ?_ (fun _ _ _ => rfl)
  intro v x same
  cases v with
  | atom z =>
    change z = x at same
    subst x
    exact reply z

theorem eval_realizes (e : Expr n Key Atom Γ s) (agree : Agrees k env ρ) :
    Realizes k (Matches k s) (.eval e env) (PartialEvaluation.run ρ e) := by
  induction e
  all_goals rw [PartialEvaluation.run]
  all_goals refine Realizes.ordinary (by rw [next]) ?_
  all_goals rw [enter]
  case var i => exact agree i
  case lit => exact .returned rfl
  case lam ih =>
    apply Realizes.returned
    intro x t arg
    exact ih (agree.extend arg)
  case app ihf ihx =>
    apply (ihf agree).bind
    · intro f g rel
      exact rel _ _ (ihx agree)
    · intros; rfl
  case pair ihx ihy =>
    apply (ihx agree).bind
    · intro x u hx
      apply (ihy agree).bind
      · intro y v hy
        exact .returned ⟨hx, hy⟩
      · intros; rfl
    · intros; rfl
  case fst ih =>
    apply (ih agree).bind
    · intro v p same
      cases v
      exact .returned same.1
    · intros; rfl
  case snd ih =>
    apply (ih agree).bind
    · intro v p same
      cases v
      exact .returned same.2
    · intros; rfl
  case letE ihx ihb =>
    apply (ihx agree).bind
    · intro v w rel
      exact ihb (agree.extend (.returned rel))
    · intros; rfl
  case request ih =>
    apply (ih agree).bind
    · intro v w rel
      cases v with
      | atom d =>
        change d = w at rel
        subst w
        exact .request .here rfl (fun _ => .returned rfl)
    · intros; rfl
  case boundary ih => exact (ih agree).boundary _
  case handler ihx ihr iho =>
    apply (ihx agree).handle
    · intro v w rel
      exact ihr (agree.extend (.returned rel))
    · intro _ d f g rest
      exact iho (Agrees.extend (agree.extend (.returned (resume_matches rest)))
        (.returned (s := .atom) (v := .atom d) rfl))
  case widen ih => exact ih agree

theorem fix_realizes (rhs : Expr n Key Atom (a :: Γ) a) (agree : Agrees k env ρ)
    (depth remaining : Nat) (budget : depth + remaining = k) :
    Realizes k (Matches k a) (.fix depth rhs env) (RecursiveExecution.unroll ρ rhs remaining) := by
  induction remaining generalizing depth with
  | zero =>
    have eq : depth = k := budget
    subst depth
    exact .cut .here rfl
  | succ r ih =>
    rw [RecursiveExecution.unroll]
    have enough : (Label.unfoldAt depth).required ≤ k := by
      rw [Label.required]
      omega
    exact (eval_realizes rhs (agree.extend (ih (depth + 1) (by omega)))).prepend
      (.step rfl enough .here)

theorem code_realizes (program : Code n Key Atom Γ s) (agree : Agrees k env ρ) :
    Realizes k (Matches k s) (.code program env) (RecursiveExecution.run k ρ program) := by
  induction program with
  | finish e => exact .ordinary rfl (eval_realizes e agree)
  | group rhs tail ih =>
    rw [RecursiveExecution.run]
    refine Realizes.ordinary (by rw [next]) ?_
    apply (fix_realizes rhs agree 0 k (Nat.zero_add _)).bind
    · intro v w rel
      exact ih (agree.extend (.returned rel))
    · intros; rfl

/-- Closed adequacy needs neither an assumption about external functions
nor any typing or termination premise. -/
theorem realizes (program : Code n Key Atom [] s) (k : Nat) :
    Realizes k (Matches k s) (start program) (RecursiveExecution.run k Env.nil program) :=
  code_realizes program (fun i => nomatch i)

/-- Walks that stay within the given comparison depth. No bound is
imposed on the number of internal reductions, requests, or resumptions. -/
inductive Path (k : Nat) : Job n Key Atom s → List (Exchange n Key Atom) → Job n Key Atom s → Prop
  | here : Path k state [] state
  | step : next state = .step label state' → label.required ≤ k →
      Path k state' history final → Path k state history final
  | answer {e : Exchange n Key Atom} {f : Atom → Job n Key Atom s} :
      next state = .request e.mark e.payload f →
      Path k (f e.reply) history final → Path k state (e :: history) final

variable {log : List (Exchange n Key Atom)}

theorem Path.walk (h : Path k j log x) : Walk j log x := by
  induction h with
  | here => exact .here
  | step actual _ _ ih => exact .step actual ih
  | answer req _ ih => exact .answer req ih

theorem Path.before (head : Steps k j x) (tail : Path k x log y) : Path k j log y := by
  induction head with
  | here => exact tail
  | step actual ok _ ih => exact .step actual ok (ih tail)

theorem Path.after (head : Path k j log x) (tail : Steps k x y) : Path k j log y := by
  induction head with
  | here => exact Path.before tail .here
  | step actual ok _ ih => exact .step actual ok (ih tail)
  | answer req _ ih => exact .answer req (ih tail)

theorem Path.replay (h : Path k j log x) : Replay (view k j) log (view k x) := by
  induction h with
  | here => exact .done
  | step actual ok _ ih =>
    rw [view_step actual ok]
    exact ih
  | answer req _ ih =>
    rw [← inspect_next, req, inspect]
    exact .step ih

theorem Walk.bounded (h : Walk j log x) : ∃ k₀, ∀ m ≥ k₀, Path m j log x := by
  induction h with
  | here => exact ⟨0, fun _ _ => .here⟩
  | @step _ label _ _ _ actual _ ih =>
    obtain ⟨i, rest⟩ := ih
    exact ⟨max i label.required, fun k hk => .step actual (by omega) (rest k (by omega))⟩
  | answer req _ ih =>
    obtain ⟨i, rest⟩ := ih
    exact ⟨i, fun k hk => .answer req (rest k hk)⟩

theorem Realizes.replay {t' : Result n Key Atom s}
    (h : Realizes k p j t) (seen : Replay t log t') :
    ∃ x, Path k j log x ∧ Realizes k p x t' := by
  induction seen generalizing j with
  | done => exact ⟨j, .here, h⟩
  | @step _ _ e _ _ ih =>
    cases h with
    | request path req rest =>
      obtain ⟨x, tail, hx⟩ := ih (rest e.reply)
      exact ⟨x, Path.before path (.answer req tail), hx⟩

/-- The endpoint of a comparison. A cut has to name an actual transition,
whose target is another state of the unbounded machine. Returned closures
and pending continuations are compared at this same depth. -/
def Endpoint (k : Nat) (j : Job n Key Atom s) : Result n Key Atom s → Prop
  | .pure none => ∃ y, next j = .step (.unfoldAt k) y
  | .pure (some w) => ∃ v, next j = .finished v ∧ read k v = w
  | .request m d g => ∃ f, next j = .request m d f ∧ ∀ z, view k (f z) = g z

theorem Endpoint.view_eq (h : Endpoint k j t) : view k j = t := by
  rw [← inspect_next]
  cases t with
  | pure o =>
    cases o with
    | none =>
      obtain ⟨_, expand⟩ := h
      rw [expand, inspect, Label.required, ite_eq_right (Nat.not_succ_le_self _)]
      rfl
    | some _ =>
      obtain ⟨_, ret, rfl⟩ := h
      rw [ret, inspect]
      rfl
  | request =>
    obtain ⟨f, req, same⟩ := h
    rw [req, inspect, funext same]

theorem Realizes.endpoint (h : Realizes k p j t) (same : view k j = t) :
    ∃ x, Steps k j x ∧ Endpoint k x t := by
  cases h with
  | cut path expand => exact ⟨_, path, _, expand⟩
  | value path ret _ =>
    rw [path.equal, ← inspect_next, ret, inspect, done, done] at same
    exact ⟨_, path, _, ret, Option.some.inj (Computation.pure.inj same)⟩
  | request path req _ =>
    rw [path.equal, ← inspect_next, req, inspect] at same
    exact ⟨_, path, _, req, congrFun (Computation.request.inj same).2.2⟩

omit [DecidableEq Key] in
private theorem replies {t' : Result n Key Atom s} (h : Replay t log t') :
    RecursiveExecution.follow (log.map Exchange.reply) t = t' := by
  induction h with
  | done => rfl
  | step _ ih => exact ih

theorem Realizes.replay_iff (h : Realizes k p j (view k j)) :
    Replay (view k j) log t ↔ ∃ x, Path k j log x ∧ Endpoint k x t := by
  constructor
  · intro seen
    obtain ⟨x, path, hx⟩ := h.replay seen
    have same := (replies path.replay).symm.trans (replies seen)
    obtain ⟨y, last, reached⟩ := hx.endpoint same
    exact ⟨y, path.after last, reached⟩
  · rintro ⟨x, path, reached⟩
    rw [← reached.view_eq]
    exact path.replay

/-- Bidirectional correspondence after any number of actual exchanges.
In particular, specializing the endpoint to `stop` exposes a recursive
redex and its successor, never a dead end. -/
theorem replay_iff (program : Code n Key Atom [] s) (k : Nat) :
    Replay (RecursiveExecution.run k Env.nil program) log t ↔
      ∃ x, Path k (start program) log x ∧ Endpoint k x t := by
  have h := realizes program k
  rw [← view_start] at h ⊢
  exact h.replay_iff

theorem Realizes.after_step (h : Realizes k p j t)
    (step : next j = .step l x) (ok : l.required ≤ k) : Realizes k p x t := by
  cases h with
  | cut path last =>
    cases path with
    | here =>
      rw [step] at last
      cases last
      exact False.elim (Nat.not_succ_le_self _ ok)
    | step fst _ rest => rw [step] at fst; cases fst; exact .cut rest last
  | value path last rel =>
    cases path with
    | here => rw [step] at last; contradiction
    | step fst _ rest => rw [step] at fst; cases fst; exact .value rest last rel
  | request path last resp =>
    cases path with
    | here => rw [step] at last; contradiction
    | step fst _ rest => rw [step] at fst; cases fst; exact .request rest last resp

theorem Realizes.after_request (h : Realizes k p j (view k j))
    {m : Occurrence n Key} {d : Atom} {f : Atom → Job n Key Atom s}
    (req : next j = .request m d f) (z : Atom) : Realizes k p (f z) (view k (f z)) := by
  rw [← inspect_next, req, inspect] at h
  cases h with
  | request path last resp =>
    cases path with
    | here => rw [req] at last; cases last; exact resp z
    | step fst => rw [req] at fst; contradiction

theorem Path.realizes (path : Path k j log x) (h : Realizes k p j (view k j)) :
    Realizes k p x (view k x) := by
  induction path with
  | here => exact h
  | step actual enough _ ih =>
    apply ih
    rw [← view_step actual enough]
    exact h.after_step actual enough
  | answer req _ ih => exact ih (h.after_request req _)

/-- Arbitrarily many ordinary machine steps, *without* external input.
Each successor requires a real transition, not a larger proof budget. -/
def Runs : Nat → Job n Key Atom s → Prop
  | 0, _ => True
  | m+1, z => ∃ label z', next z = .step label z' ∧ Runs m z'

def Infinite (j : Job n Key Atom s) := ∀ m, Runs m j

theorem Infinite.advance (inf : Infinite j) (step : next j = .step l x) : Infinite x := by
  intro m
  obtain ⟨_, _, actual, rest⟩ := inf (m+1)
  rw [step] at actual
  cases actual
  exact rest

theorem Steps.infinite (h : Steps k j x) (inf : Infinite j) : Infinite x := by
  induction h with
  | here => exact inf
  | step actual _ _ ih => exact ih (inf.advance actual)

theorem Realizes.stop_of_infinite (h : Realizes k p j t) (inf : Infinite j) : t = stop := by
  cases h with
  | cut => rfl
  | value path last _ | request path last _ =>
    obtain ⟨_, _, step, _⟩ := path.infinite inf 1
    rw [step] at last
    contradiction

theorem infinite_of_stop (cuts : ∃ i, ∀ k ≥ i, view k j = stop) : Infinite j := by
  intro m
  induction m generalizing j with
  | zero => trivial
  | succ m ih =>
    obtain ⟨i, cuts⟩ := cuts
    have silent := cuts i (Nat.le_refl _)
    rw [← inspect_next] at silent
    cases h : next j with
    | finished | request => rw [h, inspect] at silent; cases silent
    | step l x =>
      refine ⟨l, x, h, ih ⟨max i l.required, fun k enough => ?_⟩⟩
      rw [← view_step h (by omega)]
      exact cuts k (by omega)

/-- The same equivalence holds *after* any finite interaction and at
internal states. The cutoff required to reach the state may depend on
the history. -/
theorem Walk.infinite_iff (h : Walk j log x)
    (total : ∀ k, Realizes k (Matches k s) j (view k j)) :
    Infinite x ↔ ∃ i, ∀ k ≥ i, view k x = stop := by
  obtain ⟨i, path⟩ := h.bounded
  exact ⟨fun inf => ⟨i, fun k hk => ((path k hk).realizes (total k)).stop_of_infinite inf⟩,
    infinite_of_stop⟩

theorem infinite_iff (program : Code n Key Atom [] s) :
    Infinite (start program) ↔ ∀ k, RecursiveExecution.run k Env.nil program = stop := by
  refine ⟨fun inf k => (realizes program k).stop_of_infinite inf, ?_⟩
  exact fun cuts => infinite_of_stop ⟨0, fun k _ => (view_start k program).trans (cuts k)⟩

end Yulang.UnifiedInference.SequentialExecution
