import Yulang.WindowSimulation
import Yulang.SequentialLink

/-!
# Linking the window machine to every observation of a checked program

Any job can be loaded, including a dictionary-linked client with
higher-order arguments. Reference steps through ordinary frames during
dispatch are absorbed by the same window state. Unfolding labels and
all externally consumed answers are preserved. An infinite silent run
on either side requires arbitrarily many actual internal transitions.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows

open Directed OperationalTyping
open RecursiveExecution (Replay Exchange Permitted)
open RecursiveExecution.Limit (Event event)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom : Type} {s : Shape}

mutual
def load {s : Shape} : Job n Key Atom s → Work n Key Atom s
  | .value v => .value (loadValue v)
  | .ask m d f => .ask m d (.capture (fun z => load (f z)) .empty)
  | .eval e env => .eval e (fun i => load (env i))
  | .fix depth rhs env => .fix depth rhs (fun i => load (env i))
  | .code p env => .code p (fun i => load (env i))
  | .chain j fr => loadFrame fr (load j)

def loadValue {s : Shape} : Object n Key Atom s → Item n Key Atom s
  | .atom z => .atom z
  | .pair x y => .pair (loadValue x) (loadValue y)
  | .closure body env => .closure body (fun i => load (env i))
  | .resume f => .resume (.capture (fun z => load (f z)) .empty)

def loadFrame {a b : Shape} : Frame n Key Atom a b → Work n Key Atom a → Work n Key Atom b
  | .apply arg, j => .frame j (.apply (load arg))
  | .left r, j => .frame j (.left (load r))
  | .right l, j => .frame j (.right (loadValue l))
  | .fst, j => .frame j .fst
  | .snd, j => .frame j .snd
  | .letE body env, j => .frame j (.letE body (fun i => load (env i)))
  | .emit key, j => .frame j (.emit key)
  | .boundary bd, j => .seal j (.boundary bd)
  | .handle key ret arm env, j => .seal j (.handle key ret arm (fun i => load (env i)))
  | .resume f, j => .frame j (.resume (.capture (fun z => load (f z)) .empty))
  | .group tail env, j => .frame j (.group tail (fun i => load (env i)))
end

theorem load_exact (j : Job n Key Atom s) : (load j).root = j := by
  induction j using Job.rec
    (motive_2 := fun _ v => (loadValue v).obj = v)
    (motive_3 := fun _ _ fr => ∀ w, (loadFrame fr w).root = .chain w.root fr)
  all_goals intros
  all_goals try rfl
  all_goals simp only [load, loadValue, loadFrame, Work.root, Item.obj, Plain.action, Wall.wrap,
    Shot.cont, Saved.wrap, *]

def initial (j : Job n Key Atom s) : State n Key Atom s := .focus (load j) (.last .empty)

theorem initial_exact (j : Job n Key Atom s) : (initial j).erase = j := load_exact j

def respond (k : Shot n Key Atom s) (z : Atom) := k.reply z (.last .empty)

theorem reply_exact (k : Shot n Key Atom s) (z : Atom) : (respond k z).erase = k.cont z :=
  erase_reply _ _ _

variable [DecidableEq Key] {k : Nat} {x y : State n Key Atom s} {j u : Job n Key Atom s}
  {log : List (Exchange n Key Atom)} {e : Option (Event n Key Atom s)}

/-- At a comparison bound, the label of an actual recursive transition
is checked. Neither dispatch nor the stepping function checks it. -/
inductive Travel (k : Nat) : State n Key Atom s → List (Exchange n Key Atom) →
    State n Key Atom s → Prop
  | here : Travel k st [] st
  | step : step st = .step label st' → label.required ≤ k →
      Travel k st' history last → Travel k st history last
  | answer {e : Exchange n Key Atom} {shot : Shot n Key Atom s} :
      step st = .request e.mark e.payload shot →
      Travel k (respond shot e.reply) history last → Travel k st (e :: history) last

/-- Relate an intermediate reference state in a dispatch to the
window machine about to complete it. The equality in Refines includes
every continuation, closure, payload, weight and target state. -/
def Represents (x : State n Key Atom s) (j : Job n Key Atom s) := Refines j (step x)

theorem Represents.restore (x : State n Key Atom s) : Represents x x.erase := simulate x

theorem Represents.answer (k : Shot n Key Atom s) (z : Atom) :
    Represents (respond k z) (k.cont z) := by
  rw [← reply_exact]
  exact simulate _

theorem Represents.move {l : Label} (h : Represents x j) (go : next j = .step l u) :
    (l = .ordinary ∧ Represents x u) ∨
      (∃ y, step x = .step l y ∧ Represents y u) := by
  obtain ⟨mid, front, hit⟩ := h
  cases front with
  | here =>
    rw [go] at hit
    cases actual : step x <;> rw [actual] at hit <;> cases hit
    exact .inr ⟨_, rfl, simulate _⟩
  | @step _ label _ _ actual ok tail =>
    rw [go] at actual
    cases actual
    cases l with
    | ordinary => exact .inl ⟨rfl, mid, tail, hit⟩
    | unfoldAt d => exact False.elim (Nat.not_succ_le_zero d ok)

theorem Represents.request (h : Represents x j)
    {m : Occurrence n Key} {d : Atom} {f : Atom → Job n Key Atom s}
    (showing : next j = .request m d f) :
    ∃ shot, step x = .request m d shot ∧ shot.cont = f := by
  obtain ⟨mid, front, hit⟩ := h
  cases front with
  | here =>
    rw [showing] at hit
    cases actual : step x <;> rw [actual] at hit <;> cases hit
    exact ⟨_, rfl, rfl⟩
  | step actual => rw [showing] at actual; contradiction

theorem Represents.finished (h : Represents x j)
    {v : Object n Key Atom s} (endAt : next j = .finished v) :
    ∃ obj, step x = .finished obj ∧ obj.obj = v := by
  obtain ⟨mid, front, hit⟩ := h
  cases front with
  | here =>
    rw [endAt] at hit
    cases actual : step x <;> rw [actual] at hit <;> cases hit
    exact ⟨_, rfl, rfl⟩
  | step actual => rw [endAt] at actual; contradiction

theorem Represents.path (h : Represents x j) (path : Path k j log u) :
    ∃ y, Travel k x log y ∧ Represents y u := by
  induction path generalizing x with
  | here => exact ⟨_, .here, h⟩
  | step go ok _ ih =>
    rcases h.move go with ⟨_, same⟩ | ⟨y, step, moved⟩
    · exact ih same
    obtain ⟨z, steps, last⟩ := ih moved
    exact ⟨_, .step step ok steps, last⟩
  | @answer _ _ _ e f req _ ih =>
    obtain ⟨shot, chosen, rfl⟩ := h.request req
    obtain ⟨z, steps, last⟩ := ih (Represents.answer shot e.reply)
    exact ⟨_, .answer chosen steps, last⟩

theorem frames_at (h : Steps 0 j u) (k : Nat) : Steps k j u := by
  induction h with
  | here => exact .here
  | step actual ok _ ih => exact .step actual (Nat.le_trans ok (Nat.zero_le k)) ih

theorem Travel.path (tr : Travel k x log y) (h : Represents x j) :
    ∃ u, Path k j log u ∧ Represents y u := by
  induction tr generalizing j with
  | here => exact ⟨_, .here, h⟩
  | @step _ _ state _ _ go ok _ ih =>
    obtain ⟨mid, front, hit⟩ := h
    rw [go] at hit
    obtain ⟨u, path, last⟩ := ih (Represents.restore state)
    exact ⟨u, Path.before (frames_at front k) (.step hit ok path), last⟩
  | @answer _ _ _ e shot req _ ih =>
    obtain ⟨mid, front, hit⟩ := h
    rw [req] at hit
    obtain ⟨u, path, last⟩ := ih (Represents.answer shot e.reply)
    exact ⟨u, Path.before (frames_at front k) (.answer hit path), last⟩

def Output (k : Nat) (x : State n Key Atom s) : Option (Event n Key Atom s) → Prop
  | none => ∃ y, step x = .step (.unfoldAt k) y
  | some (.result data) =>
      ∃ v, step x = .finished v ∧ RecursiveExecution.Limit.read s (read 0 v.obj) = data
  | some (.request m d) => ∃ shot, step x = .request m d shot

theorem Represents.output (h : Represents x j) (seen : TypedRun.Reports k j e) :
    Output k x e := by
  cases e with
  | none =>
    obtain ⟨_, redex⟩ := seen
    rcases h.move redex with ⟨impossible, _⟩ | ⟨y, go, _⟩
    · cases impossible
    · exact ⟨y, go⟩
  | some ev =>
    cases ev with
    | result data =>
      obtain ⟨v, ending, eq⟩ := seen
      obtain ⟨obj, done, rfl⟩ := h.finished ending
      exact ⟨obj, done, eq⟩
    | request =>
      obtain ⟨_, req⟩ := seen
      obtain ⟨shot, matched, _⟩ := h.request req
      exact ⟨shot, matched⟩

theorem Represents.report (h : Represents x j) (seen : Output k x e) :
    ∃ u, Steps k j u ∧ TypedRun.Reports k u e := by
  obtain ⟨mid, front, hit⟩ := h
  refine ⟨_, frames_at front k, ?_⟩
  cases e with
  | none =>
    obtain ⟨_, go⟩ := seen
    rw [go] at hit
    exact ⟨_,hit⟩
  | some ev =>
    cases ev with
    | result =>
      obtain ⟨v, done, eq⟩ := seen
      rw [done] at hit
      exact ⟨_,hit,eq⟩
    | request =>
      obtain ⟨_, req⟩ := seen
      rw [req] at hit
      exact ⟨_,hit⟩

theorem Represents.events (h : Represents x j) :
    (∃ u, Path k j log u ∧ TypedRun.Reports k u e) ↔
      ∃ y, Travel k x log y ∧ Output k y e := by
  constructor
  · rintro ⟨u, path, visible⟩
    obtain ⟨y, travel, valid⟩ := h.path path
    exact ⟨y, travel, valid.output visible⟩
  · rintro ⟨y, travel, visible⟩
    obtain ⟨u, path, valid⟩ := travel.path h
    obtain ⟨last, more, shown⟩ := valid.report visible
    exact ⟨last, path.after more, shown⟩

/-- There is no externally imposed depth limit in this observation.
The witness k is a bound on the labels of an actual finite path. -/
theorem Represents.visible (h : Represents x j) (ev : Event n Key Atom s) :
    (∃ u, Walk j log u ∧ TypedRun.Reports 0 u (some ev)) ↔
      ∃ y k, Travel k x log y ∧ Output 0 y (some ev) := by
  constructor
  · rintro ⟨u, walk, showAt⟩
    obtain ⟨k, path⟩ := walk.bounded
    obtain ⟨y, reached, last⟩ := h.path (path k (Nat.le_refl k))
    exact ⟨y, k, reached, last.output showAt⟩
  · rintro ⟨y, k, reached, showAt⟩
    obtain ⟨u, path, last⟩ := reached.path h
    obtain ⟨v, front, endAt⟩ := last.report showAt
    exact ⟨v, (path.after (frames_at front k)).walk, endAt⟩

/-- A silent prefix of the window machine. Its length counts calls to
the actual stepping function, never just increments of a bound. -/
def Running : Nat → State n Key Atom s → Prop
  | 0, _ => True
  | m + 1, x => ∃ l y, step x = .step l y ∧ Running m y

def Forever (x : State n Key Atom s) := ∀ m, Running m x

theorem shorter {m : Nat} (h : Runs (m + 1) j) : Runs m j := by
  induction m generalizing j with
  | zero => trivial
  | succ m ih =>
    obtain ⟨l, after, go, tail⟩ := h
    exact ⟨l, after, go, ih tail⟩

theorem runs_before {m : Nat} (path : Steps k j u) (tail : Runs m u) : Runs m j := by
  induction path with
  | here => exact tail
  | step go _ _ ih => exact shorter (m := m) ⟨_, _, go, ih tail⟩

/-- No silent divergence can be introduced by the new representation.
Each fast step accounts for at least one real reference transition. -/
theorem Represents.running (h : Represents x j) {m : Nat} (steps : Running m x) :
    Runs m j := by
  induction m generalizing j x with
  | zero => trivial
  | succ m ih =>
    obtain ⟨mid, front, hit⟩ := h
    obtain ⟨l, y, go, later⟩ := steps
    rw [go] at hit
    exact runs_before front ⟨l, y.erase, hit, ih (simulate y) later⟩

theorem Represents.infinite (h : Represents x j) (inf : Infinite j) : Forever x := by
  intro m
  induction m generalizing j x with
  | zero => trivial
  | succ m ih =>
    obtain ⟨mid, front, hit⟩ := h
    have live := front.infinite inf
    obtain ⟨l, _, go, _⟩ := live 1
    rw [go] at hit
    cases actual : step x <;> rw [actual] at hit <;> cases hit
    exact ⟨_, _, actual, ih (simulate _) (live.advance go)⟩

theorem Represents.forever (h : Represents x j) : Forever x ↔ Infinite j :=
  ⟨fun inf m => h.running (inf m), h.infinite⟩

theorem ready (j : Job n Key Atom s) : Represents (initial j) j := by
  have h := Represents.restore (initial j)
  rw [initial_exact] at h
  exact h

variable {api : OperationPackets.Interface n Key Atom} {c : CoreComp n Key}
  {seq : Nat → PartialEvaluation.Result n Key Atom s}

/-- For the very same signed protocol and finite histories as the
linked evaluator. Even the absence of an event has a concrete cause. -/
theorem events (cert : Linked.Adequate api c j seq) (perm : Permitted api log)
    (k : Nat) (e : Option (Event n Key Atom s)) :
    (∃ t, Replay (seq k) log t ∧ event t = e) ↔
      ∃ y, Travel k (initial j) log y ∧ Output k y e :=
  (cert.events perm k e).trans (ready j).events

theorem cut_iff (cert : Linked.Adequate api c j seq) (perm : Permitted api log) (k : Nat) :
    Replay (seq k) log PartialEvaluation.stop ↔
      ∃ y, Travel k (initial j) log y ∧ ∃ z, step y = .step (.unfoldAt k) z :=
  (cert.cut_iff perm k).trans ((ready j).events (e := none))

theorem infinite_after (cert : Linked.Adequate api c j seq) (perm : Permitted api log)
    (reached : Travel k (initial j) log y) :
    Forever y ↔ ∃ i, ∀ m ≥ i, Replay (seq m) log PartialEvaluation.stop := by
  obtain ⟨u, path, h⟩ := reached.path (ready j)
  exact h.forever.trans (cert.infinite_after path.walk perm)

/-- At actual window boundaries there is also a path between the
*exact* erasures, independent of the type relation. -/
theorem Travel.erase (reached : Travel k x log y) : Path k x.erase log y.erase := by
  induction reached with
  | here => exact .here
  | @step state _ _ _ _ go ok _ ih =>
    obtain ⟨mid, front, hit⟩ := simulate state
    rw [go] at hit
    exact Path.before (frames_at front k) (.step hit ok ih)
  | @answer state _ _ _ _ req _ ih =>
    obtain ⟨mid, front, hit⟩ := simulate state
    rw [req] at hit
    rw [reply_exact] at ih
    exact Path.before (frames_at front k) (.answer hit ih)

open TypedRun (Executes Related)
open PartialEvaluation (Result done)

abbrev Holds (k : Nat) (api : OperationPackets.Interface n Key Atom) (c : CoreComp n Key)
    (x : State n Key Atom s) (t : Result n Key Atom s) := Executes k api c x.erase t

variable {t : Result n Key Atom s}

theorem holds (cert : Linked.Adequate api c j seq) (k : Nat) :
    Holds k api c (initial j) (seq k) := by
  unfold Holds
  rw [initial_exact]
  exact cert k

theorem preserve (base : Holds k api c x t) (reached : Travel k x log y)
    (perm : Permitted api log) :
    ∃ u, Replay t log u ∧ Holds k api c y u :=
  base.path reached.erase perm

/-- The original higher-order relation holds of a returned closure,
including its behavior on further arguments. -/
theorem result (base : Holds k api c x t) {v : Item n Key Atom s}
    (doneAt : step x = .finished v) :
    ∃ w, t = done w ∧ Related k api c.1 s v.obj w := by
  obtain ⟨mid, front, hit⟩ := simulate x
  rw [doneAt, Pulse.erase] at hit
  cases base.after (frames_at front k) with
  | value path endAt rel =>
    cases path with
    | here => rw [hit] at endAt; cases endAt; exact ⟨_, rfl, rel⟩
    | step go => rw [hit] at go; contradiction
  | cut path bad | request path bad =>
    cases path with
    | here => rw [hit] at bad; contradiction
    | step go => rw [hit] at go; contradiction

/-- Each reply is independent. The same shot may be answered repeatedly
with distinct well-typed packets. -/
theorem request (base : Holds k api c x t)
    {m : Occurrence n Key} {d : Atom} {shot : Shot n Key Atom s}
    (out : step x = .request m d shot) :
    ∃ g, t = .request m d g ∧ c.2 m ∧
      OperationPackets.Fits (api.input m.key) (api.describe d) ∧
      ∀ z, OperationPackets.Fits (api.output m.key) (api.describe z) →
        Holds k api c (respond shot z) (g z) := by
  obtain ⟨mid, front, hit⟩ := simulate x
  rw [out, Pulse.erase] at hit
  cases base.after (frames_at front k) with
  | request path req mem ok rest =>
    cases path with
    | here =>
      rw [hit] at req
      cases req
      refine ⟨_, rfl, mem, ok, fun z hz => ?_⟩
      unfold Holds
      rw [reply_exact]
      exact rest z hz
    | step go => rw [hit] at go; contradiction
  | cut path bad | value path bad =>
    cases path with
    | here => rw [hit] at bad; contradiction
    | step go => rw [hit] at go; contradiction

/-- Calling a returned value uses the window representation directly.
This includes resumption objects and the captured suspended windows. -/
def invoke {a b : Shape} (v : Item n Key Atom (.arrow a b)) (argument : Work n Key Atom a) :=
  runPlain (.apply argument) v (.last .empty)

theorem apply_result {a b : Shape} {v : Item n Key Atom (.arrow a b)}
    {g : PartialEvaluation.Val n Key Atom (.arrow a b)} {arg : Work n Key Atom a}
    {u : Result n Key Atom a} {left right : CoreComp n Key}
    (fn : Related k api (.arrow left.1 left.2 right.1 right.2) (.arrow a b) v.obj g)
    (input : Holds k api left (.focus arg (.last .empty)) u) :
    Holds k api right (invoke v arg) (g u) := by
  unfold Holds invoke
  rw [erase_plain]
  exact fn _ _ input

end Yulang.UnifiedInference.SequentialExecution.Windows
