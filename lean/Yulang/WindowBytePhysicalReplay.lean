import Yulang.WindowBytePhysicalTrace

/-!
# The public replay check against the physical machine

`checked_start` needs only the loaded program, global table, arguments,
schedule and report. No extra invariant from the user is needed.
`checked_iff` also handles live array states and already represented
higher-order feeds. `certified` includes the cost bound and observations.
A report determines the measured log for the given inputs and schedule.
It does not determine opaque code or resume pointers from their tags.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace

open Image (Word)
open Replay (Measurement Seen)
open Byte (PC)

variable {n : Nat} {Key α : Type}

/-- Code and slots are already loaded. Only the arguments supplied by
the outside world need importing. Use `start_related` to reuse ready
physical values without any conversion. -/
def start (R : Runtime n Key) (p : PC n Key Word) (args : Env n Key) :
    State n Key := ⟨.code p (R.globals ++ args),.empty⟩

theorem start_related (R : Runtime n Key) (p : PC n Key Word)
    {xs : Env n Key} {ys : Bytecode.Env n Key} (args : Agreement xs ys) :
    Related (start R p xs) (Replay.start R.table p ys) := by
  have env : Agreement (R.globals ++ xs) (R.table.globals ++ ys) := by
    rw [R.installed]
    exact (globals R.table).append args
  refine ⟨⟨.code env.1,.empty⟩,?_⟩
  have same := (Agreement.code p env).2
  simp [start,Replay.start,State.read,Storage.Stack.empty_eq,Bytecode.State.tree,
    Windows.State.read,Windows.active,Windows.saved,Windows.attach,same]

def arguments (ys : Bytecode.Env n Key) : Env n Key :=
  ys.map fun y => putWork y.tree.read

theorem arguments_agree (ys : Bytecode.Env n Key) : Agreement (arguments ys) ys := by
  constructor
  · intro x mem
    obtain ⟨y,_,rfl⟩ := List.mem_map.mp mem
    exact putWork_valid _
  · simp [arguments,Function.comp_def,putWork_eq]

variable [DecidableEq Key] (R : Runtime n Key)
variable {xs : List (Turn n Key)} {ys : List (Replay.Turn n Key)}
    {s : State n Key} {t : Bytecode.State n Key}

/-- Equality of every field, in both directions. -/
theorem checked_iff (plan : Schedule xs ys) (rep : Related s t)
    (actual : List (Measurement Key)) :
    Replay.check R.table ys t actual ↔ actual = measure R xs (some s) := by
  rw [Replay.check,decide_eq_true_eq,measure_eq R plan (.some rep),eq_comm]

theorem checked_start (table : Bytecode.Runtime n Key) (p : PC n Key Word)
    (args : Bytecode.Env n Key) (turns : List (Replay.Turn n Key))
    (actual : List (Measurement Key)) :
    Replay.check table turns (Replay.start table p args) actual ↔
      actual = measure (prepare table) (turns.map load)
        (some (start (prepare table) p (arguments args))) :=
  checked_iff (prepare table) (loads turns)
    (start_related (prepare table) p (arguments_agree args)) actual

theorem checked_exports (good : ∀ x ∈ xs, Good x.input) (rep : Related s t)
    (actual : List (Measurement Key)) :
    Replay.check R.table (xs.map exportTurn) t actual ↔
      actual = measure R xs (some s) :=
  checked_iff R (exports xs good) rep actual

theorem certified (plan : Schedule xs ys) (rep : Related s t)
    {actual : List (Measurement Key)} (ok : Replay.check R.table ys t actual) :
    actual = measure R xs (some s) ∧
    actual.map Measurement.seen = Replay.reference R.table ys (some t.tree) ∧
    Replay.charged ys actual ∧ actual.length ≤ ys.length ∧
      (actual.map fun m => m.fetches + m.exchange).sum ≤
      (ys.map fun y => y.extra + 2).sum := by
  obtain ⟨observed,bill⟩ := Replay.certified R.table ys t actual ok
  exact ⟨(checked_iff R plan rep _).mp ok,observed,bill,Replay.total bill⟩

theorem take (turns : List (Turn n Key)) (first : Option (State n Key)) (i : Nat) :
    measure R (turns.take i) first = (measure R turns first).take i := by
  induction i generalizing first turns with
  | zero => rfl
  | succ i ih =>
    cases turns with
    | nil => rfl
    | cons x xs =>
      cases first with
      | none => rfl
      | some s => simp only [List.take_succ_cons,measure,ih]

/-- Stopping the driver at any earlier turn, including inside a
schedule containing a rejected exchange, yields the exact prefix. -/
theorem stop (plan : Schedule xs ys) (rep : Related s t)
    {actual : List (Measurement Key)} (ok : Replay.check R.table ys t actual) (i : Nat) :
    actual.take i = measure R (xs.take i) (some s) := by
  rw [(checked_iff R plan rep _).mp ok,take]

theorem detects (plan : Schedule xs ys) (rep : Related s t)
    {m : Measurement Key} {ms : List (Measurement Key)}
    (actual : measure R xs (some s) = m::ms) :
    ¬ Replay.check R.table ys t (Replay.extraRead (m::ms)) ∧
    ¬ Replay.check R.table ys t (Replay.wrongPulse (m::ms)) :=
  Replay.detects R.table ((checked_iff R plan rep _).mpr actual.symm)

/-- A change at any observed position cannot be hidden by adjusting
later turns. This includes flips of the continue bit or exchange cost. -/
theorem mismatch (plan : Schedule xs ys) (rep : Related s t)
    {start tail : List (Measurement Key)} {x y : Measurement Key}
    (actual : measure R xs (some s) = start ++ x :: tail) (diff : y ≠ x)
    (replacement : List (Measurement Key)) :
    ¬ Replay.check R.table ys t (start ++ y :: replacement) := by
  have ok := (checked_iff R plan rep _).mpr actual.symm
  rw [Replay.faithful R.table ok]
  intro same
  exact diff (List.cons.inj (List.append_cancel_left same)).1

theorem launch_iff (Δ : Certified.Declarations n Key α)
    (code : Bytecode.Code n Key) (σ : DictionaryParameters.Assignment n Key α)
    (env : Certified.Env n Key) (turns : List (Replay.Turn n Key))
    (actual : List (Measurement Key)) :
    (∃ t, Bytecode.run Δ code σ env = some t ∧ Replay.check code.runtime turns t actual) ↔
    (∃ s, run Δ code σ env = some s ∧
      actual = measure (prepare code.runtime) (turns.map load) (some s)) := by
  rcases options (run_eq σ Δ code env) with ⟨a,b⟩ | ⟨s,t,a,b,rep⟩ <;> rw [a,b]
  · simp
  · simpa [prepare] using
      checked_iff (prepare code.runtime) (loads turns) rep actual

/-- The same successfully linked physical state has the four-premise
prefix guarantee and supports replay with arbitrary choices. Safety
after a feed is promised for legal feeds. Logging, independently,
also covers ill-typed interactions and rejected attempts. -/
theorem sound {Δ : Certified.Declarations n Key α} {Γ : Certified.Context n Key α}
    {e : Certified.Expr n Key} {σ : DictionaryParameters.Assignment n Key α}
    {env : Certified.Env n Key} {I : Certified.Output n Key α}
    {c : InfiniteOperationalCorrespondence.CoreComp n Key}
    {left right : List (Session.Client n Key Word α)} {cut : Nat}
    (valid : DictionaryParameters.ValidDecls Δ.dictionaries)
    (ok : Certified.infer Δ Γ e left right cut = some I)
    (instanceOf : Certified.Instance Δ σ I.scheme c)
    (given : Certified.EnvRel Δ Γ σ env) :
    let code := lower Δ.dictionaries I.code
    let machine := prepare code.runtime
    ∃ s t, run Δ code σ env = some s ∧ Bytecode.run Δ code σ env = some t ∧
      (∀ depth, Prefix machine (Δ.protocol.eval σ.outer) depth c s) ∧
      ∀ turns actual, Replay.check code.runtime turns t actual ↔
        actual = measure machine (turns.map load) (some s) := by
  let code := lower Δ.dictionaries I.code
  obtain ⟨s,start,_⟩ := Physical.sound 0 valid ok instanceOf given
  have ready := run_eq σ Δ code env
  change run Δ code σ env = some s at start
  rcases options ready with ⟨a,_⟩ | ⟨u,t,a,b,rep⟩
  · rw [start] at a; contradiction
  · rw [start] at a
    cases Option.some.inj a
    refine ⟨s,t,start,b,?_,fun turns actual =>
      checked_iff (prepare code.runtime) (loads turns) rep actual⟩
    intro depth
    obtain ⟨v,init,good⟩ := Physical.sound depth valid ok instanceOf given
    change run Δ code σ env = some v at init
    cases Option.some.inj (start.symm.trans init)
    exact good

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace
