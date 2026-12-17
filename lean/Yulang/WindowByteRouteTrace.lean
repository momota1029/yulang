import Yulang.WindowByteRoute
import Yulang.WindowByteCallProof

/-!
# Native dispatch, application and interaction in the same driver

A running operation carries only its key and its payload, so the first
dispatch window always starts at zero with no continuation. There is no
such restriction at subsequent windows. The `Bare` predicate describes
the existing native representation, including for external arguments.
It imposes no typing, termination or feed-success assumption.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing

open Eager (BareState BarePulse BareEnv Ready BareTurns)
open Replay (Measurement)
open Trace (Turn)

variable {n : Nat} {Key : Type}
variable [DecidableEq Key] (R : Runtime n Key) (limit : Nat)

def tick (s : State n Key) : Pulse n Key × Bool :=
  match s.focus with
  | .ask m d _ => (native m.key d s.stack,false)
  | _ => Calls.tick R limit s

theorem tick_eq {s : State n Key} (h : BareState s) :
    tick R limit s = Calls.tick R limit s := by
  obtain ⟨x,t⟩ := s
  obtain ⟨work,_⟩ := h
  cases work <;> try rfl
  case ask =>
    simp only [tick,← raw_eq,measured_eq]
    rfl

def loop : Nat → State n Key → Nat → Pulse n Key × Nat
  | 0, s, acc =>
    let (h,b) := tick R limit s
    (h,acc + b.toNat)
  | m+1, s, acc =>
    let (h,b) := tick R limit s
    match h with
    | .step t => loop m t (acc + b.toNat)
    | _ => (h,acc + b.toNat)

/-- Every pause of the native machine retains the complete state of
the eager machine. This includes argument slots, saved environments and
windows that have been restored and transferred multiple times. -/
theorem loop_eq (fits : R.table.lib.size ≤ limit) (extra acc : Nat)
    {s : State n Key} (h : BareState s) :
    loop R limit extra s acc = Eager.loop R Eager.direct extra s acc := by
  induction extra generalizing s acc with
  | zero =>
    obtain ⟨p,c⟩ := Calls.tick_eq R limit fits s
    simp only [loop,tick_eq R limit h,Eager.loop,p,c]
  | succ m ih =>
    obtain ⟨p,c⟩ := Calls.tick_eq R limit fits s
    have ready : BarePulse (Eager.execute R (Eager.direct s)) := Eager.bare_node R h.1 h.2
    simp only [loop,tick_eq R limit h,Eager.loop,p,c]
    cases eq : Eager.execute R (Eager.direct s) <;> try rfl
    rw [eq] at ready
    exact ih _ ready

def drive (extra : Nat) (s : State n Key) := loop R limit extra s 0

theorem drive_eq (fits : R.table.lib.size ≤ limit) (extra : Nat)
    {s : State n Key} (h : BareState s) :
    drive R limit extra s = Eager.drive R Eager.direct extra s :=
  loop_eq R limit fits _ _ h

def measure : List (Turn n Key) → Option (State n Key) → List (Measurement Key)
  | [], _ | _::_, none => []
  | t::ts, some s =>
    let (h,gas) := drive R limit t.extra s
    let (more,b) := Calls.resume R limit h t.input
    ⟨⟨Trace.inspect h,more.isSome⟩,gas,b.toNat⟩ :: measure ts more

theorem measure_eq (fits : R.table.lib.size ≤ limit) (ts : List (Turn n Key))
    {s : Option (State n Key)} (ready : Ready s) (clean : BareTurns ts) :
    measure R limit ts s = Eager.measure R Eager.direct ts s := by
  induction ts generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases s with
    | none => rfl
    | some s =>
      have start := ready s rfl
      have good := (Eager.bare_drive R t.extra start).1
      obtain ⟨more,b⟩ := Calls.resume_eq R limit fits (Eager.drive R Eager.direct t.extra s).1 t.input
      have next := Eager.bare_advance R good (clean _ (List.mem_cons_self ..))
      have tail := ih next (fun q mem => clean _ (List.mem_cons_of_mem _ mem))
      simp only [measure,Eager.measure,drive_eq R limit fits _ start,more,b,tail]

theorem checked (table : Bytecode.Runtime n Key) (fits : table.lib.size ≤ limit)
    (p : Byte.PC n Key Image.Word) (args : Bytecode.Env n Key)
    (turns : List (Replay.Turn n Key)) (actual : List (Measurement Key))
    (jobs : BareEnv (Trace.arguments args)) (ports : BareTurns (turns.map Trace.load)) :
    Replay.check table turns (Replay.start table p args) actual ↔
      actual = measure (prepare table) limit (turns.map Trace.load)
        (some (Trace.start (prepare table) p (Trace.arguments args))) := by
  have ready : Ready (some (Trace.start (prepare table) p (Trace.arguments args))) := by
    rintro _ eq; cases eq; exact Eager.start_bare _ _ jobs
  rw [measure_eq _ _ fits _ ready ports]
  exact Eager.direct_start _ _ _ _ _ jobs ports

open Higher (Port DirectSlot Trial Report Store CodeSlot provide bindings actions physical)

def higher : Port n Key (Item n Key) (Work n Key) where
  word := .leaf
  external := .external
  abort := .abort
  value := .value
  code := .code
  collect kind p args m :=
    let (h,cost) := drive R limit m (Trace.start R p args)
    (⟨Trace.inspect h,cost⟩,Higher.captured kind h)
  consume p args turns := measure R limit (turns.map Higher.physicalTurn) (some (Trace.start R p args))

theorem bindings_eq (xs : List (DirectSlot n Key)) (is : List Nat) :
    bindings (higher R limit) xs is = bindings (physical R) xs is := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [bindings,bindings,ih]
    have same : Higher.job (higher R limit) = Higher.job (physical R) := by
      funext s; cases s <;> rfl
    rw [same]

theorem actions_eq (xs : List (DirectSlot n Key)) (ts : List (Nat × Option (Action Nat Nat))) :
    actions (higher R limit) xs ts = actions (physical R) xs ts := by
  have same : Higher.job (higher R limit) = Higher.job (physical R) := by
    funext s; cases s <;> rfl
  have offer : Higher.input (higher R limit) xs = Higher.input (physical R) xs := by
    funext i
    cases i with
    | none => rfl
    | some x => cases x <;> simp only [Higher.input,same]
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    obtain ⟨m,i⟩ := t
    rw [actions,actions,ih,offer]

/-- Rejecting an input may happen during construction, before any
program is run. No conditions on successful extraction, the order of
slots, or the body of any stored continuation are needed. -/
theorem provide_eq (fits : R.table.lib.size ≤ limit)
    (t : Trial n Key) (src : List (Higher.Source n Key))
    {xs : List (DirectSlot n Key)} {ys : List (CodeSlot n Key)} (h : Store xs ys) :
    provide (higher R limit) t src xs = provide (physical R) t src xs := by
  induction src generalizing xs ys with
  | nil =>
    rw [provide,provide,bindings_eq,actions_eq]
    rcases options (Higher.bind_pairs R h t.bindings) with ⟨a,_⟩ | ⟨u,v,a,b,pair⟩ <;> rw [a]
    · rfl
    · rcases options (Higher.action_pairs R h t.turns) with ⟨c,_⟩ | ⟨_,_,c,d,ts⟩ <;> rw [c]
      · rfl
      · have goal : Ready (some (Trace.start R t.program u)) := by
          rintro _ eq; cases eq; exact Eager.start_bare _ _ pair.1
        exact congrArg (fun z => Report.mk [] (some z)) (measure_eq R limit fits _ goal ts.1)
  | cons src rest ih =>
    cases src with
    | word w =>
      exact ih (xs := .inl (.leaf w) :: xs) (ys := .inl (.leaf w) :: ys)
        (.cons (.strict ⟨.leaf,.leaf,by
          simp only [Item.read,Bytecode.Item.tree,Windows.Item.read]⟩) h)
    | external w =>
      exact ih (xs := .inl (.external w) :: xs) (ys := .inl (.external w) :: ys)
        (.cons (.strict ⟨.external,.external,by
          simp only [Item.read,Bytecode.Item.tree,Windows.Item.read]⟩) h)
    | abort =>
      exact ih (xs := .inl .abort :: xs) (ys := .inl .abort :: ys)
        (.cons (.strict ⟨.abort,.abort,by
          simp only [Item.read,Bytecode.Item.tree,Windows.Item.read]⟩) h)
    | delay p indices =>
      rw [provide,provide,bindings_eq]
      rcases options (Higher.bind_pairs R h indices) with ⟨a,_⟩ | ⟨_,_,a,b,pair⟩ <;> rw [a]
      · exact ih (.cons (.delayed ⟨.code pair.1,Agreement.code p pair.2⟩) h)
    | obtain kind p indices m =>
      rw [provide,provide,bindings_eq]
      rcases options (Higher.bind_pairs R h indices) with ⟨a,_⟩ | ⟨_,_,a,b,pair⟩ <;> rw [a]
      · obtain ⟨_,result⟩ := Higher.provider R kind p m pair
        dsimp only [higher,physical] at result ⊢
        rw [drive_eq R limit fits m (Eager.start_bare _ _ pair.1)]
        rcases options result with ⟨c,d⟩ | ⟨_,_,c,d,rep⟩ <;> rw [c]
        · have tail := ih (.cons (.strict rep) h)
          dsimp only [higher,physical] at tail
          dsimp only
          rw [tail]

theorem certified (fits : R.table.lib.size ≤ limit) (t : Trial n Key) (actual : Report Key) :
    Higher.check R.table t actual ↔ actual = Higher.report (higher R limit) t := by
  rw [Higher.certified R,Higher.report,Higher.report,provide_eq R limit fits _ _ Store.nil]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing
