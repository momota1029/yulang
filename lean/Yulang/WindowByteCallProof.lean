import Yulang.WindowByteCall
import Yulang.WindowByteHigherProof

/-!
# All call and return transfers preserve eager execution

No well-formedness restriction is needed for a register transfer. We
compare the complete next plan, including the argument job, saved
descriptors and global demand. The driver theorem then covers any
number of pauses, external calls, failed feeds, and captured windows.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls

open Control (Command)
open Trace (Jump Plan)
variable {n : Nat} {Key : Type}

theorem command (a b : Command) :
    Command.book.ord a = Command.book.ord b ↔ a = b := by
  constructor
  · intro eq
    have hit := Command.book.covers a
    rw [eq,Command.book.covers] at hit
    exact (Option.some.inj hit).symm
  · exact congrArg _

theorem start_eq (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    start v x s = Eager.invoke v x s := by
  simp only [start,Control.callRow,Control.lookup_eq]
  cases v with
  | external w =>
    cases w with
    | int i => cases i <;> rfl
    | _ => rfl
  | _ => rfl

theorem pop_eq (s : Stack n Key) (v : Item n Key) (f : Cell n Key) :
    pop s v f = Eager.accept s f v := by
  cases f <;> simp only [pop,receive,exit,Control.returnTable,Control.completeTable,
    Control.lookup_eq,Control.lookup₂_eq]
  case apply x =>
    have call := start_eq v x s
    simp only [start,Control.callRow,Control.lookup_eq] at call
    exact call
  all_goals first | rfl | cases v <;> rfl

theorem finish_eq (v : Item n Key) (s : Stack n Key) :
    finish v s = Eager.complete v s := by
  unfold finish Eager.complete
  cases s.pop with
  | none => rfl
  | some p => exact congrArg Plan.jump (pop_eq _ _ _)

theorem feed_eq (h : Pulse n Key) (f : Feed n Key) :
    feed h f = Eager.respond h (some f) := by
  cases h <;> cases f <;> simp only [feed,Control.feedTable,Control.lookup₂_eq]
  all_goals first | rfl | exact congrArg some (start_eq _ _ _)

theorem continue_eq (h : Pulse n Key) (f : Option (Feed n Key)) :
    continueWith h f = Eager.respond h f := by
  cases f with
  | some f => exact feed_eq _ f
  | none => cases h <;> rfl

variable (R : Runtime n Key) (limit : Nat)

/-- `limit` is one past the largest index. Indices from source words
need not fit this address space. A failed conversion cannot wrap. -/
def lookup (i : Nat) := if i < limit then R.table.lib[i]? else none

theorem lookup_eq (fits : R.table.lib.size ≤ limit) (i : Nat) :
    lookup R limit i = R.table.lib[i]? := by
  unfold lookup
  split
  · rfl
  · exact (Array.getElem?_eq_none (Nat.le_trans fits (Nat.le_of_not_gt ‹_›))).symm

/-- The charge is the same for a hit, a missing slot and an oversized
nonnegative integer. A negative integer never creates an invoke jump. -/
def load : Jump n Key → State n Key × Bool
  | .ready t => (t,false)
  | .invoke i x s =>
    let job := match lookup R limit i with
      | some p => Work.code p (x :: R.globals)
      | none => .stuck
    (⟨job,s⟩,true)

theorem load_eq (fits : R.table.lib.size ≤ limit) (j : Jump n Key) :
    (load R limit j).1 = j.run R ∧ (load R limit j).2.toNat = j.need.count := by
  cases j with
  | ready t => exact ⟨rfl,rfl⟩
  | invoke i x s =>
    simp only [load,lookup_eq R limit fits,Jump.run,Jump.finish,Jump.need,Control.Demand.read]
    cases R.table.lib[i]? <;> exact ⟨rfl,rfl⟩

def resume (h : Pulse n Key) (f : Option (Feed n Key)) : Option (State n Key) × Bool :=
  match continueWith h f with
  | none => (none,false)
  | some j =>
    let (s,b) := load R limit j
    (some s,b)

theorem resume_eq (fits : R.table.lib.size ≤ limit) (h : Pulse n Key)
    (f : Option (Feed n Key)) :
    (resume R limit h f).1 = Eager.advance R h f ∧
    (resume R limit h f).2.toNat = Eager.exchangeCost h f := by
  simp only [resume,continue_eq,Eager.advance,Eager.exchangeCost]
  cases Eager.respond h f with
  | none => exact ⟨rfl,rfl⟩
  | some j =>
    obtain ⟨a,b⟩ := load_eq R limit fits j
    exact ⟨congrArg some a,b⟩

def done (v : Item n Key) (s : Stack n Key) : Pulse n Key × Bool :=
  match s.pop with
  | none => (.done v,false)
  | some (cell,t) =>
    let (u,b) := load R limit (pop t v cell)
    (.step u,b)

theorem done_eq (fits : R.table.lib.size ≤ limit) (v : Item n Key) (s : Stack n Key) :
    (done R limit v s).1 = Eager.execute R (Eager.complete v s) ∧
    (done R limit v s).2.toNat = (Eager.complete v s).need.count := by
  rw [← finish_eq]
  unfold done finish
  cases s.pop with
  | none => exact ⟨rfl,rfl⟩
  | some a =>
    obtain ⟨f,t⟩ := a
    obtain ⟨pulse,cost⟩ := load_eq R limit fits (pop t v f)
    exact ⟨congrArg Pulse.step pulse,cost⟩

variable [DecidableEq Key]

/-- Only the return path is replaced. Evaluation, group entry and dispatch
still take the eager machine's non-call steps. -/
def tick (s : State n Key) : Pulse n Key × Bool :=
  match s.focus with
  | .value v => done R limit v s.stack
  | _ => (Eager.execute R (Eager.direct s),(Eager.direct s).need.count == 1)

theorem tick_eq (fits : R.table.lib.size ≤ limit) (s : State n Key) :
    (tick R limit s).1 = Eager.execute R (Eager.direct s) ∧
    (tick R limit s).2.toNat = (Eager.direct s).need.count := by
  obtain ⟨x,t⟩ := s
  cases x with
  | value v => exact done_eq R limit fits v t
  | _ => exact ⟨rfl,rfl⟩

def loop : Nat → State n Key → Nat → Pulse n Key × Nat
  | 0, s, acc =>
    let (h,b) := tick R limit s
    (h,acc + b.toNat)
  | m+1, s, acc =>
    let (h,b) := tick R limit s
    match h with
    | .step t => loop m t (acc + b.toNat)
    | _ => (h,acc + b.toNat)

theorem loop_eq (fits : R.table.lib.size ≤ limit) (extra : Nat) (s : State n Key) (acc : Nat) :
    loop R limit extra s acc = Eager.loop R Eager.direct extra s acc := by
  induction extra generalizing s acc with
  | zero =>
    obtain ⟨a,b⟩ := tick_eq R limit fits s
    simp only [loop,Eager.loop,a,b]
  | succ m ih =>
    obtain ⟨a,b⟩ := tick_eq R limit fits s
    simp only [loop,Eager.loop,a,b]
    cases Eager.execute R (Eager.direct s) <;> first | rfl | exact ih _ _

def measure : List (Trace.Turn n Key) → Option (State n Key) → List (Replay.Measurement Key)
  | [], _ | _::_, none => []
  | t::ts, some s =>
    let (h,gas) := loop R limit t.extra s 0
    let (more,b) := resume R limit h t.input
    ⟨⟨Trace.inspect h,more.isSome⟩,gas,b.toNat⟩ :: measure ts more

theorem measure_eq (fits : R.table.lib.size ≤ limit) (turns : List (Trace.Turn n Key))
    (s : Option (State n Key)) :
    measure R limit turns s = Eager.measure R Eager.direct turns s := by
  induction turns generalizing s with
  | nil => rfl
  | cons t ts ih =>
    cases s with
    | none => rfl
    | some s =>
      obtain ⟨more,b⟩ := resume_eq R limit fits (Eager.loop R Eager.direct t.extra s 0).1 t.input
      simp only [measure,Eager.measure,Eager.drive,loop_eq R limit fits,more,b,ih]

/-- The ordinary replay contract, including all accepted or rejected
exchanges. The representation hypotheses are those of `direct_start`. -/
theorem checked (table : Bytecode.Runtime n Key) (fits : table.lib.size ≤ limit)
    (p : Byte.PC n Key Image.Word) (args : Bytecode.Env n Key)
    (turns : List (Replay.Turn n Key)) (actual : List (Replay.Measurement Key))
    (jobs : Eager.BareEnv (Trace.arguments args)) (ports : Eager.BareTurns (turns.map Trace.load)) :
    Replay.check table turns (Replay.start table p args) actual ↔
      actual = measure (prepare table) limit (turns.map Trace.load)
        (some (Trace.start (prepare table) p (Trace.arguments args))) := by
  rw [measure_eq _ _ fits]
  exact Eager.direct_start _ _ _ _ _ jobs ports

/-- Producers too use the generated return path. They supply complete
closures or saved windows to subsequent turns and producers. -/
def higher : Higher.Port n Key (Item n Key) (Work n Key) where
  word := .leaf
  external := .external
  abort := .abort
  value := .value
  code := .code
  collect kind p args m :=
    let (h,cost) := loop R limit m (Trace.start R p args) 0
    (⟨Trace.inspect h,cost⟩,Higher.captured kind h)
  consume p args turns := measure R limit (turns.map Higher.physicalTurn) (some (Trace.start R p args))

theorem higher_eq (fits : R.table.lib.size ≤ limit) : higher R limit = Higher.physical R := by
  simp only [higher,Higher.physical,Eager.drive,measure_eq R limit fits,loop_eq R limit fits]

theorem certified (fits : R.table.lib.size ≤ limit)
    (t : Higher.Trial n Key) (actual : Higher.Report Key) :
    Higher.check R.table t actual ↔ actual = Higher.report (higher R limit) t := by
  rw [higher_eq R limit fits]
  exact Higher.certified _ _ _

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Calls
