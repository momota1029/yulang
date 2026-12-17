import Yulang.WindowByteEager

/-!
# Exact budgets for eager frame installation

Both drivers spend the same pulse and fetch budgets. Pauses are
compared before the next step, using only a structural view of pending
frames. This proof also compares the cost of resuming after a pause.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager

open Trace (Plan Turn inspect)
open Replay (Measurement)

variable {n : Nat} {Key : Type}
variable (R : Runtime n Key) (next : State n Key → Plan n Key)

/-- The fast entry uses `direct` here. The compatibility entry uses
`schedule`. Neither charges or takes a step for installing a frame. -/
def loop : Nat → State n Key → Nat → Pulse n Key × Nat
  | 0, s, acc =>
    let p := next s
    (execute R p,acc + p.need.count)
  | m+1, s, acc =>
    let p := next s
    let gas := acc + p.need.count
    match execute R p with
    | .step t => loop m t gas
    | h => (h,gas)

def drive (extra : Nat) (s : State n Key) := loop R next extra s 0

def measure : List (Turn n Key) → Option (State n Key) → List (Measurement Key)
  | [], _ | _::_, none => []
  | t::ts, some s =>
    let (p,gas) := drive R next t.extra s
    let more := advance R p t.input
    ⟨⟨inspect p,more.isSome⟩,gas,exchangeCost p t.input⟩ :: measure ts more

variable [DecidableEq Key]

theorem loop_eq (m : Nat) (acc : Nat) {s t : State n Key} (rep : normalize s = normalize t) :
    Prod.map pulse id (loop R schedule m s acc) =
    Prod.map pulse id (Trace.loop R m t acc) := by
  induction m generalizing s t acc with
  | zero =>
    obtain ⟨tick,demand⟩ := tick_eq R rep
    simp only [loop,Trace.loop,tick,demand,Prod.map]
  | succ m ih =>
    obtain ⟨tick,demand⟩ := tick_eq R rep
    simp only [loop,Trace.loop,demand]
    cases a : execute R (schedule s) <;> rw [a] at tick <;>
      cases b : (Trace.schedule t.focus t.stack).run R <;> rw [b] at tick <;>
      simp only [pulse] at tick <;> first | contradiction | skip
    all_goals first | rfl | rw [Pulse.done.inj tick] | rw [Pulse.abort.inj tick] | skip
    · obtain ⟨rfl,rfl,rfl⟩ := Pulse.request.inj tick; rfl
    · exact ih _ (Pulse.step.inj tick)

theorem drive_eq (m : Nat) {s t : State n Key} (rep : normalize s = normalize t) :
    pulse (drive R schedule m s).1 = pulse (Trace.drive R m t).1 ∧
    (drive R schedule m s).2 = (Trace.drive R m t).2 := by
  have hit := loop_eq R m 0 rep
  have gas := congrArg Prod.snd hit
  exact ⟨congrArg Prod.fst hit,gas⟩

theorem pulse_eq (m : Nat) {s t : State n Key} (rep : normalize s = normalize t) :
    pulse (drive R schedule m s).1 = pulse (Physical.drive R m t) := by
  rw [(drive_eq R m rep).1,Trace.drive,Trace.loop_eq]

theorem measure_eq (ts : List (Turn n Key))
    {a b : Option (State n Key)} (rep : a.map normalize = b.map normalize) :
    measure R schedule ts a = Trace.measure R ts b := by
  induction ts generalizing a b with
  | nil => rfl
  | cons t ts ih =>
    cases a <;> cases b <;> simp only [Option.map_none,Option.map_some] at rep <;>
      first | contradiction | rfl | skip
    obtain ⟨eq,gas⟩ := drive_eq R t.extra (Option.some.inj rep)
    have ask := advance_eq R eq t.input
    have live := congrArg Option.isSome ask
    simp only [Option.isSome_map] at live
    simp only [measure,Trace.measure]
    rw [← pulse_inspect,eq,pulse_inspect,gas,live,exchange_eq eq,ih ask]

theorem checked_iff {xs : List (Turn n Key)} {ys : List (Replay.Turn n Key)}
    {s : State n Key} {t : Bytecode.State n Key}
    (turns : Trace.Schedule xs ys) (rep : Related s t)
    (actual : List (Measurement Key)) :
    Replay.check R.table ys t actual ↔ actual = measure R schedule xs (some s) := by
  rw [Trace.checked_iff R turns rep,measure_eq R xs (b := some s) rfl]

theorem start_iff (table : Bytecode.Runtime n Key) (p : Byte.PC n Key Image.Word)
    (args : Bytecode.Env n Key) (turns : List (Replay.Turn n Key))
    (actual : List (Measurement Key)) :
    Replay.check table turns (Replay.start table p args) actual ↔
      actual = measure (prepare table) schedule (turns.map Trace.load)
        (some (Trace.start (prepare table) p (Trace.arguments args))) :=
  checked_iff (prepare table) (Trace.loads turns)
    (Trace.start_related (prepare table) p (Trace.arguments_agree args)) actual

theorem read_eq (m : Nat) {s t : State n Key} (rep : normalize s = normalize t) :
    (drive R schedule m s).1.read = (Physical.drive R m t).read := by
  rw [← pulse_read,pulse_eq R m rep,pulse_read]

omit [DecidableEq Key] in
theorem feed_eq {h k : Pulse n Key} (eq : pulse h = pulse k) (f : Feed n Key) :
    (advance R h (some f)).map normalize = (Physical.feed R k f).map normalize := by
  rw [advance_eq R eq,Trace.advance_eq]

def Dialogue : Transcript n Key Image.Word → State n Key → Head n Key Image.Word → Prop
  | [], s, z => Terminal z ∧ ∃ m, (drive R next m s).1.read = z
  | (h,i) :: rest, s, z => Terminal h ∧ ∃ m f t,
      (drive R next m s).1.read = h ∧ FeedValid f ∧ decode f = i ∧
      advance R (drive R next m s).1 (some f) = some t ∧ Dialogue rest t z

theorem dialogue_iff (log : Transcript n Key Image.Word) (z : Head n Key Image.Word)
    {s t : State n Key} (rep : normalize s = normalize t) :
    Dialogue R schedule log s z ↔ Physical.Dialogue R log t z := by
  induction log generalizing s t with
  | nil => simp only [Dialogue,Physical.Dialogue,read_eq R _ rep]
  | cons hi rest ih =>
    obtain ⟨h,i⟩ := hi
    rw [Dialogue,Physical.Dialogue]
    constructor
    · rintro ⟨fin,m,f,u,head,vf,input,action,path⟩
      have eq := feed_eq R (pulse_eq R m rep) f
      rw [action,Option.map_some] at eq
      obtain ⟨v,hit,hv⟩ := Option.map_eq_some_iff.mp eq.symm
      exact ⟨fin,m,f,v,(read_eq R m rep).symm.trans head,vf,input,hit,(ih hv.symm).mp path⟩
    · rintro ⟨fin,m,f,v,head,vf,input,action,path⟩
      have eq := feed_eq R (pulse_eq R m rep) f
      rw [action,Option.map_some] at eq
      obtain ⟨u,hit,hu⟩ := Option.map_eq_some_iff.mp eq
      exact ⟨fin,m,f,u,(read_eq R m rep).trans head,vf,input,hit,(ih hu).mpr path⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Eager
