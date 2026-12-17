import Yulang.WindowByteView

/-!
# Comparing complete finite schedules on the two machines

A test driver chooses a separate budget per turn. It can resume a
request, call a returned value, or inspect a callable payload or
continuation. Every attempt, including an invalid one, is observed.
A choice of `none` continues only if the machine is still stepping.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay

open Image (Word)
variable {n : Nat} {Key : Type}

structure Turn (n : Nat) (Key : Type) where
  extra : Nat
  input : Option (Feed n Key)

structure Seen (Key : Type) where
  output : Output Key
  continues : Bool
  deriving DecidableEq

structure Measurement (Key : Type) where
  seen : Seen Key
  fetches : Nat
  exchange : Nat
  deriving DecidableEq

variable (R : Runtime n Key)

def advance (h : Pulse n Key) : Option (Feed n Key) → Option (State n Key)
  | some f => Control.exchange R h f
  | none => match h with | .step t => some t | _ => none

def next (h : Windows.Pulse n Key Word) : Option (Feed n Key) →
    Option (Windows.State n Key Word)
  | some f => Image.feed R.tree h (intent f)
  | none => match h with | .step t => some t | _ => none

theorem advance_tree (h : Pulse n Key) (f : Option (Feed n Key)) :
    (advance R h f).map State.tree = next R h.tree f := by
  cases f with
  | none => cases h <;> rfl
  | some f => simp only [advance,next,Control.exchange_eq,feed_eq]

def cost (h : Pulse n Key) : Option (Feed n Key) → Nat
  | none => 0
  | some f => Control.exchangeCost h f

theorem cost_bound (h : Pulse n Key) (f : Option (Feed n Key)) :
    cost h f ≤ 1 := by
  cases f <;> simp [cost,Control.exchange_bound]

variable [DecidableEq Key]

def measure : List (Turn n Key) → Option (State n Key) → List (Measurement Key)
  | [], _ | _::_, none => []
  | turn :: rest, some s =>
    let (h,gas) := Control.drive R turn.extra s
    let more := advance R h turn.input
    ⟨⟨inspect h,more.isSome⟩,gas,cost h turn.input⟩ :: measure rest more

def reference : List (Turn n Key) → Option (Windows.State n Key Word) → List (Seen Key)
  | [], _ | _::_, none => []
  | turn :: rest, some s =>
    let h := Image.drive R.tree turn.extra s
    let more := next R h turn.input
    ⟨observe h,more.isSome⟩ :: reference rest more

theorem correspondence (turns : List (Turn n Key)) (s : Option (State n Key)) :
    (measure R turns s).map Measurement.seen = reference R turns (s.map State.tree) := by
  induction turns generalizing s with
  | nil => simp [measure,reference]
  | cons t ts ih =>
    cases s with
    | none => rfl
    | some s =>
      simp only [measure, List.map_cons, Option.map_some, reference, inspect_tree, ih,
        advance_tree, Control.tree_drive]
      rw [← Control.tree_drive R t.extra s, ← advance_tree]
      simp

def charged : List (Turn n Key) → List (Measurement Key) → Prop
  | _, [] => True
  | [], _::_ => False
  | t::ts, m::ms => m.fetches ≤ t.extra + 1 ∧ m.exchange ≤ 1 ∧ charged ts ms

theorem bounded (turns : List (Turn n Key)) (s : Option (State n Key)) :
    charged turns (measure R turns s) := by
  induction turns generalizing s with
  | nil => trivial
  | cons t ts ih =>
    cases s with
    | none => trivial
    | some s =>
      simp only [measure,charged]
      exact ⟨(Control.drive_spec R t.extra s).2,cost_bound _ _,ih _⟩

def check (turns : List (Turn n Key)) (s : State n Key) (actual : List (Measurement Key)) :=
  decide (measure R turns (some s) = actual)

theorem certified (turns : List (Turn n Key)) (s : State n Key)
    (actual : List (Measurement Key)) (ok : check R turns s actual) :
    actual.map Measurement.seen = reference R turns (some s.tree) ∧
    charged turns actual := by
  rw [← of_decide_eq_true ok]
  exact ⟨correspondence R turns (some s),bounded R turns (some s)⟩

theorem faithful {turns : List (Turn n Key)} {s : State n Key}
    {actual : List (Measurement Key)} (ok : check R turns s actual)
    (proposed : List (Measurement Key)) :
    check R turns s proposed ↔ proposed = actual := by
  rw [check,decide_eq_true_eq,of_decide_eq_true ok,eq_comm]

omit [DecidableEq Key] in
theorem total {turns : List (Turn n Key)} {actual : List (Measurement Key)}
    (bill : charged turns actual) :
    actual.length ≤ turns.length ∧
    (actual.map fun m => m.fetches + m.exchange).sum ≤
      (turns.map fun t => t.extra + 2).sum := by
  induction turns generalizing actual with
  | nil =>
    cases actual <;> simp_all [charged]
  | cons t ts ih =>
    cases actual with
    | nil => simp
    | cons m ms =>
      obtain ⟨f,x,tail⟩ := bill
      obtain ⟨len,cost⟩ := ih tail
      simp only [List.length_cons,List.map_cons,List.sum_cons]
      omega

/-- Independent mutations of the budget accounting and of an observation.
Both leave the input, the proposed driver actions and the term intact. -/
def extraRead : List (Measurement Key) → List (Measurement Key)
  | [] => []
  | m::ms => { m with fetches := m.fetches + 1 }::ms

def wrongPulse : List (Measurement Key) → List (Measurement Key)
  | [] => []
  | [m] =>
    let out : Output Key := match m.seen.output with
      | .error => .step
      | _ => .error
    [{ m with seen := {m.seen with output := out} }]
  | m::r::rs => m :: wrongPulse (r::rs)

omit [DecidableEq Key] in
private theorem wrong_ne (m : Measurement Key) (ms : List (Measurement Key)) :
    wrongPulse (m::ms) ≠ m::ms := by
  induction ms generalizing m with
  | nil =>
    intro h
    have out := congrArg (fun x => x.seen.output) (List.cons.inj h).1
    cases he : m.seen.output <;> simp [he] at out
  | cons r rs ih =>
    intro h
    exact ih r (List.cons.inj h).2

theorem detects {turns : List (Turn n Key)} {s : State n Key}
    {m : Measurement Key} {ms : List (Measurement Key)} (ok : check R turns s (m::ms)) :
    ¬ check R turns s (extraRead (m::ms)) ∧ ¬ check R turns s (wrongPulse (m::ms)) := by
  rw [faithful R ok,faithful R ok]
  refine ⟨fun h => ?_,wrong_ne m ms⟩
  exact Nat.succ_ne_self _ (congrArg Measurement.fetches (List.cons.inj h).1)

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Replay
