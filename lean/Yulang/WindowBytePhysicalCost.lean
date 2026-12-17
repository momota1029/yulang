import Yulang.WindowBytePhysicalPlan

/-!
# Exact costs for arbitrary physical schedules

The machine counts the requests it executes. Equality includes misses
on well-formed nonnegative global indices. It does not identify raw
term or group addresses across separately built images.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace

open Image (Word)
open Meter (access demand interaction returned)

variable {n : Nat} {Key : Type}

theorem invoke_access (v : Item n Key) (x : Work n Key) (s : Stack n Key) :
    access (invoke v x s).need = Meter.invoke v.read := by
  cases v with
  | external w =>
    rw [Item.read]
    cases w with
    | int i => cases i <;> rfl
    | _ => rfl
  | _ => rw [Item.read]; rfl

theorem accept_access (s : Stack n Key) (p : Cell n Key) (v : Item n Key) :
    access (accept s p v).need = returned v.read (some p.read) := by
  cases p with
  | apply x => rw [Cell.read]; exact invoke_access v x s
  | branch | fst | snd | abort => cases v <;> rw [Cell.read] <;> rfl
  | _ => rw [Cell.read]; rfl

theorem complete_access (v : Item n Key) (s : Stack n Key) (vs : StackValid s) :
    access (complete v s).need = returned v.read
      (s.cells.map Cell.read).getLast? := by
  have pop := vs.pop
  unfold complete
  cases e : s.pop <;> rw [e] at pop
  · rw [pop]; rfl
  · rename_i pair
    obtain ⟨f,t⟩ := pair
    obtain ⟨_,_,eq⟩ := pop
    rw [eq,List.map_append,List.map_singleton,List.getLast?_concat]
    exact accept_access t f v

def advance (R : Runtime n Key) (h : Pulse n Key) (f : Option (Feed n Key)) :=
  (respond h f).map (Jump.run R)

def exchangeCost (h : Pulse n Key) (f : Option (Feed n Key)) :=
  ((respond h f).map fun j => j.need.count).getD 0

theorem advance_eq (R : Runtime n Key) (h : Pulse n Key) (f : Feed n Key) :
    advance R h (some f) = feed R h f := by
  cases h <;> cases f <;>
    simp only [advance,respond,feed,Option.map_some,Option.map_none,invoke_eq]
  rfl

theorem exchange_access (h : Pulse n Key) (f : Option (Feed n Key)) :
    ((respond h f).map fun t => access t.need).getD .idle =
      interaction h.read (f.map decode) := by
  cases f with
  | none => cases h <;> rfl
  | some f =>
    cases h <;> cases f <;>
      simp only [respond,Pulse.read,decode,Option.map_none,Option.map_some,
        Option.getD_some,Option.getD_none,invoke_access]
    all_goals first | rfl | rw [Item.read]; rfl

theorem exchange_count (h : Pulse n Key) (f : Option (Feed n Key)) :
    exchangeCost h f = (interaction h.read (f.map decode)).count := by
  rw [exchangeCost,← exchange_access]
  cases respond h f with
  | none => rfl
  | some j => exact (Meter.exact_count j.need).symm

variable [DecidableEq Key]

theorem schedule_access (x : Work n Key) (s : Stack n Key)
    (vx : x.Valid) (vs : StackValid s) :
    access (schedule x s).need =
      demand x.read (s.cells.map Cell.read).getLast? := by
  cases vx with
  | value v => rw [schedule,Work.read]; exact complete_access _ s vs
  | frame a b =>
    rw [schedule,Work.read,schedule_access _ _ a (vs.push b),push_eq,List.map_append,
      List.map_singleton,List.getLast?_concat,demand]
  | _ => rw [schedule,Work.read]; rfl

theorem tick_access (s : State n Key) (h : s.Valid) :
    access (schedule s.focus s.stack).need = demand s.read none := by
  rw [schedule_access _ _ h.1 h.2,State.read,Meter.attached]
  simp

theorem agrees {s : State n Key} {t : Bytecode.State n Key} (rep : Related s t) :
    access (schedule s.focus s.stack).need =
      access (Control.schedule t.focus t.stack).need := by
  rw [tick_access s rep.1,Meter.tick_access,rep.2]

/-- Each branch issues only the selected demand. The last attempt is
included even when it fails or when its pulse itself is observed. -/
def loop (R : Runtime n Key) : Nat → State n Key → Nat → Pulse n Key × Nat
  | 0, s, acc =>
    let p := schedule s.focus s.stack
    (p.run R,acc + p.need.count)
  | m+1, s, acc =>
    let p := schedule s.focus s.stack
    let gas := acc + p.need.count
    match p.run R with
    | .step t => loop R m t gas
    | h => (h,gas)

def drive (R : Runtime n Key) (extra : Nat) (s : State n Key) := loop R extra s 0

theorem loop_eq (R : Runtime n Key) (extra : Nat) (s : State n Key) (acc : Nat) :
    (loop R extra s acc).1 = Physical.drive R extra s := by
  induction extra generalizing s acc with
  | zero => exact schedule_eq R _ _
  | succ m ih =>
    simp only [loop,Physical.drive,Physical.tick,schedule_eq]
    cases focus R s.focus s.stack with
    | step t => exact ih t _
    | _ => rfl

def Matches (p : Pulse n Key) (q : Bytecode.Pulse n Key) :=
  p.Valid ∧ p.read = q.tree.read

theorem tick_match (R : Runtime n Key) {s : State n Key} {t : Bytecode.State n Key}
    (rep : Related s t) : Matches (Physical.tick R s) (Bytecode.tick R.table t) :=
  ⟨(tick_spec R _ rep.1).1,drive_eq R 0 rep.1 rep.2⟩

theorem loop_cost (R : Runtime n Key) (extra : Nat) (acc : Nat)
    {s : State n Key} {t : Bytecode.State n Key} (rep : Related s t) :
    (loop R extra s acc).2 = (Control.loop R.table extra t acc).2 := by
  induction extra generalizing s t acc with
  | zero => simp only [loop,Control.loop,Meter.count_eq (agrees rep)]
  | succ m ih =>
    obtain ⟨good,same⟩ := tick_match R rep
    simp only [loop,Control.loop,schedule_eq,Control.schedule_eq,Meter.count_eq (agrees rep)]
    unfold Physical.tick at good same
    unfold Bytecode.tick at same
    cases a : focus R s.focus s.stack <;> rw [a] at good same <;>
      cases b : Bytecode.focus R.table t.focus t.stack <;> rw [b] at same <;>
      simp only [Pulse.read,Bytecode.Pulse.tree,Windows.Pulse.read] at same <;>
      first | rfl | contradiction | skip
    exact ih _ ⟨good,Head.step.inj same⟩

theorem drive_spec (R : Runtime n Key) (extra : Nat)
    {s : State n Key} {t : Bytecode.State n Key} (rep : Related s t) :
    let (p,i) := drive R extra s
    let (q,j) := Control.drive R.table extra t
    Matches p q ∧ i = j ∧ i ≤ extra + 1 := by
  dsimp only
  have eq := loop_cost R extra 0 rep
  have hit := Control.drive_spec R.table extra t
  refine ⟨?_,eq,eq.symm ▸ hit.2⟩
  rw [drive,loop_eq,hit.1]
  exact ⟨(Physical.drive_spec R extra _ rep.1).1,drive_eq R extra rep.1 rep.2⟩

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Trace
