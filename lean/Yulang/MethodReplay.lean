import Yulang.MethodBudget
import Yulang.PartitionReplay

/-!
# Check the edges committed between two actual resolver calls

The observations compare the caller sequence before selection, all
callee decisions, and both vectors *after* registration. Caller names
may repeat. No claim that a particular callee is the right overload is
needed to certify the dependency update and its reuse criterion.
-/
namespace Yulang.UnifiedInference.SccProjection.MethodWave.Replay

open Partition.Replay (Report)

def check (g : Graph) (p : List Nat) (ss : List Site) (f : Graph) (r : List Nat) : Bool :=
  ss.all (fun s => decide (s.caller < g.size) && s.callee.all (· < g.size)) &&
  decide (p = pending ss) && decide (f = applyAll g ss) &&
  decide (r = remaining ss) && decide (r.length < p.length)

variable {g f : Graph} {p r : List Nat} {ss : List Site} {x y : Report}

theorem check_iff : check g p ss f r ↔
    legal g ss ∧ p = pending ss ∧ f = applyAll g ss ∧ r = remaining ss ∧ Progress ss := by
  have test (s : Site) : s.callee.all (· < g.size) ↔ ∀ j ∈ s.callee, j < g.size := by
    cases s.callee <;> simp
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,test,and_assoc,legal,
    progress_iff]
  grind

theorem effects (h : check g p ss f r) :
    Later g p f r ∧ Local.arcCount f + r.length = Local.arcCount g + p.length ∧
    r.length < p.length := by
  obtain ⟨ok,rfl,rfl,rfl,hit⟩ := check_iff.mp h
  exact ⟨wave ok,conserved ok,progress_iff.mp hit⟩

def bit (x : Report) (i : Nat) := x.flags[x.index[i]?.join.getD 0]?.getD false

theorem bit_eq (a : Partition.Replay.check g p x) (i : Nat) :
    bit x i = (Partition.result g p x.order).mayPublish i := by
  have eq := (Partition.Replay.sound a).2.1
  have bits := congrArg Report.flags eq
  have ids := congrArg Report.index eq
  rw [bit,bits,ids]
  simp [Partition.Output.mayPublish,Partition.Output.slot,Publication.indexOf,
    Publication.safe,Partition.Replay.record]

theorem preserved (a : Partition.Replay.check g p x) (b : Partition.Replay.check f r y)
    (h : check g p ss f r) {i : Nat} (hi : i < g.size) (active : bit x i) :
    bit y i ∧ Stable g p i ∧ (∀ j, Path f i j ↔ Path g i j) := by
  rw [bit_eq a] at active
  rw [bit_eq b]
  obtain ⟨hit,same,paths,_⟩ := cached (Partition.Replay.sound a).1
    (Partition.Replay.sound b).1 (effects h).1 hi active
  exact ⟨hit,same,paths⟩

end Yulang.UnifiedInference.SccProjection.MethodWave.Replay
