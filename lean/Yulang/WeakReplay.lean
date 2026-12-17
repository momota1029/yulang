import Yulang.WeakExecution

/-!
# Inspect both passes at the final module boundary

The input is a snapshot of the original graph, its original uses and
lower bounds and the exposed receiver positions. The measurement is the
uncanonicalized bit table, its pop count, the upper stack's pop order,
the decision and all resulting caps, including unexported ports.
-/
namespace Yulang.UnifiedInference.SccProjection.WeakDisplays.Replay

open Region (Lower)
open Upper (Cap)
open Upper.History (edges edges_iff get)
open Kosaraju (reverse)
open Rust (First Second Execute)

abbrev Buffer := Packed.Buffer 10

def visit (g : Graph) : Nat → Buffer → Option (Array Mask)
  | 0,⟨table,[]⟩ => some table
  | p+1,⟨table,(i,w)::xs⟩ => visit g p (PackedDispatch.Rust.step g table i w xs)
  | _,_ => none

theorem visit_iff {g : Graph} {s : Buffer} {p : Nat} {t : Array Mask} :
    visit g p s = some t ↔ PackedDispatch.Rust.Run g s p ⟨t,[]⟩ := by
  induction p generalizing s with
  | zero =>
    rcases s with ⟨table,_|_⟩
    · simp only [visit,Option.some.injEq]
      exact ⟨fun h => h ▸ .empty,fun h => by cases h; rfl⟩
    · constructor <;> intro h <;> cases h
  | succ p ih =>
    rcases s with ⟨table,_|⟨⟨i,w⟩,xs⟩⟩
    · constructor <;> intro h <;> cases h
    · rw [visit,ih]
      exact ⟨fun h => .next h,fun h => by cases h; assumption⟩

structure Sample where
  graph : Graph
  lo : Array Lower
  before : Array Cap
  receivers : Demands
  pops : Nat
  joined : Array Lower
  order : List Nat
  error : Option Role
  after : Array Cap

def Sample.low (s : Sample) (i : Nat) := s.lo[i]?.getD Lower.empty
def Sample.input (s : Sample) :=
  Packed.initial (reverse s.graph) (encode ∘ s.low)
def Sample.seed (s : Sample) (w : Array Mask) :=
  Upper.initial s.graph (get (stage w s.before s.receivers.ids))

def Sample.out (s : Sample) : Rust.Result :=
  match s.error with
  | none => .ok s.after
  | some r => .error r

def check (s : Sample) : Bool :=
  edges s.graph && decide (s.lo.size = s.graph.size) &&
  decide (s.before.size = s.graph.size) &&
  s.receivers.ids.all (fun i => decide (i < s.graph.size)) &&
  match visit (reverse s.graph) s.pops s.input with
  | none => false
  | some w =>
    decide (w.map raw = s.joined) && decide (problem w s.before s.receivers = s.error) &&
    match s.error with
    | some _ => s.order.isEmpty && decide (s.after = s.before)
    | none => decide (Upper.Replay.follow s.graph (s.seed w) s.order = some s.after)

structure Verified (s : Sample) : Prop where
  valid : Bounded s.graph
  size : s.lo.size = s.graph.size
  slots : s.before.size = s.graph.size
  ids : ∀ i ∈ s.receivers.ids, i < s.graph.size
  measured : (lower s.graph s.low).map raw = s.joined
  intact : s.error ≠ none → s.after = s.before
  execution : Execute s.graph s.low s.before s.receivers s.pops s.order s.out

theorem verified {s : Sample} (h : check s) : Verified s := by
  simp only [check,Bool.and_eq_true,edges_iff,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨⟨⟨ok,a⟩,b⟩,c⟩,h⟩ := h
  split at h <;> try contradiction
  rename_i w hit
  have pass : First s.graph s.low s.pops ⟨w,[]⟩ := visit_iff.mp hit
  have eq : w = lower s.graph s.low := Rust.first_eq ok pass
  simp only [Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hw,reason⟩,tail⟩ := h
  refine ⟨ok,a,b,c,eq ▸ hw,?_,?_⟩
  · intro bad
    split at tail
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at tail
      exact tail.2
    · contradiction
  · unfold Sample.out
    cases why : s.error with
    | some r =>
      rw [why] at reason tail
      simp only [Bool.and_eq_true] at tail
      have nil : s.order = [] := List.isEmpty_iff.mp tail.1
      rw [nil]
      exact .reject pass reason
    | none =>
      rw [why] at reason tail
      refine .accept pass reason (r := ⟨s.after,[]⟩) ?_
      rw [Second,Rust.install_eq]
      exact Upper.Replay.follow_iff.mp (of_decide_eq_true tail)

variable {s : Sample}

theorem cost_and_result (h : check s) :
    Rust.Work s.graph s.pops s.order ∧ resolve s.graph s.low s.before s.receivers = s.out :=
  let v := verified h
  ⟨Rust.bounded v.valid v.execution, Rust.complete v.valid v.execution⟩

theorem decision (h : check s) :
    s.error = none ↔ Ready s.graph s.low s.before s.receivers.ids := by
  rw [← accepted_iff (verified h).valid,(cost_and_result h).2]
  simp only [Sample.out]
  cases s.error <;> simp

theorem every_slot (h : check s) (yes : s.error = none) (j : Nat) (t : Option Lower.Tag) :
    Upper.Allows (get s.after j) t ↔ ∀ i, i < s.graph.size → Path s.graph i j →
      Restriction s.graph s.low s.before s.receivers.ids i t := by
  have v := verified h
  apply publication v.valid _ _ _ v.slots _ _
  rw [(cost_and_result h).2,Sample.out,yes]

end Yulang.UnifiedInference.SccProjection.WeakDisplays.Replay
