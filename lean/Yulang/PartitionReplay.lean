import Yulang.RustPartition

/-!
# Replay of measured partition data

Record the two raw arrays, the finish order, all component indices,
the ordered members and the final bit vector, before any consumer
can reorder them. Fuel only bounds this independent replay. A timeout
rejects the report. `check_iff` proves that the bound suffices.
-/
namespace Yulang.UnifiedInference.SccProjection.Partition.Replay

open Kosaraju (finish reverse)
open Kosaraju.Cursor (State init step Pass)
open CSR (Buffer)

def loop (b : Buffer) : Nat → State → Option (List Nat)
  | 0,s => (step b s).elim (some s.out.reverse) (fun _ => none)
  | n+1,s => (step b s).elim (some s.out.reverse) (loop b n)

theorem completed {b : Buffer} {s : State} {k n : Nat} {xs : List Nat}
    (run : Kosaraju.Cursor.Run b s k xs) (enough : k ≤ n) : loop b n s = some xs := by
  induction run generalizing n with
  | done endStep => cases n <;> simp [loop,endStep]
  | next taken _ ih =>
    cases n with
    | zero => omega
    | succ n => simp [loop,taken,ih (by omega : _ ≤ n)]

structure Report where
  offsets : List Nat
  rev : List Nat
  order : List Nat
  index : List (Option Nat)
  members : List (List Nat)
  flags : List Bool
  deriving DecidableEq

def record (b : Buffer) (xs : List Nat) (o : Output) : Report :=
  ⟨b.starts.toList,b.sources.toList,xs,o.groups.index.toList,o.groups.members.toList,
    o.allowed.toList⟩

def measured (g : Graph) (p : List Nat) (r : Report) :=
  ∃ k, Pass g k r.order ∧ r = record (CSR.Rust.run g) r.order (result g p r.order)

def check (g : Graph) (p : List Nat) (r : Report) : Bool :=
  let inside := fun i => decide (i < g.size)
  (List.range g.size).all (fun i => (next g i).all inside) && p.all inside &&
    let b := CSR.Rust.run g
    match loop b (2*g.size + Local.arcCount g) (init g.size) with
    | none => false
    | some xs => decide (r = record b xs (result g p xs))

variable {g : Graph} {p : List Nat} {r : Report}

theorem check_iff : check g p r ↔ Bounded g ∧ (∀ j ∈ p, j < g.size) ∧ measured g p r := by
  have bounds : ((List.range g.size).all fun i =>
      (next g i).all fun j => decide (j < g.size)) ↔ Bounded g := by
    simp only [List.all_eq_true,List.mem_range,decide_eq_true_eq]
    exact ⟨fun h _ _ e => h _ (source_lt e) _ e,fun h _ _ _ e => h e⟩
  rw [check,Bool.and_eq_true,Bool.and_eq_true,bounds,List.all_eq_true,and_assoc]
  simp only [decide_eq_true_eq]
  apply and_congr_right
  intro ok
  obtain ⟨k,limit,run⟩ := Kosaraju.Cursor.total ok
  rw [completed run limit]
  apply and_congr_right
  intro _
  dsimp only
  rw [decide_eq_true_eq]
  constructor
  · intro matched
    subst r
    exact ⟨k,run,rfl⟩
  · rintro ⟨_,test,copy⟩
    rw [← (Kosaraju.Cursor.unique test run).2]
    exact copy

theorem sound (matchData : check g p r) :
    let o := result g p r.order
    Verified g p o ∧ r = record (CSR.Rust.run g) r.order o ∧
      (CSR.Rust.run g).decode g.size = reverse g := by
  obtain ⟨ok,hp,k,finished,copy⟩ := check_iff.mp matchData
  exact ⟨(guarantee ok hp ⟨k,r.order,finished,rfl,rfl⟩).1,copy,CSR.Rust.exact ok⟩

end Yulang.UnifiedInference.SccProjection.Partition.Replay
