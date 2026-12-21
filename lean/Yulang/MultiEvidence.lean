import Yulang.EffectfulCalls

/-!
An operation-specific offset survives a shallow cut exactly while it
is strictly inside the retained prefix. The scalar return sequence is
stored separately and shared across invocations.
-/
namespace Yulang.MultiEvidence
open UnifiedInference.ArrowPackets
open SelectiveEvidence
open Directed (raw)

-- A cursor selects a suffix of an immutable sequence in pop order.
def recapture {α : Type} (fresh old : List α) (used : Nat) :=
  fresh ++ old.drop used

theorem recapture_order {α : Type} (fresh old : List α) (used : Nat) :
    (recapture fresh old used).reverse =
      (old.drop used).reverse ++ fresh.reverse := by
  simp [recapture]

theorem next_cut {α : Type} (xs : List α) (live pos : Nat) :
    (xs.take live).take pos = xs.take (min live pos) := by
  simp [List.take_take, Nat.min_comm]

variable {n : Nat} {Key Atom : Type} [DecidableEq Key]

def clip (live : Nat) : Option Nat → Option Nat
  | none => none
  | some i => if i < live then some i else none

theorem target_take (key : Key) (ks : List (Kind Key)) (live : Nat) :
    target key (ks.take live) = clip live (target key ks) := by
  induction ks generalizing live with
  | nil => simp [target, clip]
  | cons k ks ih =>
    cases live with
    | zero => cases target key (k::ks) <;> simp [target, clip]
    | succ live =>
      have step : (clip live (target key ks)).map Nat.succ =
          clip (live+1) ((target key ks).map Nat.succ) := by
        cases target key ks with
        | none => rfl
        | some i => by_cases h : i < live <;> simp [clip,h]
      cases k with
      | plain => simp [target, ih, step]
      | mask => rfl
      | handler j =>
        by_cases h : key = j
        · simp [target, h, clip]
        · simp [target, h, ih, step]

-- The call site supplies original shapes. The caller beyond the
-- surviving prefix may be different on every invocation.
theorem retained_jump (key : Key) (d : Object n Key Atom)
    (known caller registers : List (Frame n Key Atom)) (live i : Nat)
    (plain : EffectfulCalls.Plain registers)
    (cert : clip live (target key (known.map shape)) = some i) :
    jump i d registers.reverse (known.take live ++ caller) =
      some (Flat.scan (raw key) d [] (registers ++ (known.take live ++ caller))) := by
  have ok : target key ((known.take live).map shape) = some i := by
    rw [List.map_take, target_take, cert]
  rw [jump_eq key d registers.reverse (known.take live) caller i ok]
  have h := EffectfulCalls.initial_outer key d [] registers [] (known.take live ++ caller)
    plain (by simp)
  rw [← CallingEvidence.run_build d _ _ (raw key)]
  simpa [raw] using congrArg some h

theorem shared_dispatch (key : Key) (d : Object n Key Atom)
    (known caller fresh old : List (Frame n Key Atom)) (live used : Nat)
    (a : EffectfulCalls.Plain fresh) (b : EffectfulCalls.Plain old) :
    let regs := recapture fresh old used
    dispatch key ((known.take live).map shape) d regs.reverse (known.take live ++ caller) =
      Flat.scan (raw key) d [] (regs ++ (known.take live ++ caller)) := by
  dsimp
  rw [dispatch_eq]
  have plain : EffectfulCalls.Plain (recapture fresh old used) := by
    intro f hf
    rcases List.mem_append.mp hf with h | h
    · exact a f h
    · exact b f (List.mem_of_mem_drop h)
  have h := EffectfulCalls.initial_outer key d [] (recapture fresh old used) []
    (known.take live ++ caller) plain (by simp)
  rw [← CallingEvidence.run_build d _ _ (raw key)]
  simpa [raw] using h

end Yulang.MultiEvidence
