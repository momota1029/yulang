import Yulang.WindowBytePattern

/-!
# One linear validation scan

`walk` counts only address comparisons. A slot, index, key, literal or
boundary is data, even when its representation is a natural number. The
observable diagnostic identifies the first invalid address in operand
order at the first offending instruction.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder

open Image (Word)
open Byte (Op Addr Cells)
open Control (TermTag Command Operands Instruction unpack termRow)

variable {n : Nat} {Key Atom α : Type}

inductive Fault where
  | empty
  | forward (parent child : Nat)
  deriving DecidableEq

def test (parent : Nat) : List Nat → Option Nat × Nat
  | [] => (none,0)
  | k::ks => if k < parent then
      let p := test parent ks
      (p.1, p.2 + 1)
    else (some k,1)

theorem test_spec (i : Nat) (ks : List Nat) :
    (test i ks).1 = ks.find? (fun k => i ≤ k) ∧ (test i ks).2 ≤ ks.length := by
  induction ks with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons k ks ih =>
    by_cases h : k < i
    · simp [test, h, List.find?, Nat.not_le.mpr h, ih.1, ih.2]
    · simp [test, h, List.find?, Nat.le_of_not_gt h]

theorem edges (i : Nat) (ks : List Nat) :
    (test i ks).1 = none ↔ ∀ k ∈ ks, k < i := by
  simp [(test_spec i ks).1,List.find?_eq_none]

theorem first_edge (i : Nat) (ks : List Nat) (k : Nat) :
    (test i ks).1 = some k ↔ i ≤ k ∧
      ∃ j h, ks[j]'h = k ∧ ∀ (u : Nat) (hu : u < j), ks[u] < i := by
  simp [(test_spec i ks).1,List.find?_eq_some_iff_getElem]

theorem child_bound (o : Op n Key Atom α) : o.children.length ≤ 3 := by
  obtain ⟨p,hit,bound⟩ := short (tag o)
  have h := shape o
  rw [hit,Option.map_some,Option.some.injEq] at h
  rw [h] at bound
  exact bound

variable (code : Cells n Key Word)

def walk : List (Fin code.size) → Option Fault × Nat
  | [] => (none,0)
  | i::is =>
    let p := test i.val code[i].children
    match p.1 with
    | some k => (some (.forward i.val k), p.2)
    | none =>
      let q := walk is
      (q.1,p.2 + q.2)

def load := if code.size = 0 then (some Fault.empty,0)
  else walk code (List.finRange code.size)

theorem walk_cost (is : List (Fin code.size)) : (walk code is).2 ≤ 3 * is.length := by
  induction is with
  | nil => simp [walk]
  | cons i is ih =>
    have le := Nat.le_trans (test_spec i.val code[i].children).2 (child_bound code[i])
    simp only [walk,List.length_cons]
    split <;> simp only <;> omega

theorem walk_ok (is : List (Fin code.size)) :
    (walk code is).1 = none ↔ ∀ i ∈ is, ∀ k ∈ code[i].children, k < i.val := by
  induction is with
  | nil => simp [walk]
  | cons i is ih =>
    cases hit : (test i.val code[i].children).1 <;>
      simp only [walk,hit,List.forall_mem_cons,ih] <;> simp only [← edges,hit] <;> simp

theorem validate : (load code).1 = none ↔ Replay.valid code := by
  by_cases h : code.size = 0
  · simp [load,h,Replay.valid]
  · simp only [load,h,ite_false,walk_ok,Replay.valid,List.all_eq_true,Bool.and_eq_true,
      decide_eq_true_eq,and_iff_right (Nat.pos_of_ne_zero h)]

theorem linear : (load code).2 ≤ 3 * code.size := by
  by_cases h : code.size = 0
  · simp [load,h]
  · simpa [load,h] using walk_cost code (List.finRange code.size)


theorem first_cell (is : List (Fin code.size)) (parent child : Nat) :
    (walk code is).1 = some (.forward parent child) ↔
    ∃ before i after, is = before ++ i :: after ∧ (walk code before).1 = none ∧
      i.val = parent ∧ (test i.val code[i].children).1 = some child := by
  constructor
  · induction is with
    | nil => simp [walk]
    | cons i is ih =>
      cases hit : (test i.val code[i].children).1 with
      | some k =>
        simp only [walk,hit,Option.some.injEq,Fault.forward.injEq]
        rintro ⟨rfl,rfl⟩
        exact ⟨[],i,is,rfl,rfl,rfl,hit⟩
      | none =>
        simp only [walk,hit]
        intro fault
        obtain ⟨xs,j,ys,eq,ok,s,t⟩ := ih fault
        exact ⟨i::xs,j,ys,by rw [eq,List.cons_append],by simp only [walk,hit,ok],s,t⟩
  · rintro ⟨xs,i,ys,rfl,ok,rfl,h⟩
    induction xs with
    | nil => simp only [List.nil_append,walk,h]
    | cons x xs ih =>
      cases seen : (test x.val code[x].children).1 with
      | some k => simp only [walk,seen,reduceCtorEq] at ok
      | none =>
        simp only [walk,seen,List.cons_append] at ok ⊢
        exact ih ok

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder
