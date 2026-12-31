import Yulang.DemandDagScope

/-!
# Local bindings in a graph of symbolic computations

Both ordinary entries and resumptions may refer to allocated cells.
The same scope bound applies to every local read, including calls that
reuse a handler's action result. Parameters occupy the left summand,
so the initial table needs no allocated cells.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {ι K Op : Type} {d n m i k : Nat}
local notation "X" => ι ⊕ Nat
local notation "M" => model d K
local notation "C" => Comp M
local notation "P" => Port X d K
local notation "D" => Table X d K

def arm (tbl : D) (sig : Signature M K) (p : P) : D :=
  (tbl.push (some (.resume (Comp.pure M sig.output) p))).push
    (some (.data (.constant (Comp.pure M sig.input))))

def start (k : Nat) (ctx : Locals C) : Table (Fin k ⊕ Nat) d K :=
  let outer := fun i =>
    if h : i < k then
      some (Local.data ⟨.slot (.inl ⟨i, h⟩), .slot (.inl ⟨i, h⟩)⟩)
    else ctx[i - k]?.join.map fun c => .data (Port.constant c)
  ⟨outer, 0, ∅⟩

def localPort : Local X d K → P
  | .data p | .resume _ p => p

variable [DecidableEq K] {Γ : List (Binding (model d K) Op K (Fin d))}
  {v : (ι ⊕ Nat) → Comp (model d K)} {tbl : Table (ι ⊕ Nat) d K}
  {w : Local (ι ⊕ Nat) d K} {ctx : Locals (Comp (model d K))}
  {p q : Form (ι ⊕ Nat) d K}

def Safe (n : Nat) (tbl : D) : Prop :=
  ∀ i l, tbl.get i = some l → Closed n (localPort l)

theorem Safe.weaken (h : Safe n tbl) (le : n ≤ m) : Safe m tbl :=
  fun i l found => (h i l found).weaken le

theorem Safe.push (h : Safe n tbl) (hw : Closed n (localPort w)) :
    Safe n (tbl.push (some w)) := by
  rintro (_ | i) l found
  · simp only [Table.get, Table.push, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel,
      Std.TreeMap.getElem?_insert_self, Option.join_some] at found
    cases found
    exact hw
  · rw [Table.get_push] at found
    exact h i l found

theorem Safe.data {p : P} (h : Safe n tbl) (hp : Closed n p) :
    Safe n (tbl.push (some (.data p))) :=
  h.push hp

theorem Safe.arm {p : P} (h : Safe n tbl) (sig : Signature M K) (hp : Closed n p) :
    Safe n (Dag.arm tbl sig p) :=
  (h.push (w := .resume (Comp.pure M sig.output) p) hp).data (Closed.constant _)

theorem agrees_data (h : Table.Agrees v tbl Γ) (p : P) :
    Table.Agrees v (tbl.push (some (.data p))) (.mono (p.read v) :: Γ) := by
  apply h.push
  intro l found
  cases found
  rfl

theorem agrees_arm (h : Table.Agrees v tbl Γ) (sig : Signature M K) (p : P) :
    Table.Agrees v (arm tbl sig p) (.mono (Comp.pure M sig.input) ::
      .mono (Comp.pure M (Comp.arrow M (Comp.pure M sig.output) (p.read v))) :: Γ) := by
  refine (h.push ?_).push ?_
  · intro l found
    cases found
    rfl
  · intro l found
    cases found
    rfl

theorem Safe.load (h : Safe n tbl) (hit : tbl.load i = some p) : Stable n p := by
  unfold Table.load at hit
  split at hit <;> try contradiction
  rename_i a found
  cases hit
  exact ⟨h i _ found, fun _ _ _ => Iff.rfl⟩

theorem Safe.call [DecidableEq ι] (h : Safe n tbl) (get : tbl.get i = some w)
    (hp : Stable n p) (hit : w.call p = some q) : Stable n q := by
  have hw := h i _ get
  unfold Local.call at hit
  split at hit <;> try contradiction
  · rename_i a result
    cases hit
    refine ⟨hw, fun v u e => ?_⟩
    rw [Circuit.conj_iff, Circuit.conj_iff]
    exact and_congr (hp.2 v u e) (hp.1.test e a)
  · rename_i t r u f fx
    cases hit
    refine ⟨fun v z e => Prod.ext rfl (combine_eq (hw.fx e) rfl), fun v z e => ?_⟩
    rw [Circuit.conj_iff, Circuit.conj_iff]
    exact and_congr (hp.2 v z e) (hp.1.test e (t, r))

theorem start_safe (k : Nat) (ctx : Locals C) : Safe 0 (start k ctx) := by
  intro i l found
  simp only [Table.get, start, Nat.not_lt_zero, ite_false, Nat.sub_zero] at found
  split at found
  · rename_i hi
    cases found
    exact Closed.slot (⟨i, hi⟩ : Fin k)
  · obtain ⟨c, _, rfl⟩ := Option.map_eq_some_iff.mp found
    exact Closed.constant c

theorem start_agrees (v : (Fin k ⊕ Nat) → C) (h : Matches ctx Γ) :
    Table.Agrees v (start k ctx)
      (((List.ofFn fun i => v (.inl i)).map Binding.mono) ++ Γ) := by
  intro i l found
  simp only [Table.get, start, Nat.not_lt_zero, ite_false, Nat.sub_zero] at found
  split at found
  · rename_i hi
    cases found
    rw [List.getElem?_append_left (by simpa using hi), List.getElem?_map,
      List.getElem?_ofFn, dite_eq_left hi]
    rfl
  · rename_i hi
    obtain ⟨c, get, rfl⟩ := Option.map_eq_some_iff.mp found
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_gt hi),
      List.length_map, List.length_ofFn]
    exact h _ c (Option.join_eq_some_iff.mp get)

end Yulang.Demand.Interface.Dag
