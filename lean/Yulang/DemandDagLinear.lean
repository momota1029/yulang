import Yulang.DemandDagBuild
import Yulang.DemandRepeated

/-!
# Storage for shared interface expressions

Allocation is bounded by the number of source constructors. With leaf
bindings each newly stored port has a bounded number of symbolic nodes.
These counts exclude guards, the contents of concrete types and rows,
and the cost of table operations.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)
open Interface.Scale (visits)

variable {d k : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "P" => Port (Fin k ⊕ Nat) d K
local notation "D" => Table (Fin k ⊕ Nat) d K
local notation "G" => Arena k d K

variable {s : Op → Signature (model d K) K} {p q : Form (Fin k ⊕ Nat) d K}
  {x : Expr Op K (Fin d)} {a b c : Arena k d K}
  {tbl : Table (Fin k ⊕ Nat) d K}

theorem pin_size (h : some (pin a p) = some (b, q)) : b.size ≤ a.size + 1 := by
  unfold pin at h
  split at h
  · cases h
    exact Nat.le_succ _
  split at h
  · cases h
    exact Nat.le_succ _
  · cases h
    exact Nat.le_refl _

theorem build_size [DecidableEq K] (h : build s tbl a x = some (b,p)) :
    b.size ≤ a.size + Interface.Scale.visits x := by
  induction tbl, a, x using build.induct s generalizing b p with
  | case1 =>
    rw [build] at h
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    exact Nat.le_add_right ..
  | case2 | case3 =>
    cases h
    exact Nat.le_add_right ..
  | case4 _ _ _ _ ix iy | case5 _ _ _ _ ix iy | case6 _ _ _ _ ix iy
  | case11 _ _ _ _ ix iy | case12 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix hx
    have r := iy u hy
    have last := pin_size eq
    simp only [visits]
    omega
  | case7 _ _ _ _ ix | case8 _ _ _ _ ix | case9 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨u, hx, eq⟩ := Option.bind_eq_some_iff.mp h
    have l := ix hx
    have last := pin_size eq
    simp only [visits]
    omega
  | case10 _ _ _ _ _ ig ix iy | case14 _ _ _ _ _ _ ig ix iy =>
    rw [build] at h
    obtain ⟨t, hg, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    have g := ig hg
    have l := ix t hx
    have r := by first | exact iy u hy | exact iy t u hy
    have last := pin_size eq
    simp only [visits]
    omega
  | case13 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨_, _, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp tail
    have l := ix hx
    have last := pin_size eq
    simp only [visits]
    omega
  | case15 _ _ _ _ ix | case16 _ _ _ _ ix =>
    rw [build] at h
    case x_4 => assumption
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, sel, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    have l := ix hx
    simp only [visits]
    omega
  | case17 => simp_all only [build, reduceCtorEq]

/-- A known type, including an entire function type, is one symbolic leaf. -/
def outNodes : Output (Fin k ⊕ Nat) d K → Nat
  | .known _ | .slot _ => 1
  | .tag _ p => 1 + outNodes p
  | .pair p q | .join p q => 1 + outNodes p + outNodes q

def Small (t : P) : Prop := outNodes t.out ≤ 3 ∧ t.fx.nodeCount ≤ 6

/-- Every changed entry must be small, even if the initial arena is arbitrary. -/
def Bounded (a b : G) : Prop :=
  ∀ i t, b.lookup i = some t → a.lookup i = some t ∨ Small t

def Leaves (tbl : D) : Prop :=
  ∀ i l, tbl.get i = some l → (localPort l).leaf = true

theorem Bounded.refl (a : G) : Bounded a a := fun _ _ h => .inl h

theorem Bounded.trans (h : Bounded a b) (j : Bounded b c) : Bounded a c :=
  fun i t ht => (j i t ht).elim (h i t) Or.inr

theorem Leaves.push {l : Local (Fin k ⊕ Nat) d K} (h : Leaves tbl)
    (hl : (localPort l).leaf = true) : Leaves (tbl.push (some l)) := by
  rintro (_ | i) u hit
  · simp only [Table.get, Table.push, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel,
      Std.TreeMap.getElem?_insert_self, Option.join_some] at hit
    cases hit
    exact hl
  · rw [Table.get_push] at hit
    exact h i u hit

theorem start_leaves (k : Nat) (ctx : Locals C) : Leaves (start k ctx) := by
  intro i l hit
  simp only [Table.get, start, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hit
  split at hit
  · cases hit
    rfl
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    rfl

variable {t : Port (Fin k ⊕ Nat) d K}

private theorem leaf_nodes (h : t.leaf = true) :
    outNodes t.out = 1 ∧ t.fx.nodeCount = 1 := by
  unfold Port.leaf at h
  split at h <;> simp_all only [outNodes, Footprint.nodeCount, true_and, reduceCtorEq]

private theorem clean_leaf (h : t.leaf = true) : t.clean.leaf = true := by
  unfold Port.leaf at h
  unfold Port.clean
  split at h <;> first | contradiction | (rename_i e _; rw [e]; rfl)

private theorem link_leaf (i : Nat) (t : P) : (link i t).leaf = true := by
  unfold link
  split <;> split <;> rfl

private theorem pin_shape (ab : Bounded a b) (hp : Small p.port)
    (hit : some (pin b p) = some (c, q)) :
    Bounded a c ∧ q.port.leaf = true := by
  unfold pin at hit
  split at hit
  · rename_i leaf
    cases hit
    exact ⟨ab, leaf⟩
  split at hit
  · cases hit
    exact ⟨ab, link_leaf ..⟩
  · cases hit
    refine ⟨?_, link_leaf ..⟩
    intro i t get
    rw [Arena.push_lookup] at get
    split at get
    · cases get
      exact .inr hp
    · exact ab i t get

private theorem merge_le (x y : Output (Fin k ⊕ Nat) d K) :
    outNodes (x.merge y) ≤ 1 + outNodes x + outNodes y := by
  unfold Output.merge
  split
  · split
    · simp [outNodes]
    · exact Nat.le_refl _
  · exact Nat.le_refl _

private theorem combine_le {u v : Footprint (Fin k ⊕ Nat) d K} {m n : Nat}
    (hu : u.nodeCount ≤ m) (hv : v.nodeCount ≤ n) :
    (u.combine v).nodeCount ≤ 1 + m + n :=
  Nat.le_trans (Footprint.combine_size_le u v) (Nat.add_le_add (Nat.add_le_add_left hu _) hv)

private theorem joins_le {u v : P} (hu : u.leaf = true) (hv : v.leaf = true) :
    (u.fx.combine v.fx).nodeCount ≤ 3 :=
  combine_le (Nat.le_of_eq (leaf_nodes hu).2) (Nat.le_of_eq (leaf_nodes hv).2)

private theorem together_small {o : Output (Fin k ⊕ Nat) d K}
    (hx : p.port.leaf = true) (hy : q.port.leaf = true) (ho : outNodes o ≤ 3) :
    Small (p.together q o).port :=
  ⟨ho, Nat.le_trans (joins_le hx hy) (by decide)⟩

private theorem leaf_small (h : t.leaf = true) : Small t :=
  ⟨Nat.le_trans (Nat.le_of_eq (leaf_nodes h).1) (by decide),
   Nat.le_trans (Nat.le_of_eq (leaf_nodes h).2) (by decide)⟩

private theorem merge_small {u v : P} (hu : u.leaf = true) (hv : v.leaf = true) :
    outNodes (u.out.merge v.out) ≤ 3 := by
  apply Nat.le_trans (merge_le _ _)
  rw [(leaf_nodes hu).1, (leaf_nodes hv).1]
  decide

private theorem call_small [DecidableEq K] {f : Local (Fin k ⊕ Nat) d K}
    (hf : (localPort f).leaf = true) (hit : f.call p = some q) : Small q.port := by
  unfold Local.call at hit
  split at hit <;> try contradiction
  · cases hit
    exact leaf_small hf
  · rename_i t r u f fx
    cases hit
    refine ⟨show 1 ≤ 3 by decide, ?_⟩
    have row : fx.nodeCount ≤ 1 := Nat.le_of_eq (leaf_nodes hf).2
    exact Nat.le_trans (combine_le row (v := .known f) (n := 1) (Nat.le_refl _)) (by decide)

theorem build_shape [DecidableEq K] (env : Leaves tbl) (h : build s tbl a x = some (b,p)) :
    Bounded a b ∧ p.port.leaf = true := by
  induction tbl, a, x using build.induct s generalizing b p with
  | case1 =>
    rw [build] at h
    obtain ⟨_, load, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    unfold Table.load at load
    split at load <;> try contradiction
    rename_i _ found
    cases load
    exact ⟨.refl _, env _ _ found⟩
  | case2 | case3 =>
    cases h
    exact ⟨.refl _, rfl⟩
  | case4 _ _ _ _ ix iy | case5 _ _ _ _ ix iy | case6 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, l⟩ := ix env hx
    obtain ⟨bc, r⟩ := iy u env hy
    refine pin_shape (ab.trans bc) ?_ eq
    apply together_small l r
    simp only [outNodes, (leaf_nodes l).1, (leaf_nodes r).1] <;> decide
  | case7 _ _ _ _ ix | case8 _ _ _ _ ix | case9 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨u, hx, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ab, l⟩ := ix env hx
    refine pin_shape ab ?_ eq
    simp only [Small, Form.tag, Form.request, Form.wrap, outNodes, Footprint.nodeCount,
      (leaf_nodes l).1, (leaf_nodes l).2]
    first
      | decide
      | refine ⟨by decide, Nat.le_trans (Footprint.combine_size_le _ _) ?_⟩
        rw [(leaf_nodes l).2]
        change 1 + 1 + 1 ≤ 6
        decide
  | case10 _ _ _ _ _ ig ix iy =>
    rw [build] at h
    obtain ⟨t, hg, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, g⟩ := ig env hg
    obtain ⟨bc, l⟩ := ix t env hx
    obtain ⟨cd, r⟩ := iy u env hy
    refine pin_shape ((ab.trans bc).trans cd) ⟨merge_small l r, ?_⟩ eq
    exact Nat.le_trans (combine_le (Nat.le_of_eq (leaf_nodes g).2) (joins_le l r)) (by decide)
  | case11 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, l⟩ := ix env hx
    obtain ⟨bc, r⟩ := iy u (env.push (clean_leaf l)) hy
    exact pin_shape (ab.trans bc) (together_small l r (leaf_small r).1) eq
  | case12 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, l⟩ := ix env hx
    obtain ⟨bc, r⟩ := iy u (env.push l) hy
    refine pin_shape (ab.trans bc) ?_ eq
    exact leaf_small r
  | case13 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨f, get, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, call, eq⟩ := Option.bind_eq_some_iff.mp tail
    exact pin_shape (ix env hx).1 (call_small (env _ f get) call) eq
  | case14 _ _ op _ _ _ ig ix iy =>
    rw [build] at h
    obtain ⟨t, hg, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, g⟩ := ig env hg
    obtain ⟨bc, l⟩ := ix t (env.push (clean_leaf g)) hx
    have res := env.push (l := .resume (Comp.pure M (s op).output) t.2.port) g
    obtain ⟨cd, r⟩ := iy t u (res.push rfl) hy
    refine pin_shape ((ab.trans bc).trans cd) ⟨merge_small l r, ?_⟩ eq
    have mask : (t.2.port.fx.mask (s op).key).nodeCount ≤ 2 := by
      rw [Footprint.nodeCount, (leaf_nodes g).2]
      decide
    exact combine_le mask (joins_le l r)
  | case15 _ _ _ _ ix | case16 _ _ _ _ ix =>
    rw [build] at h
    case x_4 => assumption
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, sel, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    exact ⟨(ix env hx).1, select_leaf sel⟩
  | case17 => simp_all only [build, reduceCtorEq]

theorem build_start [DecidableEq K] {ctx : Locals C}
    (h : build s (start k ctx) .empty x = some (b,p)) :
    b.size ≤ visits x ∧ p.port.leaf = true ∧ ∀ i t, b.lookup i = some t → Small t := by
  obtain ⟨cells, leaf⟩ := build_shape (start_leaves k ctx) h
  refine ⟨by simpa only [Arena.empty, Nat.zero_add] using build_size h, leaf, ?_⟩
  intro i t found
  exact (cells i t found).resolve_left (by simp [Arena.empty, Arena.lookup])

end Yulang.Demand.Interface.Dag
