import Yulang.DemandDagLinear
import Yulang.DemandDagReady

/-!
# Allocation order bounds all port references

The table, result and guard may use any existing cell. The defining port
of a cell may refer only to strictly smaller register numbers. This is
a syntactic bound, including references beneath masks and boundaries.
-/

namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d k n m : Nat} {K Op : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "P" => Port (Fin k ⊕ Nat) d K
local notation "D" => Table (Fin k ⊕ Nat) d K
local notation "G" => Arena k d K

variable {s : Op → Signature (model d K) K} {p q : Form (Fin k ⊕ Nat) d K}
  {x : Expr Op K (Fin d)} {a b : Arena k d K}
  {tbl : Table (Fin k ⊕ Nat) d K}

namespace Order

private def Ordered (a : G) : Prop :=
  ∀ i t, a.lookup i = some t → i < a.size ∧ Earlier i t

private def Env (n : Nat) (tbl : D) : Prop :=
  ∀ i l, tbl.get i = some l → Earlier n (localPort l)

private theorem Env.weaken (h : Env n tbl) (le : n ≤ m) : Env m tbl :=
  fun i l get => (h i l get).weaken le

private theorem Env.push {l : Local (Fin k ⊕ Nat) d K} (h : Env n tbl)
    (hl : Earlier n (localPort l)) : Env n (tbl.push (some l)) := by
  rintro (_ | i) u hit
  · simp only [Table.get, Table.push, Nat.zero_lt_succ, ite_true, Nat.add_sub_cancel,
      Std.TreeMap.getElem?_insert_self, Option.join_some] at hit
    cases hit
    exact hl
  · rw [Table.get_push] at hit
    exact h i u hit

private theorem initial (k : Nat) (ctx : Locals C) : Env 0 (start k ctx) := by
  intro i l hit
  simp only [Table.get, start, Nat.not_lt_zero, ite_false, Nat.sub_zero] at hit
  split at hit
  · cases hit
    exact ⟨trivial, trivial⟩
  · obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp hit
    exact ⟨trivial, trivial⟩

private theorem linked {p : P} {i : Nat} (hp : Earlier n p) (lt : i < n) :
    Earlier n (link i p) := by
  constructor
  · have hout := hp.1
    dsimp only [link]
    split <;> first | exact lt | (rename_i eq; rw [eq] at hout; exact hout)
  · have hfx := hp.2
    dsimp only [link]
    split <;> first | exact lt | (rename_i eq; rw [eq] at hfx; exact hfx)

private theorem pin_order (le : n ≤ a.size) (ha : Ordered a) (hp : Earlier a.size p.port)
    (guard : Ready a.size p.guard) (hit : some (pin a p) = some (b, q)) :
    n ≤ b.size ∧ Ordered b ∧ Earlier b.size q.port ∧ Ready b.size q.guard := by
  unfold pin at hit
  split at hit
  · cases hit
    exact ⟨le, ha, hp, guard⟩
  split at hit
  · rename_i i get
    cases hit
    exact ⟨le, ha, linked hp (ha i _ (Arena.find_ok get)).1, guard⟩
  · cases hit
    refine ⟨Nat.le_succ_of_le le, ?_, linked (hp.weaken (Nat.le_succ _)) (Nat.lt_succ_self _),
      guard.weaken (Nat.le_succ _)⟩
    intro i t get
    rw [Arena.push_lookup] at get
    split at get
    · rename_i eq
      subst i
      cases get
      exact ⟨Nat.lt_succ_self _, hp⟩
    · exact ⟨Nat.lt_succ_of_lt (ha i t get).1, (ha i t get).2⟩

private theorem merge {x y : Output (Fin k ⊕ Nat) d K} (l : EarlierOut n x) (r : EarlierOut n y) :
    EarlierOut n (x.merge y) := by
  unfold Output.merge
  split
  · split
    · exact l
    · exact ⟨l, r⟩
  · exact ⟨l, r⟩

private theorem combine {x y : Footprint (Fin k ⊕ Nat) d K} (l : EarlierFx n x) (r : EarlierFx n y) :
    EarlierFx n (x.combine y) := by
  unfold Footprint.combine
  split
  · exact r
  · exact l
  · split
    · exact l
    · exact ⟨l, r⟩
  · exact ⟨l, r⟩

private theorem call [DecidableEq K] {f : Local (Fin k ⊕ Nat) d K}
    (hf : Earlier n (localPort f)) (hp : Earlier n p.port) (hg : Ready n p.guard)
    (hit : f.call p = some q) : Earlier n q.port ∧ Ready n q.guard := by
  unfold Local.call at hit
  split at hit <;> try contradiction
  · cases hit
    exact ⟨hf, hg.conj (hp.test_ready _)⟩
  · cases hit
    exact ⟨⟨trivial, combine hf.2 trivial⟩, hg.conj (hp.test_ready _)⟩

private theorem selection {first : Bool} (ha : Ordered a) (hp : Earlier a.size p.port)
    (hg : Ready a.size p.guard) (hit : select a first p = some q) :
    Earlier a.size q.port ∧ Ready a.size q.guard := by
  obtain ⟨lr, get, rfl, _⟩ := selected hit
  refine ⟨⟨?_, hp.2⟩, hg⟩
  unfold pairOutputs at get
  split at get <;> try contradiction
  · cases get
    cases first <;> trivial
  · split at get <;> try contradiction
    rename_i l r fx found
    cases get
    obtain ⟨lt, pair⟩ := ha _ _ found
    have h : EarlierOut a.size l ∧ EarlierOut a.size r := (pair.weaken (Nat.le_of_lt lt)).1
    cases first
    · exact h.2
    · exact h.1

private theorem build_order [DecidableEq K] (ha : Ordered a) (env : Env a.size tbl)
    (h : build s tbl a x = some (b,p)) :
    a.size ≤ b.size ∧ Ordered b ∧ Earlier b.size p.port ∧ Ready b.size p.guard := by
  induction tbl, a, x using build.induct s generalizing b p with
  | case1 =>
    rw [build] at h
    obtain ⟨_, load, eq⟩ := Option.bind_eq_some_iff.mp h
    cases eq
    unfold Table.load at load
    split at load <;> try contradiction
    rename_i _ found
    cases load
    exact ⟨Nat.le_refl _, ha, env _ _ found, trivial⟩
  | case2 | case3 =>
    cases h
    exact ⟨Nat.le_refl _, ha, ⟨trivial, trivial⟩, trivial⟩
  | case4 _ _ _ _ ix iy | case5 _ _ _ _ ix iy | case6 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    obtain ⟨bc, hc, r, gr⟩ := iy u hb (env.weaken ab) hy
    have left := l.weaken bc
    refine pin_order (Nat.le_trans ab bc) hc ⟨?_, combine left.2 r.2⟩ ((gl.weaken bc).conj gr) eq
    first | exact left.1 | exact r.1 | exact ⟨left.1, r.1⟩
  | case7 _ _ _ _ ix | case8 _ _ _ _ ix | case9 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨u, hx, eq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    refine pin_order ab hb ?_ ?_ eq
    · first | exact ⟨l.1, l.2⟩ | exact ⟨trivial, combine l.2 trivial⟩
    · first | exact gl | exact gl.conj (l.1.ready _)
  | case10 _ _ _ _ _ ig ix iy =>
    rw [build] at h
    obtain ⟨t, hg, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, g, gg⟩ := ig ha env hg
    obtain ⟨bc, hc, l, gl⟩ := ix t hb (env.weaken ab) hx
    obtain ⟨cd, hd, r, gr⟩ := iy u hc (env.weaken (Nat.le_trans ab bc)) hy
    have bd := Nat.le_trans bc cd
    have left := l.weaken cd
    refine pin_order (Nat.le_trans ab bd) hd
      ⟨merge left.1 r.1, combine (g.weaken bd).2 (combine left.2 r.2)⟩ ?_ eq
    exact ((gg.weaken bd).conj ((g.weaken bd).1.ready _)).conj ((gl.weaken cd).conj gr)
  | case11 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    obtain ⟨bc, hc, r, gr⟩ := iy u hb ((env.weaken ab).push ⟨l.1, trivial⟩) hy
    refine pin_order (Nat.le_trans ab bc) hc ?_ ((gl.weaken bc).conj gr) eq
    exact ⟨r.1, combine (l.weaken bc).2 r.2⟩
  | case12 _ _ _ _ ix iy =>
    rw [build] at h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    obtain ⟨bc, hc, r, gr⟩ := iy u hb ((env.weaken ab).push l) hy
    refine pin_order (Nat.le_trans ab bc) hc ?_ ((gl.weaken bc).conj gr) eq
    exact r
  | case13 _ _ _ _ ix =>
    rw [build] at h
    obtain ⟨f, get, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_, ok, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    obtain ⟨pout, guard⟩ := call ((env _ f get).weaken ab) l gl ok
    exact pin_order ab hb pout guard eq
  | case14 _ _ op _ _ _ ig ix iy =>
    rw [build] at h
    obtain ⟨t, hg, rest⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨u, hx, tail⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨w, hy, eq⟩ := Option.bind_eq_some_iff.mp tail
    obtain ⟨ab, hb, g, gg⟩ := ig ha env hg
    obtain ⟨bc, hc, l, gl⟩ := ix t hb ((env.weaken ab).push ⟨g.1, trivial⟩) hx
    have res := (env.weaken ab).push (l := .resume (Comp.pure M (s op).output) t.2.port) g
    obtain ⟨cd, hd, r, gr⟩ := iy t u hc ((res.weaken bc).push ⟨trivial, trivial⟩) hy
    have bd := Nat.le_trans bc cd
    have left := l.weaken cd
    refine pin_order (Nat.le_trans ab bd) hd ⟨merge left.1 r.1, ?_⟩
      ((gg.weaken bd).conj ((gl.weaken cd).conj gr)) eq
    apply combine
    · exact (g.weaken bd).2
    · exact combine left.2 r.2
  | case15 _ _ _ _ ix | case16 _ _ _ _ ix =>
    rw [build] at h
    case x_4 => assumption
    obtain ⟨⟨b, u⟩, hx, tail⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, sel, eq⟩ := Option.bind_eq_some_iff.mp tail
    cases eq
    obtain ⟨ab, hb, l, gl⟩ := ix ha env hx
    exact ⟨ab, hb, selection hb l gl sel⟩
  | case17 => simp_all only [build, reduceCtorEq]

private theorem empty : Ordered (Arena.empty : G) := by
  intro i t get
  simp [Arena.empty, Arena.lookup] at get

end Order

theorem build_ready [DecidableEq K] {ctx : Locals C}
    (h : build s (start k ctx) .empty x = some (a,p)) :
    Ready a.size p.guard :=
  (Order.build_order Order.empty (Order.initial k ctx) h).2.2.2

theorem build_earlier [DecidableEq K] {ctx : Locals C}
    (h : build s (start k ctx) .empty x = some (a,p)) :
    Earlier a.size p.port ∧ ∀ i t, a.lookup i = some t → Earlier i t := by
  obtain ⟨_, ha, hp, _⟩ := Order.build_order Order.empty (Order.initial k ctx) h
  exact ⟨hp, fun i t hit => (ha i t hit).2⟩

end Yulang.Demand.Interface.Dag
