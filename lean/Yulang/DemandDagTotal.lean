import Yulang.DemandDagFixed
import Yulang.DemandDagReady

/-!
# Total evaluation of fixed consumers

A ready circuit has only upper tests on the internal cells and refers
strictly below its current fuel. A miss at cell i therefore has enough
fuel to check every test of the defining port. This argument does not
need a bound on the number or shape of distinct demands at each cell.
-/
namespace Yulang.Demand.Interface.Dag

open RecursiveEffects SignedStructural
open Inference (Comp)

variable {d n m k : Nat} {K Op ι : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "A" => Test (ι ⊕ Nat) d K
local notation "P" => Port (ι ⊕ Nat) d K

variable [DecidableEq K]
variable {lookup : Nat → Option (Port (ι ⊕ Nat) d K)}
  {q : Circuit (Test (ι ⊕ Nat) d K)}

local notation "S" => Answers d K
local notation "R" => Option (Bool × S × Nat)

omit [DecidableEq K] in
private theorem run_ready {atom : A → S → R}
    (spec : ∀ a, Usable n a → ∀ s, ∃ b t m, atom a s = some (b,t,m))
    (h : Ready n q) (s : S) :
    ∃ b t m, run atom q s = some (b,t,m) := by
  induction q generalizing s with
  | yes | no => exact ⟨_, _, _, rfl⟩
  | atom a => exact spec a h s
  | both p q l r =>
    obtain ⟨b, u, j, hl⟩ := l h.1 s
    cases b
    · exact ⟨false, u, j, by rw [run, hl]; rfl⟩
    · obtain ⟨c, t, m, hr⟩ := r h.2 u
      exact ⟨c, t, j + m, by rw [run, hl]; simp [hr]⟩
  | either p q l r =>
    obtain ⟨b, u, j, hl⟩ := l h.1 s
    cases b
    · obtain ⟨c, t, m, hr⟩ := r h.2 u
      exact ⟨c, t, j + m, by rw [run, hl]; simp [hr]⟩
    · exact ⟨true, u, j, by rw [run, hl]; rfl⟩

private theorem dispatch_ready {miss : Nat → Need d K → S → R} {w : ι → C}
    (spec : ∀ i, i < n → ∀ x s, ∃ b t m, miss i x s = some (b,t,m))
    (a : A) (h : Usable n a) (s : S) :
    ∃ b t m, dispatch w miss a s = some (b,t,m) := by
  have reg (i : Nat) (lt : i < n) (x : Need d K) :
      ∃ b t m, cached miss i x s = some (b,t,m) := by
    unfold cached
    split
    · exact ⟨_, _, _, rfl⟩
    split
    · exact ⟨_, _, _, rfl⟩
    · exact spec i lt x s
  cases a with
  | lo i c =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr => exact False.elim h
  | value i t =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr i => exact reg i h (.value t)
  | row i r =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr i => exact reg i h (.row r)

private theorem resolve_ready (h : Ready n q) (dense : ∀ i, i < n → ∃ p, lookup i = some p)
    (older : ∀ i p, lookup i = some p → Earlier i p) (w : ι → C) (s : S) :
    ∃ b t m, run (resolveTest lookup w n) q s = some (b,t,m) := by
  induction n generalizing q s with
  | zero =>
    rw [resolveTest]
    refine run_ready (dispatch_ready ?_) h s
    intro i lt
    exact False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    rw [resolveTest]
    refine run_ready (dispatch_ready ?_) h s
    intro i lt x s
    obtain ⟨p, get⟩ := dense i lt
    have ready := ((older i p get).weaken (Nat.le_of_lt_succ lt)).ready x
    obtain ⟨b, t, m, hit⟩ := ih ready (fun j hj => dense j (Nat.lt_succ_of_lt hj)) s
    exact ⟨b, record t i x b, m+1, by simp [get, hit]⟩

theorem Ready.evaluateFrom_total (h : Ready n q)
    (dense : ∀ i, i < n → ∃ p, lookup i = some p)
    (older : ∀ i p, lookup i = some p → Earlier i p) (w : ι → C) (initial : Seen d K) :
    ∃ b m, evaluateFrom lookup n w q initial = some (b,m) := by
  obtain ⟨b, _, m, hit⟩ := resolve_ready h dense older w ⟨initial, .empty⟩
  exact ⟨b, m, by rw [evaluateFrom, hit]; rfl⟩

variable {s : Op → Signature (model d K) K} {ctx : Locals (Comp (model d K))}
  {x : Expr Op K (Fin d)} {g : Graph k d K}

theorem Represents.measure_total (ok : Represents s ctx x g) (w : Fin k → C) (p : Circuit C) :
    ∃ ans n, g.measure w p = some (ans,n) := by
  unfold Graph.measure
  split
  · exact (Ready.subst p ok.root.test_ready).evaluateFrom_total ok.valid.dense ok.earlier w _
  · exact ⟨_, _, rfl⟩

theorem Represents.fixed_total (ok : Represents s ctx x g) (w : Fin k → C) (p : Circuit C) :
    ∃ ans, g.fixed w p = some ans := by
  obtain ⟨ans, _, hit⟩ := ok.measure_total w p
  exact ⟨ans, by rw [Graph.fixed, hit]; rfl⟩

/-! Symbolic consumers may require both sides of an alternative. The
same scope bound provides enough fuel independently on each side. -/

local notation "B" => Test ι d K
local notation "Z" => Option (Circuit B × Seen d K × Nat)

omit [DecidableEq K] in
private theorem walk_ready {atom : A → Seen d K → Z}
    (spec : ∀ a, Usable n a → ∀ s, ∃ p t m, atom a s = some (p,t,m))
    (h : Ready n q) (s : Seen d K) :
    ∃ p t m, walk atom q s = some (p,t,m) := by
  induction q generalizing s with
  | yes | no => exact ⟨_, _, _, rfl⟩
  | atom a => exact spec a h s
  | both p q l r =>
    obtain ⟨x, u, j, hx⟩ := l h.1 s
    obtain ⟨y, t, m, hy⟩ := r h.2 u
    exact ⟨x.conj y, t, j + m, by rw [walk, hx]; simp [hy]⟩
  | either p q l r =>
    obtain ⟨x, u, j, hx⟩ := l h.1 s
    obtain ⟨y, t, m, hy⟩ := r h.2 s
    exact ⟨x.disj y, s, j + m, by rw [walk, hx]; simp [hy]⟩

private theorem route_ready {miss : Nat → Need d K → Seen d K → Z}
    (spec : ∀ i, i < n → ∀ x s, ∃ p t m, miss i x s = some (p,t,m))
    (a : A) (h : Usable n a) (s : Seen d K) :
    ∃ p t m, route miss a s = some (p,t,m) := by
  have reg (i : Nat) (lt : i < n) (x : Need d K) :
      ∃ p t m, visit miss i x s = some (p,t,m) := by
    unfold visit
    split
    · exact ⟨_, _, _, rfl⟩
    · exact spec i lt x s
  cases a with
  | lo i c =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr => exact False.elim h
  | value i t =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr i => exact reg i h (.value t)
  | row i r =>
    cases i with
    | inl => exact ⟨_, _, _, rfl⟩
    | inr i => exact reg i h (.row r)

theorem Ready.walk_total (h : Ready n q) (dense : ∀ i, i < n → ∃ p, lookup i = some p)
    (older : ∀ i p, lookup i = some p → Earlier i p) (s : Seen d K) :
    ∃ p t m, walk (step lookup n) q s = some (p,t,m) := by
  induction n generalizing q s with
  | zero =>
    rw [step]
    refine walk_ready (route_ready ?_) h s
    intro i lt
    exact False.elim (Nat.not_lt_zero i lt)
  | succ n ih =>
    rw [step]
    refine walk_ready (route_ready ?_) h s
    intro i lt x s
    obtain ⟨p, get⟩ := dense i lt
    have ready := ((older i p get).weaken (Nat.le_of_lt_succ lt)).ready x
    obtain ⟨r, t, m, hit⟩ := ih ready (fun j hj => dense j (Nat.lt_succ_of_lt hj)) s
    exact ⟨r, t.add i x, m+1, by simp [get, hit]⟩

theorem pack_total {a : Arena k d K} {p : Form (Fin k ⊕ Nat) d K} (ha : a.Valid)
    (older : ∀ i t, a.lookup i = some t → Earlier i t) (guard : Ready a.size p.guard) :
    ∃ g, pack a p = some g := by
  obtain ⟨r, t, m, hit⟩ := guard.walk_total ha.dense older .empty
  exact ⟨⟨a, p.port, r, t, m⟩, by rw [pack, discharge, hit]; rfl⟩

theorem Represents.project_total (ok : Represents s ctx x g)
    {u : Circuit (Test (Fin k ⊕ Nat) d K)} (h : Ready g.arena.size u) :
    ∃ r m, g.project u = some (r,m) := by
  obtain ⟨r, _, m, hit⟩ := h.walk_total ok.valid.dense ok.earlier g.assumed
  exact ⟨g.guard.conj r, m, by rw [Graph.project, hit]; rfl⟩

theorem Represents.result_total (ok : Represents s ctx x g) (c : C) :
    ∃ r m, g.result c = some (r,m) :=
  ok.project_total (ok.root.test_ready c)

theorem Represents.shared_total (ok : Represents s ctx x g) (p : Circuit C) :
    ∃ r m, g.shared p = some (r,m) := by
  apply ok.project_total
  unfold Graph.goals Graph.expand
  apply Ready.subst
  rintro (⟨i,c⟩ | c)
  · trivial
  · exact ok.root.test_ready c

end Yulang.Demand.Interface.Dag
