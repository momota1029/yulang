import Yulang.ConsumerProjection
import Yulang.PlanRelease

/-!
Boundary::plan. Check the candidate lookup at *every* node of the result
region, including calls that must be ignored for a particular source.
The call permissions, contracts and handled keys are read from the same
immutable graph as the boundary. Concrete operations use a different
visibility predicate and are checked separately by PlanReplay.
-/
namespace Yulang.ConsumerPlans

open ConsumerProjection (Data)
open ConsumerSelection (UniqueTarget Bypass)
open PlanSelection (Mask Key Candidate)
open PlanReplay (Projected)
open SchemeRow (Path Edge)

structure Context where
  data : Data
  masks : List (Nat × Mask)
  contracts : List (Nat × Mask)
  handled : List (Nat × List Key)

structure Probe where
  to : Nat
  region : List Nat
  candidates : List Candidate
  mask : Mask
  plan : Option Projected

structure Attempt where
  src : Nat
  order : List Nat
  reached : List Nat
  probe : Option Probe

def receiver (ctx : Context) (a : Attempt) (site : Nat) : Option Nat :=
  (ctx.data.consumers.lookup site).filter fun _ => a.reached.contains site

def maskAt (table : List (Nat × Mask)) (i : Nat) : Mask :=
  (table.lookup i).getD (some [])

def candidate (ctx : Context) (a : Attempt) (site : Nat) : Candidate :=
  (site, (receiver ctx a site).map fun t => (t, maskAt ctx.masks site),
    (ctx.handled.lookup site).getD [])

def source (ctx : Context) (a : Attempt) (p : Probe) : PlanReplay.Source :=
  ⟨ctx.data.rows, [a.src], p.to, p.region, none, p.candidates, p.mask, true⟩

def project (ctx : Context) (a : Attempt) (p : Probe) : Bool :=
  p.mask == maskAt ctx.contracts a.src &&
  p.candidates == p.region.map (candidate ctx a) &&
  PlanReplay.check (source ctx a p) p.plan

def inspect (ctx : Context) (a : Attempt) : Bool :=
  ConsumerProjection.checkOrigin ctx.data a.src a.order a.reached &&
  match a.probe with
  | none => a.reached.isEmpty
  | some p => !a.reached.isEmpty && project ctx a p

def check (ctx : Context) (attempts : List Attempt) : Bool :=
  ConsumerProjection.check ctx.data &&
  ctx.masks.map Prod.fst == ctx.data.calls.map Prod.fst &&
  decide (ctx.contracts.map Prod.fst).Nodup &&
  decide (ctx.handled.map Prod.fst).Nodup &&
  attempts.all (inspect ctx)

variable {ctx : Context} {attempts : List Attempt} {a : Attempt} {p : Probe}

theorem boundary (h : check ctx attempts = true) :
    ConsumerProjection.check ctx.data = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact h.1.1.1.1

theorem origin (h : check ctx attempts = true) (mem : a ∈ attempts) :
    ConsumerProjection.checkOrigin ctx.data a.src a.order a.reached = true :=
  (Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a mem)).1

theorem skipped (h : check ctx attempts = true) (mem : a ∈ attempts) :
    a.probe = none ↔ ¬∃ s, a.src ∈ ctx.data.tails ∧ s ∈ ctx.data.sites.map Prod.fst ∧
      Path (Edge ctx.data.rows) a.src s := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a mem
  simp only [← ConsumerProjection.reached_iff (boundary h) (origin h mem)]
  cases e : a.probe with
  | none =>
    simp [inspect, e] at ok
    simp [ok.2]
  | some p =>
    simp [inspect, e] at ok
    obtain ⟨s, m⟩ := List.exists_mem_of_ne_nil _ ok.2.1
    exact iff_of_false (by simp) (fun n => n ⟨s, m⟩)

theorem replayed (h : check ctx attempts = true) (mem : a ∈ attempts)
    (e : a.probe = some p) :
    p.mask = maskAt ctx.contracts a.src ∧ p.candidates = p.region.map (candidate ctx a) ∧
    PlanReplay.check (source ctx a p) p.plan = true := by
  have ok := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 a mem
  simp only [inspect, e, project, Bool.and_eq_true_iff, beq_iff_eq] at ok
  exact ⟨ok.2.2.1.1, ok.2.2.1.2, ok.2.2.2⟩

def Target (d : Data) (src site target : Nat) : Prop :=
  src ∈ d.tails ∧ Path (Edge d.rows) src site ∧
  ∃ r, (site, r) ∈ d.calls ∧ UniqueTarget d.tails d.forwarded r target ∧ ¬Bypass d.tails d.forwarded r

theorem target_iff (h : check ctx attempts = true) (mem : a ∈ attempts) (site t : Nat) :
    receiver ctx a site = some t ↔ Target ctx.data a.src site t :=
  ConsumerProjection.consumer_lookup_iff (boundary h) (origin h mem) site t

private theorem region_iff (h : PlanReplay.check (source ctx a p) p.plan = true) (s : Nat) :
    s ∈ p.region ↔ Path (Edge ctx.data.rows) s p.to := by
  have reach : ReachCertificate.check (BoundaryCut.row ctx.data.rows) [p.to] p.region = true :=
    (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1).1
  rw [ReachCertificate.exact_of_check reach]
  constructor
  · intro seen
    induction seen with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact .refl _
    | step _ mem ih => exact .step mem ih
  · intro path
    clear reach
    generalize p.to = dst at path ⊢
    induction path with
    | refl => exact .seed (by simp)
    | step edge _ ih => exact .step ih edge

/-- The hidden-mode defaults in these fields are the defaults observed
when the formal has no explicit contract. Calls always have an inner mask. -/
theorem candidate_iff (h : check ctx attempts = true) (mem : a ∈ attempts)
    (e : a.probe = some p) (s t : Nat) (inner : Mask) (keys : List Key) :
    (s, some (t, inner), keys) ∈ p.candidates ↔
      Path (Edge ctx.data.rows) s p.to ∧ Target ctx.data a.src s t ∧
      inner = maskAt ctx.masks s ∧ keys = (ctx.handled.lookup s).getD [] := by
  obtain ⟨_, entries, raw⟩ := replayed h mem e
  rw [entries, List.mem_map, ← region_iff raw, ← target_iff h mem]
  constructor
  · rintro ⟨i, live, eq⟩
    have same : i = s := congrArg Prod.fst eq
    subst i
    cases selected : receiver ctx a s with
    | none => simp [candidate, selected] at eq
    | some u =>
      simp only [candidate, selected, Option.map_some, Prod.mk.injEq, Option.some.injEq] at eq
      exact ⟨live, congrArg some eq.2.1.1, eq.2.1.2.symm, eq.2.2.symm⟩
  · rintro ⟨live, pick, rfl, rfl⟩
    exact ⟨s, live, by simp [candidate, pick]⟩

/-- Eliminate the observed candidates, relay graph and consumer table.
A mask on a cut is exactly the intersection for this specific route. -/
theorem consume_iff (h : check ctx attempts = true) (mem : a ∈ attempts)
    (e : a.probe = some p) {q : Projected} (built : p.plan = some q)
    (s t : Nat) (m : Mask) :
    (∃ n : Nat, q.cuts[n]? = some s ∧
      (q.graph.map Prod.snd)[n + 1]? = some (.consume t m)) ↔
    s ≠ p.to ∧ s ≠ a.src ∧ Path (Edge ctx.data.rows) s p.to ∧
      Target ctx.data a.src s t ∧
      m = PlanSelection.intersect (maskAt ctx.contracts a.src) (maskAt ctx.masks s) := by
  obtain ⟨mask, _, replay⟩ := replayed h mem e
  rw [built] at replay
  rw [PlanReplay.transfer replay]
  simp only [PlanSelection.Selected, source, List.mem_singleton, reduceCtorEq,
    and_false, exists_false, or_false, PlanDecision.Test.consume.injEq]
  constructor
  · rintro ⟨stop, start, u, inner, ks, found, rfl, rfl⟩
    obtain ⟨path, target, rfl, _⟩ := (candidate_iff h mem e _ _ _ _).mp found
    exact ⟨stop, start, path, target, by rw [mask]⟩
  · rintro ⟨stop, start, path, target, rfl⟩
    exact ⟨stop, start, t, _, _, (candidate_iff h mem e _ _ _ _).mpr ⟨path, target, rfl, rfl⟩,
      rfl, by rw [mask]⟩

end Yulang.ConsumerPlans
