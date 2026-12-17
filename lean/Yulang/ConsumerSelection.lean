import Yulang.SchemeRow

/-!
Boundary::correlate before the nearest-consumer walks. All calls with
the same receiver reuse one complete reverse walk. A reachable tail counts
even if it also has forwarding predecessors. Only an absent forwarding key
can supply a strict alternative.
-/
namespace Yulang.ConsumerSelection

open BoundaryCut (Rows row)
open SchemeRow (Edge Path)

abbrev Pairs := List (Nat × Nat)
abbrev Report := Nat × List Nat × List Nat × Bool

private def valid (tails : List Nat) (fw : Rows) (r : Report) : Bool :=
  let (receiver, order, targets, bypass) := r
  ReachCertificate.check (row fw) [receiver] order &&
  targets == order.filter tails.contains &&
  bypass == (order.any fun i => !tails.contains i && !(fw.map Prod.fst).contains i)

private def active (tails : List Nat) (calls : Pairs) : List Nat :=
  if tails.isEmpty then [] else calls.map Prod.snd

private def same (xs ys : List Nat) := xs.all ys.contains && ys.all xs.contains

private def site (reports : List Report) (call : Nat × Nat) : Bool :=
  reports.any fun r => r.1 == call.2 && !r.2.2.1.isEmpty

private def select (call : Nat × Nat) (r : Report) : Option (Nat × Nat) :=
  match r with
  | (receiver, _, [target], false) =>
    if receiver == call.2 then some (call.1, target) else none
  | _ => none

/-- Reports are keyed by receiver. Sites and consumers are keyed by call
site. Both result tables are independent of hash iteration order. -/
def check (tails : List Nat) (forwarded : Rows) (calls : Pairs) (reports : List Report)
    (sites consumers : Pairs) : Bool :=
  decide (calls.map Prod.fst).Nodup && decide (reports.map Prod.fst).Nodup &&
  decide (sites.map Prod.fst).Nodup && decide (consumers.map Prod.fst).Nodup &&
  same (reports.map Prod.fst) (active tails calls) &&
  reports.all (valid tails forwarded) &&
  decide (sites.Perm (calls.filter (site reports))) &&
  decide (consumers.Perm (calls.flatMap fun c => reports.filterMap (select c)))

def Target (tails : List Nat) (fw : Rows) (receiver target : Nat) : Prop :=
  Path (Edge fw) target receiver ∧ target ∈ tails

def Endpoint (fw : Rows) (i : Nat) : Prop := i ∉ fw.map Prod.fst

def Bypass (tails : List Nat) (fw : Rows) (receiver : Nat) : Prop :=
  ∃ i, Path (Edge fw) i receiver ∧ i ∉ tails ∧ Endpoint fw i

def UniqueTarget (tails : List Nat) (fw : Rows) (receiver target : Nat) : Prop :=
  Target tails fw receiver target ∧ ∀ i, Target tails fw receiver i → i = target

variable {tails : List Nat} {fw : Rows} {calls sites consumers : Pairs}
    {reports : List Report} {r s t : Nat} {order targets : List Nat} {bypass : Bool}

private structure Checked (tails : List Nat) (fw : Rows) (calls : Pairs)
    (reports : List Report) (sites consumers : Pairs) : Prop where
  callsUnique : (calls.map Prod.fst).Nodup
  reportsUnique : (reports.map Prod.fst).Nodup
  sitesUnique : (sites.map Prod.fst).Nodup
  consumersUnique : (consumers.map Prod.fst).Nodup
  keys : ∀ r, r ∈ reports.map Prod.fst ↔ r ∈ active tails calls
  verified : ∀ report ∈ reports, valid tails fw report = true
  siteRows : sites.Perm (calls.filter (site reports))
  consumerRows : consumers.Perm (calls.flatMap fun c => reports.filterMap (select c))

private theorem checked (h : check tails fw calls reports sites consumers = true) :
    Checked tails fw calls reports sites consumers := by
  simp only [check, same, Bool.and_eq_true_iff, List.all_eq_true,
    List.contains_iff_mem, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨cs, rs⟩, ss⟩, os⟩, keys⟩, ok⟩, xs⟩, ys⟩ := h
  exact ⟨cs, rs, ss, os, fun r => ⟨keys.1 r, keys.2 r⟩, ok, xs, ys⟩

theorem nodup_of_check (h : check tails fw calls reports sites consumers = true) :
    (calls.map Prod.fst).Nodup ∧ (reports.map Prod.fst).Nodup ∧
    (sites.map Prod.fst).Nodup ∧ (consumers.map Prod.fst).Nodup := by
  have ok := checked h
  exact ⟨ok.callsUnique, ok.reportsUnique, ok.sitesUnique, ok.consumersUnique⟩

theorem reports_iff (h : check tails fw calls reports sites consumers = true) (receiver : Nat) :
    (∃ order targets bypass, (receiver, order, targets, bypass) ∈ reports) ↔
      tails ≠ [] ∧ ∃ s, (s, receiver) ∈ calls := by
  have keys := (checked h).keys receiver
  by_cases empty : tails = []
  · simpa [active, empty] using keys
  · simpa [active, empty] using keys

private theorem paths (h : ReachCertificate.check (row fw) [r] order = true) (i : Nat) :
    i ∈ order ↔ Path (Edge fw) i r := by
  rw [ReachCertificate.exact_of_check h]
  clear h
  constructor
  · intro reach
    induction reach with
    | seed start =>
      rw [List.mem_singleton.mp start]
      exact .refl _
    | step _ e ih => exact .step e ih
  · intro path
    induction path with
    | refl => exact .seed (by simp)
    | step e _ ih => exact .step ih e

/-- A present entry mapped to [] has no predecessors but is not an
endpoint. A walk may witness its own receiver with zero edges. -/
theorem endpoint_iff (i : Nat) : Endpoint fw i ↔ fw.lookup i = none := by
  simp [Endpoint, List.lookup_eq_none_iff]
  exact ⟨fun no _ b mem eq => no b (eq.symm ▸ mem), fun no b mem => no i b mem rfl⟩

theorem report_exact (h : check tails fw calls reports sites consumers = true)
    (mem : (r, order, targets, bypass) ∈ reports) :
    order.Nodup ∧ targets.Nodup ∧
    (∀ i, i ∈ order ↔ Path (Edge fw) i r) ∧
    (∀ i, i ∈ targets ↔ Target tails fw r i) ∧
    (bypass = true ↔ Bypass tails fw r) := by
  have ok := (checked h).verified _ mem
  simp only [valid, Bool.and_eq_true_iff, beq_iff_eq] at ok
  obtain ⟨⟨walk, rfl⟩, rfl⟩ := ok
  have nd := ReachCertificate.nodup_of_check walk
  refine ⟨nd, List.Pairwise.filter _ nd, paths walk, ?_, ?_⟩
  · simp only [Target, List.mem_filter, List.contains_iff_mem, paths walk, implies_true]
  · simp only [Bypass, Endpoint, List.any_eq_true, Bool.and_eq_true_iff,
      Bool.not_eq_true', ← Bool.not_eq_true, List.contains_iff_mem, paths walk]

private theorem exists_report (h : check tails fw calls reports sites consumers = true)
    (call : (s, r) ∈ calls) (target : Target tails fw r t) :
    ∃ order targets bypass, (r, order, targets, bypass) ∈ reports :=
  (reports_iff h r).mpr ⟨fun eq => List.not_mem_nil (eq ▸ target.2), s, call⟩

theorem sites_iff (h : check tails fw calls reports sites consumers = true)
    (s r : Nat) :
    (s, r) ∈ sites ↔ (s, r) ∈ calls ∧ ∃ t, Target tails fw r t := by
  rw [(checked h).siteRows.mem_iff, List.mem_filter]
  simp only [site, List.any_eq_true, Bool.and_eq_true_iff, beq_iff_eq,
    Bool.not_eq_true', List.isEmpty_eq_false_iff]
  constructor
  · rintro ⟨call, ⟨receiver, order, targets, bypass⟩, mem, eq, more⟩
    change receiver = r at eq
    subst receiver
    obtain ⟨t, ht⟩ := List.exists_mem_of_ne_nil _ more
    exact ⟨call, t, ((report_exact h mem).2.2.2.1 t).mp ht⟩
  · rintro ⟨call, t, target⟩
    obtain ⟨order, targets, bypass, mem⟩ := exists_report h call target
    have ht := ((report_exact h mem).2.2.2.1 t).mpr target
    exact ⟨call, _, mem, rfl, fun (empty : targets = []) => List.not_mem_nil (empty ▸ ht)⟩

private theorem singleton_iff (h : check tails fw calls reports sites consumers = true)
    (mem : (r, order, targets, bypass) ∈ reports) (t : Nat) :
    targets = [t] ↔ UniqueTarget tails fw r t := by
  obtain ⟨_, nd, _, found, _⟩ := report_exact h mem
  rw [← List.perm_singleton, List.perm_ext_iff_of_nodup nd (by simp)]
  simp only [found, List.mem_singleton]
  exact ⟨fun eq => ⟨(eq t).mpr rfl, fun i => (eq i).mp⟩,
    fun ⟨target, unique⟩ i => ⟨unique i, fun eq => eq.symm ▸ target⟩⟩

private theorem select_iff {call : Nat × Nat} {report : Report} :
    select call report = some (s, t) ↔
      call.1 = s ∧ report.1 = call.2 ∧ report.2.2.1 = [t] ∧ report.2.2.2 = false := by
  obtain ⟨receiver, order, targets, bypass⟩ := report
  match targets with
  | [] => simp [select]
  | _ :: _ :: _ => simp [select]
  | [x] =>
    cases bypass <;> simp [select, and_comm, and_assoc]

/-- A call is a consumer just when its receiver has a unique reachable
tail and there is no strict alternative, even along a different branch. -/
theorem consumers_iff (h : check tails fw calls reports sites consumers = true)
    (s t : Nat) :
    (s, t) ∈ consumers ↔
      ∃ r, (s, r) ∈ calls ∧ UniqueTarget tails fw r t ∧ ¬Bypass tails fw r := by
  rw [(checked h).consumerRows.mem_iff]
  simp only [List.mem_flatMap, List.mem_filterMap, select_iff]
  constructor
  · rintro ⟨⟨site, receiver⟩, call, ⟨r, order, targets, bypass⟩, mem, eq, key, ts, no⟩
    change site = s at eq
    change r = receiver at key
    subst site r
    exact ⟨receiver, call, (singleton_iff h mem t).mp ts,
      fun strict => Bool.false_ne_true (no.symm.trans ((report_exact h mem).2.2.2.2.mpr strict))⟩
  · rintro ⟨r, call, unique, no⟩
    obtain ⟨order, targets, bypass, mem⟩ := exists_report h call unique.1
    have strict := (report_exact h mem).2.2.2.2
    exact ⟨_, call, _, mem, rfl, rfl, (singleton_iff h mem t).mpr unique,
      Bool.eq_false_iff.mpr (fun yes => no (strict.mp yes))⟩

theorem skipped (h : check tails fw calls reports sites consumers = true)
    (early : tails = [] ∨ calls = []) :
    reports = [] ∧ sites = [] ∧ consumers = [] := by
  have none : reports = [] := by
    refine List.eq_nil_iff_forall_not_mem.mpr ?_
    rintro ⟨r, order, targets, bypass⟩ mem
    obtain ⟨nonempty, s, call⟩ := (reports_iff h r).mp ⟨_, _, _, mem⟩
    exact List.not_mem_nil (early.resolve_left nonempty ▸ call)
  subst reports
  have ok := checked h
  have xs := ok.siteRows
  have ys := ok.consumerRows
  rw [List.filter_eq_nil_iff.mpr (by simp [site])] at xs
  rw [List.flatMap_eq_nil_iff.mpr (by simp)] at ys
  exact ⟨rfl, xs.eq_nil, ys.eq_nil⟩

end Yulang.ConsumerSelection
