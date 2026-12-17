import Yulang.ConsumerSelection
import Yulang.ConsumerReach

/-!
Boundary::correlate uses the same selected sites both for the nearest
consumer walks and for collecting inputs per receiver target. A live site
creates a row even when all its inputs go through intervening consumers.
Only direct starts contribute members to that row.
-/
namespace Yulang.ConsumerProjection

open BoundaryCut (Rows row)
open ConsumerSelection (Pairs Report Target UniqueTarget Bypass)
open SchemeRow (Path Edge)

structure Data where
  tails : List Nat
  forwarded : Rows
  calls : Pairs
  reports : List Report
  sites : Pairs
  consumers : Pairs
  rows : Rows
  visits : Rows
  starts : Rows
  next : Rows
  order : List Nat
  live : List Nat
  inputs : Rows

private def targets (d : Data) (s : Nat) : List Nat :=
  match d.sites.lookup s with
  | none => []
  | some r =>
    match d.reports.lookup r with
    | none => []
    | some (_, ts, _) => ts

private def same (xs ys : List Nat) := xs.all ys.contains && ys.all xs.contains

private def direct (d : Data) (t : Nat) :=
  d.tails.filter fun src => (row d.starts src).any fun s => (targets d s).contains t

private def table (d : Data) : Bool :=
  decide (d.inputs.map Prod.fst).Nodup &&
  same (d.inputs.map Prod.fst) (d.live.flatMap (targets d)) &&
  d.inputs.all fun p => decide (p.2.Pairwise (· < ·)) && same p.2 (direct d p.1)

def check (d : Data) : Bool :=
  ConsumerSelection.check d.tails d.forwarded d.calls d.reports d.sites d.consumers &&
  ConsumerReach.check (d.consumers.map Prod.fst) (d.sites.map Prod.fst) d.tails
    d.rows d.visits d.starts d.next &&
  ConsumerReach.checkLive d.starts d.next d.order d.live &&
  table d

/-- Per-origin queries reuse the previously checked relay tables. -/
def checkOrigin (d : Data) (src : Nat) (order reached : List Nat) : Bool :=
  ConsumerReach.checkReached d.starts d.next src order reached

variable {d : Data} {src : Nat} {order reached : List Nat}

theorem parts (h : check d = true) :
    ConsumerSelection.check d.tails d.forwarded d.calls d.reports d.sites d.consumers = true ∧
    ConsumerReach.check (d.consumers.map Prod.fst) (d.sites.map Prod.fst) d.tails
      d.rows d.visits d.starts d.next = true ∧
    ConsumerReach.checkLive d.starts d.next d.order d.live = true := by
  simp only [check, Bool.and_eq_true_iff] at h
  exact ⟨h.1.1.1, h.1.1.2, h.1.2⟩

private theorem lookup_iff {α : Type} {ps : List (Nat × α)} {key : Nat} {v : α}
    (nd : (ps.map Prod.fst).Nodup) : ps.lookup key = some v ↔ (key, v) ∈ ps := by
  constructor
  · intro found
    obtain ⟨left, right, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact List.mem_iff_append.mpr ⟨left, right, eq⟩
  · intro mem
    obtain ⟨left, right, eq⟩ := List.mem_iff_append.mp mem
    rw [eq, List.map_append, List.map_cons, List.nodup_append] at nd
    refine List.lookup_eq_some_iff.mpr ⟨left, right, eq, ?_⟩
    intro x hx
    apply bne_iff_ne.mpr
    intro same
    exact nd.2.2 key (List.mem_map.mpr ⟨x, hx, same.symm⟩) key (by simp) rfl

private theorem targets_iff (h : check d = true) (s t : Nat) :
    t ∈ targets d s ↔ ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t := by
  have selection := (parts h).1
  obtain ⟨_, reports, sites, _⟩ := ConsumerSelection.nodup_of_check selection
  unfold targets
  constructor
  · intro mem
    split at mem
    · contradiction
    · next r site =>
      split at mem
      · contradiction
      · next _ ts _ report =>
        have found := ConsumerSelection.report_exact selection ((lookup_iff reports).mp report)
        exact ⟨r, (lookup_iff sites).mp site, (found.2.2.2.1 t).mp mem⟩
  · rintro ⟨r, site, target⟩
    have call := ((ConsumerSelection.sites_iff selection s r).mp site).1
    obtain ⟨_, _, _, report⟩ := (ConsumerSelection.reports_iff selection r).mpr
      ⟨fun eq => List.not_mem_nil (eq ▸ target.2), s, call⟩
    rw [(lookup_iff sites).mpr site]
    simp only [(lookup_iff reports).mpr report]
    exact ((ConsumerSelection.report_exact selection report).2.2.2.1 t).mpr target

private theorem same_iff {xs ys : List Nat} :
    same xs ys = true ↔ ∀ i, i ∈ xs ↔ i ∈ ys := by
  simp only [same, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h i => ⟨h.1 i, h.2 i⟩, fun h => ⟨fun i => (h i).mp, fun i => (h i).mpr⟩⟩

private theorem table_exact (h : check d = true) :
    (d.inputs.map Prod.fst).Nodup ∧
    (∀ t, t ∈ d.inputs.map Prod.fst ↔ t ∈ d.live.flatMap (targets d)) ∧
    ∀ p ∈ d.inputs, p.2.Pairwise (· < ·) ∧ ∀ i, i ∈ p.2 ↔ i ∈ direct d p.1 := by
  have valid : table d = true := (Bool.and_eq_true_iff.mp h).2
  simpa only [table, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, same_iff,
    and_assoc] using valid

theorem live_iff (h : check d = true) (s : Nat) :
    s ∈ d.live ↔ s ∈ d.sites.map Prod.fst ∧ ∃ i ∈ d.tails, Path (Edge d.rows) i s :=
  ConsumerReach.live_iff (parts h).2.1 (parts h).2.2 s

theorem input_key_iff (h : check d = true) (t : Nat) :
    (∃ xs, (t, xs) ∈ d.inputs) ↔
      ∃ s ∈ d.live, ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t := by
  have key := (table_exact h).2.1 t
  rw [List.mem_flatMap] at key
  simpa only [List.mem_map, Prod.exists, exists_and_right, exists_eq_right, targets_iff h] using key

private theorem starting_live (h : check d = true) {s : Nat} (start : s ∈ row d.starts src) :
    s ∈ d.live := by
  obtain ⟨tail, site, path⟩ :=
    (ConsumerReach.closure_iff (parts h).2.1 src s).mp (.seed start)
  exact (live_iff h s).mpr ⟨site, src, tail, path⟩

/-- No source reaches a target directly through a missing table row.
A start already witnesses that the corresponding site is live. -/
theorem input_iff (h : check d = true) (src t : Nat) :
    src ∈ row d.inputs t ↔
      ∃ s ∈ row d.starts src, ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t := by
  obtain ⟨nd, _, entries⟩ := table_exact h
  have member (xs : List Nat) (entry : (t, xs) ∈ d.inputs) :
      src ∈ row d.inputs t ↔ src ∈ d.tails ∧
        ∃ s ∈ row d.starts src, ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t := by
    rw [row, (lookup_iff nd).mpr entry, Option.getD_some, (entries (t, xs) entry).2 src]
    simp only [direct, List.mem_filter, List.any_eq_true, List.contains_iff_mem, targets_iff h]
  constructor
  · intro mem
    cases eq : d.inputs.lookup t with
    | none => simp [row, eq] at mem
    | some xs => exact ((member xs ((lookup_iff nd).mp eq)).mp mem).2
  · rintro ⟨s, start, found⟩
    obtain ⟨xs, entry⟩ := (input_key_iff h t).mpr ⟨s, starting_live h start, found⟩
    have tail := ((ConsumerReach.starts_iff (parts h).2.1 src s).mp start).1
    exact (member xs entry).mpr ⟨tail, s, start, found⟩

/-- A concrete row, including its strict sort order. Its existence is
independent of whether the list of direct inputs is empty. -/
theorem inputs_iff (h : check d = true) (t : Nat) (xs : List Nat) :
    (t, xs) ∈ d.inputs ↔
      (∃ s ∈ d.live, ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t) ∧
      xs.Pairwise (· < ·) ∧
      ∀ src, src ∈ xs ↔
        ∃ s ∈ row d.starts src, ∃ r, (s, r) ∈ d.sites ∧ Target d.tails d.forwarded r t := by
  obtain ⟨nd, _, entries⟩ := table_exact h
  have eq (ys : List Nat) (entry : (t, ys) ∈ d.inputs) : row d.inputs t = ys := by
    rw [row, (lookup_iff nd).mpr entry, Option.getD_some]
  constructor
  · intro entry
    refine ⟨(input_key_iff h t).mp ⟨xs, entry⟩, (entries _ entry).1, ?_⟩
    intro src
    rw [← input_iff h, eq _ entry]
  · rintro ⟨live, sorted, inputs⟩
    obtain ⟨ys, entry⟩ := (input_key_iff h t).mpr live
    have sorted' : ys.Pairwise (· < ·) := (entries _ entry).1
    have perm : xs.Perm ys := by
      apply (List.perm_ext_iff_of_nodup (sorted.imp Nat.ne_of_lt) (sorted'.imp Nat.ne_of_lt)).mpr
      intro src
      rw [inputs, ← input_iff h, eq _ entry]
    have equal := perm.eq_of_pairwise
      (fun _ _ _ _ lt gt => (Nat.lt_asymm lt gt).elim) sorted sorted'
    exact equal.symm ▸ entry

/-- Eliminate both the live set and the site list from the key condition. -/
theorem input_path_iff (h : check d = true) (t : Nat) :
    (∃ xs, (t, xs) ∈ d.inputs) ↔
      ∃ s r, (s, r) ∈ d.calls ∧ Target d.tails d.forwarded r t ∧
        ∃ i ∈ d.tails, Path (Edge d.rows) i s := by
  rw [input_key_iff h]
  constructor
  · rintro ⟨s, live, r, site, target⟩
    exact ⟨s, r, ((ConsumerSelection.sites_iff (parts h).1 s r).mp site).1, target,
      ((live_iff h s).mp live).2⟩
  · rintro ⟨s, r, call, target, path⟩
    have site := (ConsumerSelection.sites_iff (parts h).1 s r).mpr ⟨call, t, target⟩
    exact ⟨s, (live_iff h s).mpr ⟨List.mem_map_of_mem site, path⟩, r, site, target⟩

theorem reached_iff (h : check d = true) (ho : checkOrigin d src order reached = true) (s : Nat) :
    s ∈ reached ↔ src ∈ d.tails ∧ s ∈ d.sites.map Prod.fst ∧ Path (Edge d.rows) src s :=
  ConsumerReach.reached_iff (parts h).2.1 ho s

/-- At a symbolic plan's consumer test the caller restricts the unique
consumer map to the slice reached by this origin. Neither relay table
nor the receiver reports appear on the right. -/
theorem consumer_iff (h : check d = true) (ho : checkOrigin d src order reached = true)
    (s t : Nat) :
    (s, t) ∈ d.consumers ∧ s ∈ reached ↔
      src ∈ d.tails ∧ Path (Edge d.rows) src s ∧
      ∃ r, (s, r) ∈ d.calls ∧ UniqueTarget d.tails d.forwarded r t ∧
        ¬Bypass d.tails d.forwarded r := by
  rw [reached_iff h ho]
  have selected := ConsumerSelection.consumers_iff (parts h).1 s t
  constructor
  · rintro ⟨mem, tail, _, path⟩
    exact ⟨tail, path, selected.mp mem⟩
  · rintro ⟨tail, path, witness⟩
    have mem := selected.mpr witness
    exact ⟨mem, tail, ConsumerReach.consumer_site (parts h).2.1 (List.mem_map_of_mem mem), path⟩

theorem consumer_lookup_iff (h : check d = true) (ho : checkOrigin d src order reached = true)
    (s t : Nat) :
    ((d.consumers.lookup s).filter (fun _ => reached.contains s)) = some t ↔
      src ∈ d.tails ∧ Path (Edge d.rows) src s ∧
      ∃ r, (s, r) ∈ d.calls ∧ UniqueTarget d.tails d.forwarded r t ∧
        ¬Bypass d.tails d.forwarded r := by
  rw [← consumer_iff h ho, ← lookup_iff (ConsumerSelection.nodup_of_check (parts h).1).2.2.2]
  simp

/-- Direct inputs follow a segment with no intervening cut, in contrast
to the arbitrary path witnessing the existence of an input row. -/
theorem input_segment_iff (h : check d = true) (src t : Nat) :
    src ∈ row d.inputs t ↔ src ∈ d.tails ∧
      ∃ s r, (s, r) ∈ d.calls ∧ Target d.tails d.forwarded r t ∧
        (src = s ∨ FormalRoutes.Segment d.rows
          (ConsumerReach.cuts (d.consumers.map Prod.fst)) src s) := by
  rw [input_iff h]
  constructor
  · rintro ⟨s, start, r, site, target⟩
    obtain ⟨tail, _, seg⟩ := (ConsumerReach.starts_iff (parts h).2.1 src s).mp start
    exact ⟨tail, s, r, ((ConsumerSelection.sites_iff (parts h).1 s r).mp site).1, target, seg⟩
  · rintro ⟨tail, s, r, call, target, seg⟩
    have site := (ConsumerSelection.sites_iff (parts h).1 s r).mpr ⟨call, t, target⟩
    have start := (ConsumerReach.starts_iff (parts h).2.1 src s).mpr
      ⟨tail, List.mem_map_of_mem site, seg⟩
    exact ⟨s, start, r, site, target⟩

end Yulang.ConsumerProjection
