import Yulang.ExitTable

/-!
Keys removed from a Call atom by Graph::returned. A fixed key traverses
ordinary or protected edges without conversions. The handling test comes
first, and only an ordinary visit can witness a successful early return.
The caller supplies the full handled table and the final exits and grants.
-/
namespace Yulang.RemovedKeys
open BoundaryCut (Rows)
open ExitTable (Cell Contracts Permitted)

abbrev Key := Nat × Nat
abbrev Probe := Key × List Nat × Bool

private def bypass (contracts : Contracts) (parent i : Nat) (outer : List Nat) : Bool :=
  RustVisibility.bypass.eval #v[ExitTable.grant contracts parent (!outer.isEmpty) i,
    outer.all (ExitTable.grant contracts parent false)]

private def route (next : Rows) (handled : List (Nat × Key)) (cells : List Cell)
    (contracts : Contracts) (key : Key) (i : Nat) : Bool × List Nat :=
  if handled.contains (i, key) then (false, [])
  else
    let normal := (true, BoundaryCut.row next i)
    match cells.lookup i with
    | none => normal
    | some (targets, outer) =>
      if bypass contracts key.1 i outer then (false, targets) else normal

private def checkProbe (src to : Nat) (next : Rows) (handled : List (Nat × Key))
    (cells : List Cell) (contracts : Contracts) (p : Probe) : Bool :=
  let (key, order, hit) := p
  let visit := route next handled cells contracts key
  let step := fun i => (visit i).2
  if hit then
    ReachCertificate.sound step [src] order && order.getLast? == some to && (visit to).1
  else
    ReachCertificate.check step [src] order && !(order.contains to && (visit to).1)

private def candidates (src : Nat) (handled : List (Nat × Key)) (contracts : Contracts) : List Key :=
  (handled.map Prod.snd).filter fun key => ExitTable.grant contracts key.1 false src

def check (src to : Nat) (next : Rows) (handled : List (Nat × Key)) (cells : List Cell)
    (contracts : Contracts) (probes : List Probe) (removed : List Key) : Bool :=
  let allKeys := candidates src handled contracts
  let keys := probes.map Prod.fst
  decide (keys.Pairwise fun a b => a.1 < b.1 ∨ a.1 = b.1 ∧ a.2 < b.2) &&
  allKeys.all keys.contains && keys.all allKeys.contains &&
  probes.all (checkProbe src to next handled cells contracts) &&
  removed == (probes.filter fun p => !p.2.2).map Prod.fst

def Eligible (src : Nat) (handled : List (Nat × Key)) (contracts : Contracts) (key : Key) : Prop :=
  (∃ i, (i, key) ∈ handled) ∧ ExitTable.Allows contracts key.1 src False

def Visible (handled : List (Nat × Key)) (cells : List Cell) (contracts : Contracts)
    (key : Key) (i : Nat) : Prop :=
  (i, key) ∉ handled ∧
  ∀ targets outer, cells.lookup i = some (targets, outer) → Permitted contracts i key.1 outer

def Edge (next : Rows) (handled : List (Nat × Key)) (cells : List Cell) (contracts : Contracts)
    (key : Key) (i j : Nat) : Prop :=
  (Visible handled cells contracts key i ∧ j ∈ BoundaryCut.row next i) ∨
  ((i, key) ∉ handled ∧ ∃ targets outer, cells.lookup i = some (targets, outer) ∧
    ¬Permitted contracts i key.1 outer ∧ j ∈ targets)

inductive Path (edge : Nat → Nat → Prop) (src : Nat) : Nat → Prop where
  | start : Path edge src src
  | step {i j} : Path edge src i → edge i j → Path edge src j

def Reaches (src to : Nat) (next : Rows) (handled : List (Nat × Key)) (cells : List Cell)
    (contracts : Contracts) (key : Key) : Prop :=
  Path (Edge next handled cells contracts key) src to ∧ Visible handled cells contracts key to

variable {src to : Nat} {next : Rows} {handled : List (Nat × Key)} {cells : List Cell}
    {contracts : Contracts} {key : Key} {probes : List Probe} {removed : List Key}

private theorem bypass_iff (parent i : Nat) (outer : List Nat) :
    bypass contracts parent i outer = false ↔ Permitted contracts i parent outer := by
  change (!ExitTable.grant contracts parent (!outer.isEmpty) i ||
    !outer.all (ExitTable.grant contracts parent false)) = false ↔ _
  simp [Permitted, ExitTable.grant_iff, List.all_eq_true]

private theorem route_spec (i : Nat) :
    ((route next handled cells contracts key i).1 = true ↔ Visible handled cells contracts key i) ∧
    (∀ j, j ∈ (route next handled cells contracts key i).2 ↔
      Edge next handled cells contracts key i j) := by
  by_cases caught : (i, key) ∈ handled
  · simp [route, Edge, Visible, caught]
  cases cell : cells.lookup i with
  | none => simp [route, Edge, Visible, caught, cell]
  | some p =>
    obtain ⟨targets, outer⟩ := p
    cases h : bypass contracts key.1 i outer <;>
      simp [route, Edge, Visible, caught, cell, ← bypass_iff, h, and_assoc]

private theorem path_iff (i : Nat) :
    ReachCertificate.Reaches (fun j => (route next handled cells contracts key j).2) [src] i ↔
    Path (Edge next handled cells contracts key) src i := by
  constructor
  · intro visited
    induction visited with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact .start
    | step _ mem ih => exact .step ih (((route_spec _).2 _).mp mem)
  · intro path
    induction path with
    | start => exact .seed (by simp)
    | step _ edge ih => exact .step ih (((route_spec _).2 _).mpr edge)

private theorem probe_iff {order : List Nat} {hit : Bool}
    (h : checkProbe src to next handled cells contracts (key, order, hit) = true) :
    hit = true ↔ Reaches src to next handled cells contracts key := by
  unfold Reaches
  rw [← path_iff, ← (route_spec (next := next) to).1]
  cases hit with
  | true =>
    simp only [checkProbe, ite_true, Bool.and_eq_true_iff, beq_iff_eq] at h
    obtain ⟨⟨seen, last⟩, visible⟩ := h
    obtain ⟨before, rfl⟩ := List.getLast?_eq_some_iff.mp last
    exact iff_of_true rfl ⟨ReachCertificate.reaches_of_sound seen to (by simp), visible⟩
  | false =>
    simp only [checkProbe, Bool.false_eq_true, ite_false, Bool.and_eq_true_iff, Bool.not_eq_true',
      ← Bool.not_eq_true, List.contains_iff_mem] at h
    rw [← ReachCertificate.exact_of_check h.1]
    exact iff_of_false Bool.false_ne_true h.2

private theorem candidates_iff (k : Key) :
    k ∈ candidates src handled contracts ↔ Eligible src handled contracts k := by
  simp only [candidates, List.mem_filter, ExitTable.grant_iff, Bool.false_eq_true, Eligible,
    List.mem_map]
  apply and_congr_left
  intro _
  constructor
  · rintro ⟨⟨i, _⟩, mem, rfl⟩
    exact ⟨i, mem⟩
  · rintro ⟨i, mem⟩
    exact ⟨(i, k), mem, rfl⟩

/-- Every eligible key is tested exactly once, including those that survive. -/
theorem probes_exact (h : check src to next handled cells contracts probes removed = true) :
    (probes.map Prod.fst).Nodup ∧
    (∀ k, k ∈ probes.map Prod.fst ↔ Eligible src handled contracts k) ∧
    (∀ k order hit, (k, order, hit) ∈ probes →
      (hit = true ↔ Reaches src to next handled cells contracts k)) := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true,
    List.contains_iff_mem, candidates_iff] at h
  obtain ⟨⟨⟨⟨sorted, all⟩, only⟩, tests⟩, _⟩ := h
  refine ⟨List.nodup_iff_pairwise_ne.mpr (sorted.imp ?_), fun k => ⟨only k, all k⟩,
    fun k order hit mem => probe_iff (tests _ mem)⟩
  rintro a b lt rfl
  simp at lt

theorem exact_of_check (h : check src to next handled cells contracts probes removed = true)
    (k : Key) : k ∈ removed ↔
    Eligible src handled contracts k ∧ ¬Reaches src to next handled cells contracts k := by
  obtain ⟨_, eligible, probesOk⟩ := probes_exact h
  simp only [beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).2, List.mem_map, List.mem_filter,
    Bool.not_eq_true', ← Bool.not_eq_true]
  constructor
  · rintro ⟨⟨_, order, hit⟩, ⟨mem, missed⟩, rfl⟩
    exact ⟨(eligible _).mp (List.mem_map.mpr ⟨_, mem, rfl⟩),
      mt (probesOk _ _ _ mem).mpr missed⟩
  · rintro ⟨candidate, missed⟩
    obtain ⟨⟨_, order, hit⟩, mem, rfl⟩ := List.mem_map.mp ((eligible k).mpr candidate)
    exact ⟨_, ⟨mem, mt (probesOk _ _ _ mem).mp missed⟩, rfl⟩

end Yulang.RemovedKeys
