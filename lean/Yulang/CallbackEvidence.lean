import Yulang.CallbackIndex

/-!
Graph::callback_boundaries. The input graphs, declarations and parameter
list are observations. The theorem describes the cuts using paths in
these graphs without referring to the worklist, scans or call reports.
-/
namespace Yulang.CallbackEvidence

open BoundaryShape (Arrow Port)
open BoundaryCut (Rows)
open CallbackStep
open CallbackIndex (SeedReport StepReport)
open CallbackClosure (Cut)

abbrev ScanReport := Nat × Bool × List Nat × List Arrow
abbrev CallReport := Nat × List Nat × List Nat × Bool

private def structured (ports : List Port) (i : Nat) : Bool :=
  match ports[i]? with
  | none | some (none, none, _, [], _) => false
  | _ => true

private theorem structured_iff (ports : List Port) (i : Nat) :
    structured ports i = true ↔ Structured ports i := by
  unfold structured Structured
  rcases ports[i]? with _ | ⟨_ | a, _ | fs, _, _ | ch, _⟩ <;> simp

private def scanOK (ports : List Port) : ScanReport → Bool
  | (i, follow, order, xs) =>
    (if follow then BoundaryShape.checkValue else BoundaryShape.checkHeads) ports i order xs

private def callOK (next forwarded : Rows) : CallReport → Bool
  | (src, stops, order, hit) => BoundaryCut.checkCalled next forwarded src stops order hit

/-- A leaf needs only the singleton trace. A structured input, even an
empty product, requires a supplied scan. -/
private def findScan (ports : List Port) (scans : List ScanReport) (follow : Bool) (i : Nat)
    (accept : List Arrow → Bool) : Bool :=
  if structured ports i then
    scans.any fun r => r.1 == i && r.2.1 == follow && accept r.2.2.2
  else accept [] && scanOK ports (i, follow, [i], [])

private def matchesScan (ports : List Port) (scans : List ScanReport) (follow : Bool) (i : Nat)
    (xs : List Arrow) := findScan ports scans follow i (· == xs)

private def matchesStops (ports : List Port) (scans : List ScanReport) (i : Nat) (rows : List Nat) :=
  findScan ports scans true i fun xs =>
    let latent := xs.map fun a => a.2.2
    rows.all latent.contains && latent.all rows.contains

private def matchesCall (ports : List Port) (scans : List ScanReport) (calls : List CallReport)
    (i src : Nat) (hit : Bool) :=
  calls.any fun c => c.1 == src && c.2.2.2 == hit && matchesStops ports scans i c.2.1

variable {ports : List Port} {scans : List ScanReport} {calls : List CallReport}
    {next forwarded : Rows} {i src : Nat} {hit follow : Bool}

private theorem found_scan (ok : scans.all (scanOK ports) = true)
    {accept : List Arrow → Bool} (found : findScan ports scans follow i accept = true) :
    ∃ xs, Scan ports follow i xs ∧ accept xs = true := by
  unfold findScan at found
  split at found
  · obtain ⟨⟨_, _, order, xs⟩, mem, yes⟩ := List.any_eq_true.mp found
    simp only [Bool.and_eq_true_iff, beq_iff_eq] at yes
    obtain ⟨⟨rfl, rfl⟩, accepted⟩ := yes
    exact ⟨xs, ⟨order, List.all_eq_true.mp ok _ mem⟩, accepted⟩
  · obtain ⟨accepted, valid⟩ := Bool.and_eq_true_iff.mp found
    exact ⟨[], ⟨[i], valid⟩, accepted⟩

private theorem matched_scan (ok : scans.all (scanOK ports) = true) {xs : List Arrow}
    (found : matchesScan ports scans follow i xs = true) : Scan ports follow i xs := by
  obtain ⟨ys, proof, eq⟩ := found_scan ok found
  exact beq_iff_eq.mp eq ▸ proof

private theorem matched_stops (ok : scans.all (scanOK ports) = true) {rows : List Nat}
    (found : matchesStops ports scans i rows = true) : Stops ports i rows := by
  obtain ⟨xs, proof, both⟩ := found_scan ok found
  apply stops_of_scan proof
  simp only [Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem] at both
  exact fun row => ⟨fun mem => List.mem_map.mp (both.1 row mem),
    fun mem => both.2 row (List.mem_map.mpr mem)⟩

private theorem matched_call (ok : scans.all (scanOK ports) = true)
    (valid : calls.all (callOK next forwarded) = true)
    (found : matchesCall ports scans calls i src hit = true) : Test ports next forwarded i src hit := by
  obtain ⟨⟨_, rows, order, _⟩, mem, yes⟩ := List.any_eq_true.mp found
  simp only [Bool.and_eq_true_iff, beq_iff_eq] at yes
  obtain ⟨⟨rfl, rfl⟩, stops⟩ := yes
  exact ⟨rows, order, matched_stops ok stops, List.all_eq_true.mp valid _ mem⟩

private def startOK (ports : List Port) (scans : List ScanReport) (calls : List CallReport) :
    SeedReport → Bool
  | (a, _, rows, heads, _) =>
    matchesScan ports scans false a.1 (heads.map Prod.fst) &&
    matchesStops ports scans a.2.1 rows &&
    heads.all fun m =>
      if rows.isEmpty then m.2 else matchesCall ports scans calls a.2.1 m.1.2.2 m.2

private def argOK (ports : List Port) (scans : List ScanReport) (calls : List CallReport)
    (root : Nat) (results : List Mark) : Argument → Bool
  | (f, b, none) => !structured ports f.1 && !b
  | (f, b, some xs) =>
    structured ports f.1 &&
    (if results.isEmpty then b else matchesCall ports scans calls root f.2.2 b) &&
    (!(results.isEmpty || b) || matchesScan ports scans true f.1 xs)

private def visitOK (ports : List Port) (scans : List ScanReport) (calls : List CallReport)
    (contracts : ExitTable.Contracts) : StepReport → Bool
  | (s, glob, results, args, _, _) =>
    glob == (contracts.lookup s.1 == some none) &&
    matchesScan ports scans true s.2.1.2.1 (results.map Prod.fst) &&
    matchesScan ports scans true s.2.1.1 (args.map Prod.fst) &&
    (results.all fun m => matchesCall ports scans calls s.2.2.1 m.1.2.2 m.2) &&
    args.all (argOK ports scans calls s.2.1.2.1 results)

variable {contracts : ExitTable.Contracts} {params : List (Arrow × Nat)}
    {starts : List SeedReport} {visits : List StepReport} {cuts : List Cut}

def check (ports : List Port) (next forwarded : Rows) (contracts : ExitTable.Contracts)
    (params : List (Arrow × Nat)) (scans : List ScanReport) (calls : List CallReport)
    (starts : List SeedReport) (visits : List StepReport) (cuts : List Cut) : Bool :=
  scans.all (scanOK ports) && calls.all (callOK next forwarded) &&
  (params.all fun p => structured ports p.1.1 || BoundaryShape.checkHeads ports p.1.1 [p.1.1] []) &&
  (starts.map fun r => (r.1, r.2.1)) == params.filter (fun p => structured ports p.1.1) &&
  starts.all (startOK ports scans calls) && visits.all (visitOK ports scans calls contracts) &&
  CallbackIndex.check starts visits cuts

variable {s t : State} {glob : Bool} {results : List Mark} {args : List Argument}
    {succ : List State} {req : List (Arrow × Nat)}
    {a : Arrow} {d : Nat} {rows : List Nat} {heads : List Mark} {states : List State}

local notation "OK" => check ports next forwarded contracts params scans calls starts visits cuts = true

theorem index_of_check (h : OK) : CallbackIndex.check starts visits cuts = true :=
  (Bool.and_eq_true_iff.mp h).2

theorem evidence_of_check (h : OK) (mem : (s, glob, results, args, succ, req) ∈ visits) :
    glob = (contracts.lookup s.1 == some none) ∧ Evidence ports next forwarded s results args := by
  simp only [check, Bool.and_eq_true_iff] at h
  obtain ⟨⟨⟨⟨⟨⟨scanned, called⟩, _⟩, _⟩, _⟩, steps⟩, _⟩ := h
  have visit := List.all_eq_true.mp steps _ mem
  simp only [visitOK, Bool.and_eq_true_iff, List.all_eq_true, beq_iff_eq] at visit
  obtain ⟨⟨⟨⟨flag, outs⟩, ins⟩, resume⟩, arguments⟩ := visit
  refine ⟨flag, matched_scan scanned outs, matched_scan scanned ins, ?_, ?_, ?_, ?_⟩
  · exact fun _ _ has => matched_call scanned called (resume _ has)
  · intro f b opt has
    have ok := arguments _ has
    cases opt with
    | none => simpa [← Bool.not_eq_true, structured_iff] using (Bool.and_eq_true_iff.mp ok).1
    | some xs => exact iff_of_true (by simp) ((structured_iff _ _).mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1)
  · intro f b xs has nonempty
    have ok := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (arguments _ has)).1).2
    exact matched_call scanned called (by simpa [nonempty] using ok)
  · rintro f xs ⟨b, has, active⟩
    have ok := (Bool.and_eq_true_iff.mp (arguments _ has)).2
    have useScan : (results.isEmpty || b) = true := by simpa using active
    exact matched_scan scanned (by simpa [useScan] using ok)

/-- The start condition depends only on the parameter and paths through its
input and output. -/
def Initial (ports : List Port) (next forwarded : Rows) (a : Arrow) (d : Nat) (s : State) :=
  ∃ q, (Via ports false a.1 q ∧
    ((¬∃ r, Via ports true a.2.1 r) ∨ Touch ports next forwarded a.2.1 q.2.2)) ∧
    s = (q.2.2, q, a.2.1, d)

private theorem start_paths (h : OK) (mem : (a, d, rows, heads, states) ∈ starts) :
    (a, d) ∈ params ∧ ∀ t, t ∈ states ↔ Initial ports next forwarded a d t := by
  have initial := (CallbackIndex.reports_of_check (index_of_check h)).1 _ _ _ _ _ mem
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨scanned, called⟩, _⟩, same⟩, first⟩, _⟩, _⟩ := h
  have present : (a, d) ∈ params.filter (fun p => structured ports p.1.1) :=
    same ▸ List.mem_map_of_mem mem
  have start := List.all_eq_true.mp first _ mem
  simp only [startOK, Bool.and_eq_true_iff, List.all_eq_true] at start
  refine ⟨(List.mem_filter.mp present).1, seeds_from_paths initial
    (matched_scan scanned start.1.1) (matched_stops scanned start.1.2) ?_⟩
  intro q b has nonempty
  exact matched_call scanned called (by simpa [nonempty] using start.2 _ has)

private theorem reported_start (h : OK) (mem : (a, d) ∈ params)
    (seed : Initial ports next forwarded a d s) :
    ∃ rows heads states, (a, d, rows, heads, states) ∈ starts := by
  simp only [check, Bool.and_eq_true_iff, beq_iff_eq] at h
  have nonleaf : structured ports a.1 = true := by
    have checked := List.all_eq_true.mp h.1.1.1.1.2 _ mem
    rcases Bool.or_eq_true_iff.mp checked with ok | empty
    · exact ok
    · obtain ⟨q, ⟨path, _⟩, _⟩ := seed
      exact False.elim (List.not_mem_nil ((BoundaryShape.heads_exact empty).2 q |>.mpr path))
  have present : (a,d) ∈ params.filter (fun p => structured ports p.1.1) :=
    List.mem_filter.mpr ⟨mem, nonleaf⟩
  rw [← h.1.1.1.2] at present
  obtain ⟨⟨a', d', rows, heads, states⟩, seen, eq⟩ := List.mem_map.mp present
  cases eq
  exact ⟨rows, heads, states, seen⟩

def Edge (ports : List Port) (next forwarded : Rows) (s t : State) : Prop :=
  Successor s
    (fun r => Via ports true s.2.1.2.1 r ∧ Touch ports next forwarded s.2.2.1 r.2.2)
    (fun f x => Crosses ports next forwarded s f ∧ Via ports true f.1 x) t

inductive Reached (ports : List Port) (next forwarded : Rows) (params : List (Arrow × Nat)) :
    State → Prop
  | seed {a : Arrow} {d : Nat} {s : State} : (a, d) ∈ params → Initial ports next forwarded a d s →
      Reached ports next forwarded params s
  | step {s t : State} : Reached ports next forwarded params s → Edge ports next forwarded s t →
      Reached ports next forwarded params t

private theorem step_paths (h : OK) (mem : (s, glob, results, args, succ, req) ∈ visits) :
    (∀ t, Successor s (Selected False results)
      (fun f x => ∃ xs, Active results args f xs ∧ x ∈ xs) t ↔ Edge ports next forwarded s t) ∧
    (∀ f, (glob = false ∧ ∃ xs, Active results args f xs) ↔
      contracts.lookup s.1 ≠ some none ∧ Crosses ports next forwarded s f) := by
  have step := (CallbackIndex.reports_of_check (index_of_check h)).2 _ _ _ _ _ _ mem
  obtain ⟨flag, ev⟩ := evidence_of_check h mem
  obtain ⟨steps, reqs⟩ := step_exact step
  obtain ⟨edges, requests⟩ := step_from_paths step ev
  refine ⟨fun t => (steps t).symm.trans (edges t), ?_⟩
  intro f
  simpa [flag] using (reqs f s.1).symm.trans (requests f s.1)

private theorem reach_iff (h : OK) (s : State) :
    CallbackIndex.Reached starts visits s ↔ Reached ports next forwarded params s := by
  have index := index_of_check h
  have seeds := (CallbackIndex.reports_of_check index).1
  constructor
  · intro path
    induction path with
    | seed mem selected =>
      obtain ⟨present, paths⟩ := start_paths h mem
      exact .seed present ((paths _).mp ((seeds_exact (seeds _ _ _ _ _ mem) _).mpr
        ⟨_, selected, rfl⟩))
    | step _ mem edge ih => exact .step ih (((step_paths h mem).1 _).mp edge)
  · intro path
    induction path with
    | seed mem seed =>
      obtain ⟨rows, heads, states, reported⟩ := reported_start h mem seed
      have hit := ((start_paths h reported).2 _).mpr seed
      obtain ⟨q, selected, rfl⟩ := (seeds_exact (seeds _ _ _ _ _ reported) _).mp hit
      exact .seed reported selected
    | step _ edge ih =>
      have present := (CallbackIndex.visits_of_check index _).mpr ih
      obtain ⟨⟨_, g, rs, args, succ, req⟩, mem, rfl⟩ := List.mem_map.mp present
      exact .step ih mem (((step_paths h mem).1 _).mpr edge)

theorem visits_of_check (h : OK) (s : State) :
    s ∈ visits.map Prod.fst ↔ Reached ports next forwarded params s :=
  (CallbackIndex.visits_of_check (index_of_check h) s).trans (reach_iff h s)

def Requested (ports : List Port) (next forwarded : Rows) (contracts : ExitTable.Contracts)
    (params : List (Arrow × Nat)) (f : Arrow) (owner : Nat) : Prop :=
  ∃ s, Reached ports next forwarded params s ∧ owner = s.1 ∧
    contracts.lookup s.1 ≠ some none ∧ Crosses ports next forwarded s f

private theorem requested_iff (h : OK) (f : Arrow) (owner : Nat) :
    CallbackIndex.Requested starts visits f owner ↔
      Requested ports next forwarded contracts params f owner := by
  constructor
  · rintro ⟨s, rs, args, succ, req, path, mem, own, active⟩
    exact ⟨s, (reach_iff h s).mp path, own, ((step_paths h mem).2 f).mp ⟨rfl, active⟩⟩
  · rintro ⟨s, reached, own, crossing⟩
    have present := (visits_of_check h s).mpr reached
    obtain ⟨⟨_, glob, rs, args, succ, req⟩, mem, rfl⟩ := List.mem_map.mp present
    obtain ⟨rfl, active⟩ := ((step_paths h mem).2 f).mpr crossing
    exact ⟨_, rs, args, succ, req, (reach_iff h _).mpr reached, mem, own, active⟩

theorem exact_of_check (h : OK) (f : Arrow) (owner : Nat) :
    (∃ os, (f, os) ∈ cuts ∧ owner ∈ os) ↔
      Requested ports next forwarded contracts params f owner :=
  (CallbackIndex.exact_of_check (index_of_check h) f owner).trans (requested_iff h f owner)

theorem cuts_of_check (h : OK) (f : Arrow) :
    f ∈ cuts.map Prod.fst ↔ ∃ owner, Requested ports next forwarded contracts params f owner := by
  rw [CallbackIndex.cuts_of_check (index_of_check h)]
  simp only [requested_iff h]

theorem owners_of_check (h : OK) {f : Arrow} {owners : List Nat} (mem : (f, owners) ∈ cuts) :
    owners ≠ [] ∧ owners.Pairwise (· < ·) ∧ owners.Nodup ∧
      ∀ owner, owner ∈ owners ↔ Requested ports next forwarded contracts params f owner := by
  simpa only [requested_iff h] using CallbackIndex.owners_of_check (index_of_check h) mem

theorem permitted_of_check (h : OK) {f : Arrow} {owners : List Nat} (mem : (f, owners) ∈ cuts)
    (src parent : Nat) :
    ExitTable.Permitted contracts src parent owners ↔
      ExitTable.Allows contracts parent src True ∧
      ∀ owner, Requested ports next forwarded contracts params f owner →
        ExitTable.Allows contracts parent owner False := by
  simpa only [requested_iff h] using
    CallbackIndex.permitted_of_check (index_of_check h) mem contracts src parent

end Yulang.CallbackEvidence
