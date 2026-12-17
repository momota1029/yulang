import Yulang.BoundaryShape
import Yulang.BoundaryCut

/-!
One parameter and one popped state in Graph::callback_boundaries. The wire
carries arrow scans annotated with call tests. A missing nested scan denotes
a leaf. Tests and scans skipped by short circuit need no evidence.
The last two theorems relate these observations to port and row paths.
-/
namespace Yulang.CallbackStep
open BoundaryShape (Arrow Port)
open BoundaryCut (Rows Called)

-- owner, current arrow, enclosing result port, row count at declaration
abbrev State := Nat × Arrow × Nat × Nat
abbrev Mark := Arrow × Bool
abbrev Argument := Arrow × Bool × Option (List Arrow)

private def select (skip : Bool) (scan : List Mark) : List Arrow :=
  (scan.filter fun m => skip || m.2).map Prod.fst

def checkSeeds (a : Arrow) (declared : Nat) (returned : List Nat)
    (heads : List Mark) (actual : List State) : Bool :=
  actual == (select returned.isEmpty heads).map fun q => (q.2.2, q, a.2.1, declared)

private def branches (skip : Bool) (args : List Argument) : List (Arrow × List Arrow) :=
  args.filterMap fun (f, hit, values) =>
    if skip || hit then values.map (f, ·) else none

private def push (s : State) (f x : Arrow) : List State :=
  let d := s.2.2.2
  (s.1, x, f.2.1, d) :: if x.2.2 < d then [(x.2.2, x, f.2.1, d)] else []

def checkStep (s : State) (glob : Bool) (results : List Mark) (args : List Argument)
    (successors : List State) (requests : List (Arrow × Nat)) : Bool :=
  let continued := (select false results).map fun r => (s.1, r, s.2.2)
  let chosen := branches results.isEmpty args
  successors == continued ++ chosen.flatMap (fun p => p.2.flatMap (push s p.1)) &&
  requests == (if glob then [] else chosen.map fun p => (p.1, s.1))

def Selected (skip : Prop) (scan : List Mark) (a : Arrow) : Prop :=
  ∃ hit, (a, hit) ∈ scan ∧ (skip ∨ hit = true)

def Active (results : List Mark) (args : List Argument) (f : Arrow) (xs : List Arrow) : Prop :=
  ∃ hit, (f, hit, some xs) ∈ args ∧ (results = [] ∨ hit = true)

/-- The inherited owner always continues. Only rows already declared can
supply an additional owner, even when the enclosing grant is Glob. -/
def Successor (s : State) (resume : Arrow → Prop) (nested : Arrow → Arrow → Prop)
    (t : State) : Prop :=
  (∃ r, resume r ∧ t = (s.1, r, s.2.2)) ∨
  ∃ f x, nested f x ∧
    (t = (s.1, x, f.2.1, s.2.2.2) ∨
      (x.2.2 < s.2.2.2 ∧ t = (x.2.2, x, f.2.1, s.2.2.2)))

variable {a : Arrow} {declared : Nat} {returned : List Nat} {heads results : List Mark}
    {actual successors : List State} {s : State} {glob : Bool} {args : List Argument}
    {requests : List (Arrow × Nat)}

private theorem select_iff (skip : Bool) (scan : List Mark) (q : Arrow) :
    q ∈ select skip scan ↔ Selected (skip = true) scan q := by
  simp only [select, List.mem_map, List.mem_filter, Bool.or_eq_true]
  constructor
  · rintro ⟨⟨_, b⟩, ⟨mem, ok⟩, rfl⟩
    exact ⟨b, mem, ok⟩
  · rintro ⟨b, mem, ok⟩
    exact ⟨(q, b), ⟨mem, ok⟩, rfl⟩

theorem seeds_exact (h : checkSeeds a declared returned heads actual = true) (t : State) :
    t ∈ actual ↔ ∃ q, Selected (returned = []) heads q ∧ t = (q.2.2, q, a.2.1, declared) := by
  rw [beq_iff_eq.mp h, List.mem_map]
  simp only [select_iff, List.isEmpty_iff, eq_comm (a := t)]

private theorem branches_iff (f : Arrow) (xs : List Arrow) :
    (f, xs) ∈ branches results.isEmpty args ↔ Active results args f xs := by
  simp only [branches, List.mem_filterMap, Bool.or_eq_true, List.isEmpty_iff]
  constructor
  · rintro ⟨⟨g, b, ys⟩, mem, hit⟩
    split at hit
    · obtain ⟨_, rfl, eq⟩ := Option.map_eq_some_iff.mp hit
      cases eq
      exact ⟨b, mem, by assumption⟩
    · contradiction
  · rintro ⟨b, mem, ok⟩
    exact ⟨(f, b, some xs), mem, by simp only [ite_eq_left ok, Option.map_some]⟩

private theorem push_iff (s : State) (f x : Arrow) (t : State) :
    t ∈ push s f x ↔ t = (s.1, x, f.2.1, s.2.2.2) ∨
      (x.2.2 < s.2.2.2 ∧ t = (x.2.2, x, f.2.1, s.2.2.2)) := by
  by_cases lt : x.2.2 < s.2.2.2 <;> simp [push, lt]

theorem step_exact (h : checkStep s glob results args successors requests = true) :
    (∀ t, t ∈ successors ↔ Successor s (Selected False results)
      (fun f x => ∃ xs, Active results args f xs ∧ x ∈ xs) t) ∧
    (∀ f owner, (f, owner) ∈ requests ↔
      glob = false ∧ owner = s.1 ∧ ∃ xs, Active results args f xs) := by
  simp only [checkStep, Bool.and_eq_true_iff, beq_iff_eq] at h
  constructor
  · intro t
    rw [h.1, List.mem_append, List.mem_map, List.mem_flatMap]
    apply or_congr
    · simp only [select_iff, Bool.false_eq_true, eq_comm (a := t)]
    · constructor
      · rintro ⟨⟨f, xs⟩, mem, more⟩
        obtain ⟨x, hx, push⟩ := List.mem_flatMap.mp more
        exact ⟨f, x, ⟨xs, (branches_iff _ _).mp mem, hx⟩, (push_iff _ _ _ _).mp push⟩
      · rintro ⟨f, x, ⟨xs, mem, hx⟩, push⟩
        exact ⟨(f, xs), (branches_iff _ _).mpr mem,
          List.mem_flatMap.mpr ⟨x, hx, (push_iff _ _ _ _).mpr push⟩⟩
  · intro f owner
    rw [h.2]
    cases glob with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false, true_and, List.mem_map]
      constructor
      · rintro ⟨⟨g, xs⟩, mem, eq⟩
        cases eq
        exact ⟨rfl, xs, (branches_iff _ _).mp mem⟩
      · rintro ⟨rfl, xs, mem⟩
        exact ⟨(f, xs), (branches_iff _ _).mpr mem, rfl⟩

/-! Relating separate shape and call certificates to the same step. -/

variable {ports : List Port} {next forwarded : Rows} {i : Nat}

def Via (ports : List Port) (follow : Bool) (i : Nat) (a : Arrow) : Prop :=
  ∃ j, BoundaryShape.Path (BoundaryShape.ValueEdge ports follow) i j ∧
    BoundaryShape.arrowAt ports j = some a

def Scan (ports : List Port) (follow : Bool) (i : Nat) (xs : List Arrow) : Prop :=
  ∃ order, (if follow then BoundaryShape.checkValue else BoundaryShape.checkHeads)
    ports i order xs = true

private theorem scan_iff {follow : Bool} {xs : List Arrow} (h : Scan ports follow i xs) (a : Arrow) :
    a ∈ xs ↔ Via ports follow i a := by
  obtain ⟨order, h⟩ := h
  cases follow
  · exact (BoundaryShape.heads_exact h).2 a
  · exact (BoundaryShape.value_exact h).2 a

def Stops (ports : List Port) (i : Nat) (rows : List Nat) : Prop :=
  ∀ row, row ∈ rows ↔ ∃ r, Via ports true i r ∧ r.2.2 = row

theorem stops_of_scan {xs : List Arrow} (h : Scan ports true i xs)
    (rows : ∀ row, row ∈ returned ↔ ∃ r ∈ xs, r.2.2 = row) :
    Stops ports i returned := by
  intro row
  simp only [rows, scan_iff h]

def Touch (ports : List Port) (next forwarded : Rows) (i src : Nat) : Prop :=
  ∃ rows, Stops ports i rows ∧ Called next forwarded src rows

/-- The stop list in a call certificate may differ in order or duplication
from that in the shape scan. Both describe the same latent rows. -/
def Test (ports : List Port) (next forwarded : Rows) (i src : Nat) (hit : Bool) : Prop :=
  ∃ rows order, Stops ports i rows ∧ BoundaryCut.checkCalled next forwarded src rows order hit = true

private theorem test_iff {src : Nat} {hit : Bool} (h : Test ports next forwarded i src hit) :
    hit = true ↔ Touch ports next forwarded i src := by
  obtain ⟨rows, order, stops, checked⟩ := h
  rw [BoundaryCut.called_exact_of_checkCalled checked]
  constructor
  · exact fun call => ⟨rows, stops, call⟩
  · rintro ⟨other, same, j, path, edge⟩
    have fresh (k : Nat) (miss : k ∉ other) : k ∉ rows :=
      fun mem => miss ((same k).mpr ((stops k).mp mem))
    refine ⟨j, ?_, edge⟩
    clear edge
    induction path with
    | start miss => exact .start (fresh _ miss)
    | step _ e f miss ih => exact .step ih e f (fresh _ miss)

private theorem gate {skip : Prop} {src : Nat} {hit : Bool}
    (tested : ¬skip → Test ports next forwarded i src hit) :
    skip ∨ hit = true ↔ skip ∨ Touch ports next forwarded i src := by
  by_cases ok : skip
  · simp [ok]
  · rw [test_iff (tested ok)]

private theorem selected_iff {follow : Bool} {skip : Prop} {root : Nat} {marks : List Mark}
    (scan : Scan ports follow root (marks.map Prod.fst))
    (tests : ∀ r b, (r, b) ∈ marks → ¬skip → Test ports next forwarded i r.2.2 b)
    (q : Arrow) :
    Selected skip marks q ↔ Via ports follow root q ∧ (skip ∨ Touch ports next forwarded i q.2.2) := by
  rw [← scan_iff scan, List.mem_map]
  constructor
  · rintro ⟨b, mem, ok⟩
    exact ⟨⟨(q, b), mem, rfl⟩, (gate (tests _ _ mem)).mp ok⟩
  · rintro ⟨⟨⟨_, b⟩, mem, rfl⟩, ok⟩
    exact ⟨b, mem, (gate (tests _ _ mem)).mpr ok⟩

theorem seeds_from_paths (h : checkSeeds a declared returned heads actual = true)
    (scan : Scan ports false a.1 (heads.map Prod.fst))
    (stops : Stops ports a.2.1 returned)
    (tests : ∀ q b, (q, b) ∈ heads → returned ≠ [] → Test ports next forwarded a.2.1 q.2.2 b)
    (t : State) :
    t ∈ actual ↔ ∃ q, (Via ports false a.1 q ∧
      ((¬∃ r, Via ports true a.2.1 r) ∨ Touch ports next forwarded a.2.1 q.2.2)) ∧
      t = (q.2.2, q, a.2.1, declared) := by
  have empty : returned = [] ↔ ¬∃ r, Via ports true a.2.1 r := by
    rw [List.eq_nil_iff_forall_not_mem]
    constructor
    · rintro miss ⟨r, path⟩
      exact miss _ ((stops _).mpr ⟨r, path, rfl⟩)
    · intro none row mem
      obtain ⟨r, path, _⟩ := (stops row).mp mem
      exact none ⟨r, path⟩
  rw [seeds_exact h]
  simp only [selected_iff scan tests]
  simp only [empty]

def Structured (ports : List Port) (i : Nat) : Prop :=
  match ports[i]? with
  | none | some (none, none, _, [], _) => False
  | _ => True

structure Evidence (ports : List Port) (next forwarded : Rows) (s : State)
    (results : List Mark) (args : List Argument) : Prop where
  outputs : Scan ports true s.2.1.2.1 (results.map Prod.fst)
  inputs : Scan ports true s.2.1.1 (args.map Prod.fst)
  resume : ∀ r b, (r, b) ∈ results → Test ports next forwarded s.2.2.1 r.2.2 b
  structureAt : ∀ f b opt, (f, b, opt) ∈ args → (opt ≠ none ↔ Structured ports f.1)
  calls : ∀ f b xs, (f, b, some xs) ∈ args → results ≠ [] →
    Test ports next forwarded s.2.1.2.1 f.2.2 b
  nested : ∀ f xs, Active results args f xs → Scan ports true f.1 xs

def Crosses (ports : List Port) (next forwarded : Rows) (s : State) (f : Arrow) : Prop :=
  Via ports true s.2.1.1 f ∧ Structured ports f.1 ∧
    ((¬∃ r, Via ports true s.2.1.2.1 r) ∨ Touch ports next forwarded s.2.1.2.1 f.2.2)

private theorem crosses_iff (ev : Evidence ports next forwarded s results args) (f : Arrow) :
    (∃ xs, Active results args f xs) ↔ Crosses ports next forwarded s f := by
  have empty : results = [] ↔ ¬∃ r, Via ports true s.2.1.2.1 r := by
    simp only [← scan_iff ev.outputs]
    cases results <;> simp
  unfold Crosses
  rw [← scan_iff ev.inputs, List.mem_map, ← empty]
  constructor
  · rintro ⟨xs, b, mem, ok⟩
    exact ⟨⟨(f, b, some xs), mem, rfl⟩, (ev.structureAt _ _ _ mem).mp (by simp),
      (gate (ev.calls _ _ _ mem)).mp ok⟩
  · rintro ⟨⟨⟨f, b, opt⟩, mem, rfl⟩, structured, ok⟩
    cases opt with
    | none => exact ((ev.structureAt _ _ _ mem).mpr structured rfl).elim
    | some xs => exact ⟨xs, b, mem, (gate (ev.calls _ _ _ mem)).mpr ok⟩

theorem step_from_paths (h : checkStep s glob results args successors requests = true)
    (ev : Evidence ports next forwarded s results args) :
    (∀ t, t ∈ successors ↔ Successor s
      (fun r => Via ports true s.2.1.2.1 r ∧ Touch ports next forwarded s.2.2.1 r.2.2)
      (fun f x => Crosses ports next forwarded s f ∧ Via ports true f.1 x) t) ∧
    (∀ f owner, (f, owner) ∈ requests ↔
      glob = false ∧ owner = s.1 ∧ Crosses ports next forwarded s f) := by
  obtain ⟨steps, cuts⟩ := step_exact h
  have resume := selected_iff (skip := False) ev.outputs (fun r b mem _ => ev.resume r b mem)
  have nested (f x : Arrow) : (∃ xs, Active results args f xs ∧ x ∈ xs) ↔
      Crosses ports next forwarded s f ∧ Via ports true f.1 x := by
    rw [← crosses_iff ev]
    constructor
    · rintro ⟨xs, active, mem⟩
      exact ⟨⟨xs, active⟩, (scan_iff (ev.nested _ _ active) x).mp mem⟩
    · rintro ⟨⟨xs, active⟩, path⟩
      exact ⟨xs, active, (scan_iff (ev.nested _ _ active) x).mpr path⟩
  constructor
  · intro t
    rw [steps]
    simp only [Successor, resume, false_or, nested]
  · simp only [cuts, crosses_iff ev, iff_self, implies_true]

end Yulang.CallbackStep
