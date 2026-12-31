import Std.Data.HashSet.Lemmas
import Std.Data.HashMap.Lemmas

/-!
# Reopening an arithmetic output

The original loop in Instance.open uses the same output and requirements
for every input. Evaluate the carrier test once per derived requirement,
then collect all its inputs and test each output occurrence once.
Operand membership models binary search on the sorted scalar projection.
The shared carrier predicate may itself be a binary search.
-/
namespace Yulang.OutputInputs

structure Requirement where
  derived : Bool
  carrier : Nat
  inputs : List Nat

abbrev Index := Std.HashSet Nat

def active (carrier : Nat → Bool) (d : Requirement) : Bool :=
  d.derived && carrier d.carrier

def skip (carrier : Nat → Bool) (ds : List Requirement) (i : Nat) : Bool :=
  ds.any fun d => active carrier d && d.inputs.contains i

def collect (carrier : Nat → Bool) (ds : List Requirement) (acc : Index := ∅) : Index :=
  ds.foldl (fun acc d => if active carrier d then acc.insertMany d.inputs else acc) acc

theorem collect_mem (carrier : Nat → Bool) (ds : List Requirement) (i : Nat)
    (acc : Index) :
    i ∈ collect carrier ds acc ↔ i ∈ acc ∨ skip carrier ds i = true := by
  induction ds generalizing acc with
  | nil => simp [collect, skip]
  | cons d ds ih =>
    rw [collect, List.foldl_cons, ← collect, ih]
    cases h : active carrier d <;>
      simp [skip, h, Std.HashSet.mem_insertMany_list, or_assoc]

/-- Return the kept and the skipped subsequences, in that order. -/
def original (inputs : List Nat) (ds : List Requirement) (carrier : Nat → Bool) :=
  inputs.partition fun i => !(decide (inputs.length > 1) && skip carrier ds i)

def batch (inputs : List Nat) (ds : List Requirement) (carrier : Nat → Bool) :=
  if inputs.length > 1 then
    let blocked := collect carrier ds
    inputs.partition fun i => !blocked.contains i
  else (inputs, [])

theorem batch_exact (inputs : List Nat) (ds : List Requirement) (carrier : Nat → Bool) :
    batch inputs ds carrier = original inputs ds carrier := by
  unfold batch original
  split
  · next many =>
    have same (i : Nat) : (collect carrier ds).contains i = skip carrier ds i := by
      apply Bool.eq_iff_iff.mpr
      simp [Std.HashSet.contains_iff_mem, collect_mem]
    simp [many, same]
  · next few =>
    simp [few, List.partition_eq_filter_filter, Function.comp_def]
    symm
    exact List.filter_eq_self.mpr fun _ _ => rfl

/-- Carrier membership may also be indexed when it denotes membership
in the original inputs. The output itself is never reordered or deduplicated. -/
def indexed (inputs : List Nat) (ds : List Requirement) :=
  if inputs.length > 1 then batch inputs ds (Std.HashSet.ofList inputs).contains
  else (inputs, [])

theorem indexed_exact (inputs : List Nat) (ds : List Requirement) :
    indexed inputs ds = original inputs ds inputs.contains := by
  have eq : (Std.HashSet.ofList inputs).contains = inputs.contains := by
    funext i
    apply Bool.eq_iff_iff.mpr
    simp only [Std.HashSet.contains_iff_mem, Std.HashSet.mem_ofList]
  rw [indexed, eq, ← batch_exact]
  split
  · rfl
  · next few => simp [batch, few]

/-- Charge one insertion attempt per output ID and matching operand,
one requirement visit, and one lookup per output occurrence. This counts
operations, with no assumption on the cost of a hash or binary search. -/
def indexedWork (inputs : List Nat) (ds : List Requirement) : Nat :=
  if inputs.length > 1 then
    let carrier := (Std.HashSet.ofList inputs).contains
    2 * inputs.length + ds.length +
      ((ds.filter (active carrier)).map fun d => d.inputs.length).sum
  else 0

theorem indexedWork_le (inputs : List Nat) (ds : List Requirement) :
    indexedWork inputs ds ≤
      2 * inputs.length + ds.length + (ds.map fun d => d.inputs.length).sum := by
  unfold indexedWork
  split
  · apply Nat.add_le_add_left
    induction ds with
    | nil => simp
    | cons d ds ih =>
      rw [List.filter_cons]
      split <;> simp only [List.map_cons, List.sum_cons] <;> omega
  · exact Nat.zero_le _

/-- Number of requirements visited by the short-circuiting original test. -/
def probes (carrier : Nat → Bool) (i : Nat) : List Requirement → Nat
  | [] => 0
  | d :: ds =>
    if active carrier d && d.inputs.contains i then 1 else probes carrier i ds + 1

def originalProbes (inputs : List Nat) (ds : List Requirement) (carrier : Nat → Bool) : Nat :=
  if inputs.length > 1 then (inputs.map fun i => probes carrier i ds).sum else 0

theorem original_misses (inputs : List Nat) (ds : List Requirement) (carrier : Nat → Bool)
    (many : inputs.length > 1) (miss : ∀ i ∈ inputs, skip carrier ds i = false) :
    originalProbes inputs ds carrier = inputs.length * ds.length := by
  have cost (i : Nat) (no : skip carrier ds i = false) : probes carrier i ds = ds.length := by
    clear miss
    induction ds with
    | nil => rfl
    | cons d ds ih =>
      rw [skip, List.any_cons, Bool.or_eq_false_iff] at no
      rw [probes, no.1, ih no.2]
      rfl
  rw [originalProbes, ite_eq_left many]
  clear many
  induction inputs with
  | nil => simp
  | cons i xs ih =>
    obtain ⟨head, tail⟩ := List.forall_mem_cons.mp miss
    rw [List.map_cons, List.sum_cons, cost i head, ih tail, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-! ## Reuse across all outputs of one instance

Each carrier owns the operand rows of its derived requirements in source
order. A query only projects the rows of carriers in this output. On the
indexed Rust path the output list is strictly increasing, so marking an ID
specifies its unique position. The model below also preserves repeated
occurrences when read as a mask. -/

abbrev Groups := Std.HashMap Nat (List (List Nat))

def build (ds : List Requirement) : Groups :=
  ds.foldr (fun d g => if d.derived then
    g.insert d.carrier (d.inputs :: g.getD d.carrier []) else g) ∅

theorem lookup_exact (ds : List Requirement) (c : Nat) :
    (build ds).getD c [] =
      (ds.filter fun d => d.derived && d.carrier == c).map Requirement.inputs := by
  induction ds with
  | nil => simp [build]
  | cons d ds ih =>
    rw [build, List.foldr_cons, ← build, List.filter_cons]
    by_cases e : d.carrier = c <;> cases b : d.derived <;>
      simp [Std.HashMap.getD_insert, e, ih]

def requested (g : Groups) (xs : List Nat) : List (List Nat) :=
  xs.flatMap fun c => g.getD c []

theorem requested_exact (ds : List Requirement) (xs row : List Nat) :
    row ∈ requested (build ds) xs ↔
      ∃ d ∈ ds, active xs.contains d = true ∧ d.inputs = row := by
  simp only [requested, List.mem_flatMap, lookup_exact, List.mem_map, List.mem_filter,
    Bool.and_eq_true, beq_iff_eq, active, List.contains_iff_mem]
  constructor
  · rintro ⟨c,hc,d,⟨hd,yes,rfl⟩,rfl⟩
    exact ⟨d,hd,⟨yes,hc⟩,rfl⟩
  · rintro ⟨d,hd,⟨yes,hc⟩,rfl⟩
    exact ⟨d.carrier,hc,d,⟨hd,yes,rfl⟩,rfl⟩

/-- The ordering test is a flag, not a sort. Only a short, checked row
can be scanned in place of the output. -/
def short (ordered : List Nat → Bool) (xs row : List Nat) : Bool :=
  decide (row.length < xs.length) && ordered row

/-- Search in an unchecked row may be any predicate, shared with the
reference loop. Already marked positions need no further lookup. -/
def mark (ordered : List Nat → Bool) (search : List Nat → Nat → Bool)
    (xs : List Nat) (seen : Index) (row : List Nat) : Index :=
  if short ordered xs row then
    seen.insertMany (row.filter xs.contains)
  else
    seen.insertMany (xs.filter fun i => !seen.contains i && search row i)

variable {ordered : List Nat → Bool} {search : List Nat → Nat → Bool}

theorem mark_mem (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (xs row : List Nat) (seen : Index) (i : Nat) :
    i ∈ mark ordered search xs seen row ↔ i ∈ seen ∨ i ∈ xs ∧ search row i = true := by
  unfold mark
  split
  · next h =>
    have eq := valid row i (Bool.and_eq_true_iff.mp h).2
    simp [Std.HashSet.mem_insertMany_list, eq, and_comm]
  · by_cases e : i ∈ seen <;> simp [Std.HashSet.mem_insertMany_list, e]

def hidden (ordered : List Nat → Bool) (search : List Nat → Nat → Bool)
    (g : Groups) (xs : List Nat) : Index :=
  if xs.length > 1 then (requested g xs).foldl (mark ordered search xs) ∅ else ∅

private theorem project_mem (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (xs : List Nat) (rows : List (List Nat)) (seen : Index) (i : Nat) :
    i ∈ rows.foldl (mark ordered search xs) seen ↔
      i ∈ seen ∨ i ∈ xs ∧ ∃ row ∈ rows, search row i = true := by
  induction rows generalizing seen with
  | nil => simp
  | cons row rows ih =>
    rw [List.foldl_cons, ih, mark_mem valid]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, and_or_left, or_assoc]

theorem hidden_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (ds : List Requirement) (xs : List Nat) (i : Nat) :
    i ∈ hidden ordered search (build ds) xs ↔
      xs.length > 1 ∧ i ∈ xs ∧
        (ds.any fun d => active xs.contains d && search d.inputs i) = true := by
  unfold hidden
  split
  · next many =>
    simp only [project_mem valid, Std.HashSet.not_mem_empty, false_or, many, true_and,
      List.any_eq_true, Bool.and_eq_true, requested_exact]
    constructor
    · rintro ⟨hi,row,⟨d,hd,act,rfl⟩,yes⟩
      exact ⟨hi,d,hd,act,yes⟩
    · rintro ⟨hi,d,hd,act,yes⟩
      exact ⟨hi,d.inputs,⟨d,hd,act,rfl⟩,yes⟩
  · next few => simp [few]

/-- A mask bit for every occurrence, with the empty mask interpreted as
all false. This also covers an unchecked row whose search is not ordinary
membership, provided the reference loop uses that same search. -/
theorem mask_exact (valid : ∀ row i, ordered row = true → search row i = row.contains i)
    (ds : List Requirement) (xs : List Nat) :
    xs.map (hidden ordered search (build ds) xs).contains =
      xs.map (fun i => decide (xs.length > 1) &&
        ds.any fun d => active xs.contains d && search d.inputs i) := by
  apply List.map_eq_map_iff.mpr
  intro i hi
  apply Bool.eq_iff_iff.mpr
  simp only [Std.HashSet.contains_iff_mem, hidden_exact valid, hi, true_and,
    Bool.and_eq_true, decide_eq_true_eq]

def grouped (ordered : List Nat → Bool) (g : Groups) (xs : List Nat) :=
  let seen := hidden ordered List.contains g xs
  xs.partition fun i => !seen.contains i

theorem grouped_exact (ordered : List Nat → Bool) (ds : List Requirement) (xs : List Nat) :
    grouped ordered (build ds) xs = original xs ds xs.contains := by
  have same (i : Nat) (hi : i ∈ xs) :
      (hidden ordered List.contains (build ds) xs).contains i =
        (decide (xs.length > 1) && skip xs.contains ds i) :=
    List.map_eq_map_iff.mp (mask_exact (ordered := ordered) (search := List.contains)
      (fun _ _ _ => rfl) ds xs) i hi
  simp only [grouped, original, List.partition_eq_filter_filter]
  apply Prod.ext <;> apply List.filter_congr <;> intro i hi <;> simp only [Function.comp_apply, same i hi]

theorem grouped_sublists (ordered : List Nat → Bool) (g : Groups) (xs : List Nat) :
    (grouped ordered g xs).1.Sublist xs ∧ (grouped ordered g xs).2.Sublist xs := by
  simp only [grouped, List.partition_eq_filter_filter]
  exact ⟨List.filter_sublist, List.filter_sublist⟩

/-- Charge binary-search calls in one matching row. Separate costs are
the order check (only when the operands are shorter) and hashing carriers. -/
def rowProbes (ordered : List Nat → Bool) (xs row : List Nat) (seen : Index) : Nat :=
  if short ordered xs row then row.length
  else (xs.filter fun i => !seen.contains i).length

theorem rowProbes_le (xs row : List Nat) (seen : Index) (ok : ordered row = true) :
    rowProbes ordered xs row seen ≤ min xs.length row.length := by
  rw [rowProbes, short, ok]
  have le := List.length_filter_le (fun i => !seen.contains i) xs
  by_cases lt : row.length < xs.length <;> simp [lt] <;> omega

end Yulang.OutputInputs
