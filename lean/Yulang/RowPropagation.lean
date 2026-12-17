import Yulang.ReachCertificate
import Yulang.RustVisibility

/-!
The input table numbers (row, operation) pairs by first visit. An entry gives
the handled flag, an optional (inner grant, outer grants, bypass targets),
normal successors and an optional conversion. The observations and numbering
are supplied by the caller. Only edges taken at the given grants are traversed.
-/
namespace Yulang.RowPropagation
open ReachCertificate (Reaches)

abbrev Entry := Bool × Option (Bool × List Bool × List Nat) × List Nat × Option Nat

private def action : Option Entry → Bool × List Nat
  | some (false, exit, normal, conversion) =>
    let ordinary := (true, normal ++ conversion.toList)
    match exit with
    | none => ordinary
    | some (inner, outer, targets) =>
      if RustVisibility.bypass.eval #v[inner, outer.all id] then (false, targets)
      else ordinary
  | _ => (false, [])

def next (table : List Entry) (i : Nat) : List Nat := (action table[i]?).2

def check (table : List Entry) (seeds visible : List Nat) : Bool :=
  let order := List.range table.length
  ReachCertificate.check (next table) seeds order &&
    visible.isPerm (order.filter fun i => (action table[i]?).1)

/-- An unhandled operation is visible unless an exit denies passage. -/
def Exposed : Option Entry → Prop
  | some (false, none, _, _) => True
  | some (false, some (inner, outer, _), _, _) => inner = true ∧ ∀ b ∈ outer, b = true
  | _ => False

/-- A denied operation skips the current row and takes only bypass edges. -/
def Follows (e : Option Entry) (j : Nat) : Prop :=
  match e with
  | some (false, exit, normal, conversion) =>
    (Exposed e ∧ (j ∈ normal ∨ conversion = some j)) ∨
    match exit with
    | some (_, _, targets) => ¬Exposed e ∧ j ∈ targets
    | none => False
  | _ => False

private theorem action_spec (e : Option Entry) :
    ((action e).1 = true ↔ Exposed e) ∧ (∀ j, j ∈ (action e).2 ↔ Follows e j) := by
  rcases e with _ | ⟨_ | _, exit, normal, conversion⟩
  · simp [action, Exposed, Follows]
  · rcases exit with _ | ⟨inner, outer, targets⟩
    · simp [action, Exposed, Follows]
    have grants : RustVisibility.bypass.eval #v[inner, outer.all id] = false ↔
        inner = true ∧ ∀ b ∈ outer, b = true := by
      change (!inner || !outer.all id) = false ↔ _
      simp [List.all_eq_true]
    simp only [action, Follows, Exposed, ← grants]
    cases RustVisibility.bypass.eval #v[inner, outer.all id] <;> simp
  · simp [action, Exposed, Follows]

/-- Closure conditions on predicates for visited and visible pairs. -/
structure Solution (table : List Entry) (seeds : List Nat) (seen output : Nat → Prop) : Prop where
  seed : ∀ i ∈ seeds, seen i
  step : ∀ i, seen i → ∀ j, Follows table[i]? j → seen j
  emit : ∀ i, seen i → Exposed table[i]? → output i

def Least (table : List Entry) (seeds : List Nat) (seen output : Nat → Prop) : Prop :=
  Solution table seeds seen output ∧
  ∀ s v, Solution table seeds s v → (∀ i, seen i → s i) ∧ (∀ i, output i → v i)

variable {table : List Entry} {seeds visible : List Nat}

theorem nodup_of_check (h : check table seeds visible = true) : visible.Nodup :=
  (List.isPerm_iff.mp (Bool.and_eq_true_iff.mp h).2).symm.nodup
    (List.nodup_range.sublist List.filter_sublist)

theorem exact_of_check (h : check table seeds visible = true) :
    (∀ i, i ∈ visible ↔ Reaches (next table) seeds i ∧ Exposed table[i]?) ∧
    Least table seeds (fun i => i < table.length) (fun i => i ∈ visible) := by
  obtain ⟨valid, reported⟩ := Bool.and_eq_true_iff.mp h
  have arrived (i : Nat) : i < table.length ↔ Reaches (next table) seeds i :=
    List.mem_range.symm.trans (ReachCertificate.exact_of_check valid i)
  have exposed (i : Nat) : i ∈ visible ↔ Reaches (next table) seeds i ∧ Exposed table[i]? := by
    rw [(List.isPerm_iff.mp reported).mem_iff, List.mem_filter, List.mem_range,
      arrived, (action_spec _).1]
  refine ⟨exposed, ⟨?_, ?_, ?_⟩, ?_⟩
  · exact fun i seed => (arrived i).mpr (.seed seed)
  · intro i seen j edge
    exact (arrived j).mpr (.step ((arrived i).mp seen) ((action_spec _).2 j |>.mpr edge))
  · exact fun i seen emit => (exposed i).mpr ⟨(arrived i).mp seen, emit⟩
  · intro s v solution
    have minimal (i : Nat) (path : Reaches (next table) seeds i) : s i := by
      induction path with
      | seed mem => exact solution.seed _ mem
      | step _ edge ih => exact solution.step _ ih _ ((action_spec _).2 _ |>.mp edge)
    refine ⟨fun i seen => minimal i ((arrived i).mp seen), ?_⟩
    intro i mem
    obtain ⟨path, emit⟩ := (exposed i).mp mem
    exact solution.emit i (minimal i path) emit

open ReturnedVisibility UnifiedInference.QualifiedExecution.RecursiveForwarding
open Directed OperationalTyping

/-- Connect the least solution to the signed meaning of an inward
    path at a visited stamp. The grant observations are supplied by
    the caller. This says nothing about selecting those masks from
    syntax, nor about a request with an outstanding negative weight. -/
theorem visible_iff_capture {n : Nat} {Key : Type}
    (coord : Nat → Fin n) (atRow : Nat) (inner : Permission Key)
    (outer : Masks Key) (k : Key) {i : Nat} {targets normal : List Nat}
    {conversion : Option Nat} (valid : check table seeds visible = true)
    (stamp : table[i]? = some (false,
      some (inner k, (observe k outer).map Prod.snd, targets), normal, conversion)) :
    i ∈ visible ↔ Capturable [k] (UnifiedInference.SignedHandler.cross
      (inward coord ((atRow,inner) :: outer)) (raw k)) := by
  obtain ⟨visited, _⟩ := List.getElem?_eq_some_iff.mp stamp
  have path : Reaches (next table) seeds i :=
    (ReachCertificate.exact_of_check (Bool.and_eq_true_iff.mp valid).1 i).mp
      (List.mem_range.mpr visited)
  rw [(exact_of_check valid).1, stamp, ← RustVisibility.bypass_all]
  simp [path, Exposed, RustVisibility.bypass, RustVisibility.Guard.eval]

end Yulang.RowPropagation
