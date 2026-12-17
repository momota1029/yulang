import Yulang.BoundaryCut
import Yulang.RowPropagation

/-!
Graph::boundary and Graph::parameter_boundary insert into the same exits map.
The trace starts with an empty map. Each attempt records source row, target
rows, outer rows and acceptance, in chronological order. A rejected attempt
leaves the previous cell in place. Permissions are queried at propagation
time. The caller supplies the trace, the contract tables and the numbering
from raw row ids to (row, operation) stamps.
-/
namespace Yulang.ExitTable

abbrev Write := Nat × List Nat × List Nat × Bool
abbrev Cell := Nat × List Nat × List Nat

private def inserts (src : Nat) (w : Write) : Bool := w.1 == src && w.2.2.2

def latest (writes : List Write) (src : Nat) : Option (List Nat × List Nat) :=
  (writes.reverse.find? (inserts src)).map fun w => (w.2.1, w.2.2.1)

/-- Strict source order also rejects duplicate keys, even for identical cells. -/
def check (writes : List Write) (actual : List Cell) : Bool :=
  let keys := actual.map Prod.fst
  decide (keys.Pairwise (· < ·)) &&
    (keys ++ writes.map Prod.fst).all fun i => actual.lookup i == latest writes i

variable {writes : List Write} {cells : List Cell} {src : Nat} {targets outer : List Nat}

theorem check_iff :
    check writes cells = true ↔
    (cells.map Prod.fst).Pairwise (· < ·) ∧ ∀ i, cells.lookup i = latest writes i := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq, List.all_eq_true, beq_iff_eq]
  refine and_congr_right fun _ => ⟨?_, fun h i _ => h i⟩
  intro eq i
  by_cases seen : i ∈ cells.map Prod.fst ++ writes.map Prod.fst
  · exact eq i seen
  simp only [List.mem_append, List.mem_map, not_or, not_exists, not_and] at seen
  have missing : cells.lookup i = none := List.lookup_eq_none_iff.mpr fun c mem =>
    bne_iff_ne.mpr (Ne.symm (seen.1 c mem))
  have skipped : writes.reverse.find? (inserts i) = none := by
    apply List.find?_eq_none.mpr
    intro w mem
    simp [inserts, seen.2 w (List.mem_reverse.mp mem)]
  simp [latest, missing, skipped]

theorem nodup_of_check (h : check writes cells = true) : (cells.map Prod.fst).Nodup :=
  List.nodup_iff_pairwise_ne.mpr ((check_iff.mp h).1.imp Nat.ne_of_lt)

/-- The suffix can contain further rejected attempts for the same source. -/
def Last (writes : List Write) (src : Nat) (targets outer : List Nat) : Prop :=
  ∃ earlier later, writes = earlier ++ (src, targets, outer, true) :: later ∧
    ∀ w ∈ later, w.1 = src → w.2.2.2 = false

theorem lookup_of_check (h : check writes cells = true) :
    cells.lookup src = some (targets, outer) ↔ Last writes src targets outer := by
  rw [(check_iff.mp h).2, latest, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨i, ts, os, accepted⟩, found, same⟩
    obtain ⟨hit, after, before, split, fresh⟩ := List.find?_eq_some_iff_append.mp found
    simp [inserts] at hit
    cases same
    obtain ⟨rfl, rfl⟩ := hit
    refine ⟨before.reverse, after.reverse, ?_, ?_⟩
    · simpa using congrArg List.reverse split
    · intro w mem key
      simpa [inserts, key] using fresh w (List.mem_reverse.mp mem)
  · rintro ⟨before, after, rfl, fresh⟩
    refine ⟨(src, targets, outer, true), List.find?_eq_some_iff_append.mpr ?_, rfl⟩
    refine ⟨by simp [inserts], after.reverse, before.reverse, by simp, ?_⟩
    intro w mem
    by_cases key : w.1 = src
    · simp [inserts, fresh w (List.mem_reverse.mp mem) key]
    · simp [inserts, key]

theorem exact_of_check (h : check writes cells = true) :
    (src, targets, outer) ∈ cells ↔ Last writes src targets outer := by
  rw [← lookup_of_check h]
  constructor
  · intro mem
    obtain ⟨before, after, eq⟩ := List.mem_iff_append.mp mem
    have nd := nodup_of_check h
    rw [eq, List.map_append, List.map_cons, List.nodup_append] at nd
    refine List.lookup_eq_some_iff.mpr ⟨before, after, eq, ?_⟩
    intro c hc
    apply bne_iff_ne.mpr
    intro same
    exact nd.2.2 src (List.mem_map.mpr ⟨c, hc, same.symm⟩) src (by simp) rfl
  · intro found
    obtain ⟨before, after, eq, _⟩ := List.lookup_eq_some_iff.mp found
    exact List.mem_iff_append.mpr ⟨before, after, eq⟩

/-- A checked cut with no later accepted replacement survives precisely
when its insertion guard holds. If it fails, the earlier binding survives. -/
theorem lookup_of_cut {earlier later : List Write} {next : BoundaryCut.Rows}
    {outputs observers order : List Nat} {stop accepted : Bool}
    (valid : check (earlier ++ (src, targets, outer, accepted) :: later) cells = true)
    (final : ∀ w ∈ later, w.1 = src → w.2.2.2 = false)
    (cut : BoundaryCut.check next src outputs observers order targets stop accepted = true) :
    (∀ i, i ∈ targets ↔
      ReachCertificate.Reaches (BoundaryCut.cut next outputs stop) [src] i ∧ i ∈ outputs) ∧
    ((stop = false ∨ ∃ i, ReachCertificate.Reaches (BoundaryCut.cut next outputs stop) [src] i ∧
      i ∉ outputs ∧ i ∈ observers) ∧ cells.lookup src = some (targets, outer) ∨
     stop = true ∧ (∀ i, ReachCertificate.Reaches (BoundaryCut.cut next outputs stop) [src] i →
       i ∉ outputs → i ∉ observers) ∧ cells.lookup src = latest earlier src) := by
  obtain ⟨exits, guard⟩ := BoundaryCut.exact_of_check cut
  refine ⟨exits, ?_⟩
  cases accepted with
  | true => exact .inl ⟨guard.mp rfl, (lookup_of_check valid).mpr ⟨earlier, later, rfl, final⟩⟩
  | false =>
    have no := mt guard.mpr Bool.false_ne_true
    simp at no
    refine .inr ⟨no.1, no.2, ?_⟩
    have skip : later.reverse.find? (inserts src) = none := by
      apply List.find?_eq_none.mpr
      intro w mem
      simpa [inserts] using final w (List.mem_reverse.mp mem)
    rw [(check_iff.mp valid).2]
    simp [latest, List.find?_append, skip, inserts]

/-- A present declaration with no restriction is Glob. A present list
permits exactly its members, so the empty list is Hidden. Missing declarations
use the fallback chosen at the query. -/
abbrev Grant := Option (List Nat)
abbrev Contracts := List (Nat × Grant)
abbrev Exit := Bool × List Bool × List Nat

def grant (contracts : Contracts) (parent : Nat) (fallback : Bool) (i : Nat) : Bool :=
  match contracts.lookup i with
  | none => fallback
  | some none => true
  | some (some allowed) => allowed.contains parent

/-- Graph::contract checks local grants before opened grants. -/
theorem grant_append (localGrants opened : Contracts) (parent : Nat) (fallback : Bool) (i : Nat) :
    grant (localGrants ++ opened) parent fallback i =
      if (localGrants.lookup i).isSome then grant localGrants parent fallback i
      else grant opened parent fallback i := by
  unfold grant
  rw [List.lookup_append]
  cases localGrants.lookup i <;> rfl

def checkGrant (cells : List Cell) (contracts : Contracts) (src parent : Nat)
    (actual : Option Exit) : Bool :=
  actual == (cells.lookup src).map fun (ts, os) =>
    (grant contracts parent (!os.isEmpty) src, os.map (grant contracts parent false), ts)

variable {contracts : Contracts} {parent : Nat} {actual : Option Exit}

theorem grant_of_checks (valid : check writes cells = true)
    (checked : checkGrant cells contracts src parent actual = true) :
    (actual = none ↔ ∀ ts os, ¬Last writes src ts os) ∧
    (∀ inner bits ts, actual = some (inner, bits, ts) ↔
      ∃ os, Last writes src ts os ∧ inner = grant contracts parent (!os.isEmpty) src ∧
        bits = os.map (grant contracts parent false)) := by
  rw [checkGrant, beq_iff_eq] at checked
  rw [checked]
  simp only [← lookup_of_check valid]
  rcases cells.lookup src with _ | ⟨ts, os⟩ <;> simp [and_assoc]
  constructor <;> intro bits target <;> rw [eq_comm (a := bits), ← and_assoc, and_comm]

def Allows (contracts : Contracts) (parent i : Nat) (fallback : Prop) : Prop :=
  match contracts.lookup i with
  | none => fallback
  | some none => True
  | some (some parents) => parent ∈ parents

def Permitted (contracts : Contracts) (src parent : Nat) (outer : List Nat) : Prop :=
  Allows contracts parent src (outer ≠ []) ∧ ∀ i ∈ outer, Allows contracts parent i False

theorem grant_iff (contracts : Contracts) (parent i : Nat) (fallback : Bool) :
    grant contracts parent fallback i = true ↔ Allows contracts parent i (fallback = true) := by
  unfold grant Allows
  rcases contracts.lookup i with _ | (_ | parents) <;> simp

/-- Renumber only the target rows. The grants are still queried at the
original source and outer rows. -/
def number (stamp : Nat → Nat) (exit : Exit) : Exit :=
  (exit.1, exit.2.1, exit.2.2.map stamp)

/-- For an unhandled visited pair, the final accepted cell determines
both visibility and the choice between ordinary and bypass edges. -/
theorem propagation_of_checks {table : List RowPropagation.Entry} {seeds visible : List Nat}
    {i : Nat} {normal : List Nat} {conversion : Option Nat} (stamp : Nat → Nat)
    (valid : check writes cells = true)
    (checked : checkGrant cells contracts src parent actual = true)
    (solved : RowPropagation.check table seeds visible = true)
    (entry : table[i]? = some (false, actual.map (number stamp), normal, conversion)) :
    (i ∈ visible ↔ ∀ ts os, Last writes src ts os → Permitted contracts src parent os) ∧
    (∀ j, RowPropagation.Follows table[i]? j ↔
      (i ∈ visible ∧ (j ∈ normal ∨ conversion = some j)) ∨
      ∃ ts os, Last writes src ts os ∧ ¬Permitted contracts src parent os ∧
        ∃ r ∈ ts, stamp r = j) := by
  have reached := (ReachCertificate.exact_of_check (Bool.and_eq_true_iff.mp solved).1 i).mp
    (List.mem_range.mpr (List.getElem?_eq_some_iff.mp entry).choose)
  rw [checkGrant, beq_iff_eq] at checked
  simp only [← lookup_of_check valid, (RowPropagation.exact_of_check solved).1, reached, true_and,
    entry, checked]
  rcases cells.lookup src with _ | ⟨ts, os⟩
  · simp [RowPropagation.Follows, RowPropagation.Exposed]
  · simp [RowPropagation.Follows, RowPropagation.Exposed, number, Permitted, grant_iff,
      List.mem_map, and_assoc]

end Yulang.ExitTable
