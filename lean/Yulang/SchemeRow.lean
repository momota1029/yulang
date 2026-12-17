import Yulang.BoundaryCut

/-!
Projection by Boundary::row before substitution. Concrete operations come
from the requested row. Open origins come from its representative's reverse
inclusion region. Forwarding is tested against the requested row again.
Operation plans and the removed keys of a Call are not part of this projection.
-/
namespace Yulang.SchemeRow
open BoundaryCut (Rows)

abbrev Key := Nat × Nat
abbrev Mode := Nat × Bool × List Nat

/-- Both inclusion and forwarding tables are indexed by destination. -/
def Edge (table : Rows) (i j : Nat) : Prop := i ∈ BoundaryCut.row table j

def Tail (table : Rows) (i origin : Nat) : Prop := origin ∈ BoundaryCut.row table i

inductive Path (edge : Nat → Nat → Prop) : Nat → Nat → Prop where
  | refl (i : Nat) : Path edge i i
  | step {i j k} : edge i j → Path edge j k → Path edge i k

private def same {α : Type} [BEq α] (a b : List α) : Bool :=
  a.all b.contains && b.all a.contains

/-- Graph::returned skips the walk for a distinct origin when no links enter
the requested row. Its full reverse closure is then just the starting row. -/
private def walk (row : Nat) (forwarded : Rows) (m : Mode) : List Nat :=
  if m.2.2.isEmpty && m.1 != row && (BoundaryCut.row forwarded row).isEmpty
  then [row] else m.2.2

private def checkMode (row : Nat) (forwarded : Rows) (m : Mode) : Bool :=
  let order := walk row forwarded m
  ReachCertificate.check (BoundaryCut.row forwarded) [row] order &&
    m.2.1 == order.contains m.1

def check (row root : Nat) (rows tails forwarded : Rows) (region : List Nat)
    (visible ops : List Key) (modes : List Mode) : Bool :=
  let origins := modes.map Prod.fst
  ReachCertificate.check (BoundaryCut.row rows) [root] region &&
  same ops visible &&
  decide (origins.Pairwise (· < ·)) &&
  same origins (region.flatMap (BoundaryCut.row tails)) &&
  modes.all (checkMode row forwarded)

private theorem same_iff {α : Type} [BEq α] [LawfulBEq α] {a b : List α} :
    same a b = true ↔ ∀ x, x ∈ a ↔ x ∈ b := by
  simp only [same, Bool.and_eq_true_iff, List.all_eq_true, List.contains_iff_mem]
  exact ⟨fun h x => ⟨h.1 x, h.2 x⟩, fun h => ⟨fun x => (h x).mp, fun x => (h x).mpr⟩⟩

private theorem paths {table : Rows} {root : Nat} {order : List Nat}
    (h : ReachCertificate.check (BoundaryCut.row table) [root] order = true) (i : Nat) :
    i ∈ order ↔ Path (Edge table) i root := by
  rw [ReachCertificate.exact_of_check h]
  constructor
  · intro reached
    induction reached with
    | seed mem =>
      rw [List.mem_singleton.mp mem]
      exact .refl _
    | step _ mem ih => exact .step mem ih
  · intro path
    clear h
    induction path with
    | refl => exact .seed (by simp)
    | step edge _ ih => exact .step ih edge

variable {row root : Nat} {rows tails forwarded : Rows} {region : List Nat}
    {visible ops : List Key} {modes : List Mode}

private theorem mode_iff {origin : Nat} {forward : Bool} {order : List Nat}
    (h : checkMode row forwarded (origin, forward, order) = true) :
    forward = true ↔ Path (Edge forwarded) origin row := by
  obtain ⟨checked, mode⟩ := Bool.and_eq_true_iff.mp h
  exact (Bool.eq_iff_iff.mp (beq_iff_eq.mp mode)).trans
    (List.contains_iff_mem.trans (paths checked origin))

theorem sorted_of_check (h : check row root rows tails forwarded region visible ops modes = true) :
    (modes.map Prod.fst).Pairwise (· < ·) := by
  simp only [check, Bool.and_eq_true_iff, decide_eq_true_eq] at h
  exact h.1.1.2

theorem exact_of_check (h : check row root rows tails forwarded region visible ops modes = true) :
    (∀ key, key ∈ ops ↔ key ∈ visible) ∧
    (∀ origin forward, (∃ order, (origin, forward, order) ∈ modes) ↔
      (∃ i, Path (Edge rows) i root ∧ Tail tails i origin) ∧
      (forward = true ↔ Path (Edge forwarded) origin row)) := by
  simp only [check, Bool.and_eq_true_iff, same_iff, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨visited, keys⟩, _⟩, origins⟩, transport⟩ := h
  refine ⟨keys, ?_⟩
  intro origin forward
  have origin_iff := origins origin
  simp only [List.mem_map, List.mem_flatMap, paths visited] at origin_iff
  constructor
  · rintro ⟨order, mem⟩
    exact ⟨origin_iff.mp ⟨_, mem, rfl⟩, mode_iff (transport _ mem)⟩
  · rintro ⟨reachable, mode⟩
    obtain ⟨⟨_, b, order⟩, mem, rfl⟩ := origin_iff.mpr reachable
    have eq : b = forward := Bool.eq_iff_iff.mpr ((mode_iff (transport _ mem)).trans mode.symm)
    exact ⟨order, eq ▸ mem⟩

/-- Substitute application-specific membership predicates for the observed
tables and for both kinds of atoms. The forward predicate describes edges,
so a zero-step path selects Forward even at an isolated origin. -/
theorem project (h : check row root rows tails forwarded region visible ops modes = true)
    {visibleAt : Nat → Key → Prop} {includes tail forward : Nat → Nat → Prop}
    {op : Key → Prop} {ret : Nat → Bool → Prop}
    (visibility : ∀ key, key ∈ visible ↔ visibleAt row key)
    (inclusions : ∀ i j, Edge rows i j ↔ includes i j)
    (origins : ∀ i j, Tail tails i j ↔ tail i j)
    (links : ∀ i j, Edge forwarded i j ↔ forward i j)
    (operations : ∀ key, op key ↔ key ∈ ops)
    (returns : ∀ i b, ret i b ↔ ∃ order, (i, b, order) ∈ modes) :
    (∀ key, op key ↔ visibleAt row key) ∧
    (∀ origin b, ret origin b ↔
      (∃ i, Path includes i root ∧ tail i origin) ∧
      (b = true ↔ Path forward origin row)) := by
  obtain ⟨keys, modes⟩ := exact_of_check h
  have inc : Edge rows = includes := funext fun i => funext fun j => propext (inclusions i j)
  have fwd : Edge forwarded = forward := funext fun i => funext fun j => propext (links i j)
  exact ⟨fun key => (operations key).trans ((keys key).trans (visibility key)),
    fun i b => (returns i b).trans (by simpa only [inc, fwd, origins] using modes i b)⟩

end Yulang.SchemeRow
