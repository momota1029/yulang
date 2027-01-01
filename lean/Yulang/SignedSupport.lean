import Yulang.BoundSupport
import Yulang.UpperJudgment

/-!
# Intersecting positive evidence with negative demands

The intersection selects candidates for the final bound check only.
Every demand must still pass through intermediate ports, including
ports with no positive evidence. Both bit sets may contain stale marks.
-/
namespace Yulang.UnifiedInference.SignedSupport

open BoundSupport

def both (pos neg : Bits) : Bits := fun i => pos i && neg i

theorem read_and {w : Nat} (pos neg : Nat → BitVec w) :
    read (fun k => pos k &&& neg k) = both (read pos) (read neg) := by
  funext i
  exact BitVec.getLsbD_and

variable {B : Type} [DecidableEq B] {n : Nat} {pos neg : Bits}

def positive (bottom : B) (p : Nat → Port B) : Bits :=
  fun i => decide ((p i).lower ≠ bottom) || (p i).top

theorem intersection {a b : Bits} (lo : Covers n a pos) (hi : Covers n b neg) :
    Covers n (both a b) (both pos neg) := by
  intro i lt h
  simp only [both, Bool.and_eq_true] at h ⊢
  exact ⟨lo i lt h.1, hi i lt h.2⟩

variable {p : Nat → Port B} {bottom : B} {accept : B → B → Bool}

/-- Re-read the current port at every candidate. The two modes differ
only in whether a top flag can itself refute an explicit cap. -/
theorem failures (lo : Covers n (positive bottom p) pos) (hi : Covers n (capped p) neg)
    (empty : ∀ u, accept bottom u = true) (checkTop : Bool) :
    (indices n (both pos neg)).filter (rejected accept checkTop p) =
      (List.range n).filter (rejected accept checkTop p) := by
  apply (intersection lo hi).select
  intro i
  cases upper : (p i).upper with
  | none => simp [rejected, upper]
  | some u =>
    by_cases eq : (p i).lower = bottom
    · simp [rejected, both, positive, capped, upper, eq, empty]
    · simp [both, positive, capped, upper, eq]

theorem first_failure (lo : Covers n (positive bottom p) pos) (hi : Covers n (capped p) neg)
    (empty : ∀ u, accept bottom u = true) (checkTop : Bool) :
    (indices n (both pos neg)).find? (rejected accept checkTop p) =
      (List.range n).find? (rejected accept checkTop p) := by
  rw [← List.head?_filter, ← List.head?_filter, failures lo hi empty]

open SccProjection
open SccProjection.Region (Lower)
open SccProjection.Upper (Cap Allows Demands Uses bound meetLower)

def fits (x u : Lower) : Bool := decide (meetLower x u = x)

theorem fits_empty (u : Lower) : fits Lower.empty u = true := by
  apply decide_eq_true
  exact (Upper.fits Lower.normal_empty u).mpr fun t h => (Lower.has_empty t h).elim

/-- The extra observation none asks whether a cap is absent. An actual
top fails with every cap. A noncanonical lower also fails with every
cap because the meet is canonical and the comparison is literal. -/
private def needs (x : Lower) (top : Bool) : Option Lower.Tag → Prop
  | none => top = true ∨ ¬x.Normal
  | some t => x.Has t

private theorem pass (x : Lower) (top : Bool) (c : Cap) :
    (∀ u, c = some u → top = false ∧ fits x u = true) ↔
      ∀ t, needs x top t → Allows c t := by
  cases c with
  | none => simp [Allows]
  | some u =>
    simp only [Option.some.injEq, forall_eq', fits, decide_eq_true_eq]
    constructor
    · rintro ⟨off, eq⟩
      have norm : x.Normal := eq ▸ Upper.normal_meet x u
      rintro (_ | t)
      · simp [needs, off, norm]
      · exact (Upper.fits norm u).mp eq t
    · intro h
      have off : ¬(top = true ∨ ¬x.Normal) := h none
      obtain ⟨top', norm⟩ := not_or.mp off
      exact ⟨Bool.eq_false_iff.mpr top', (Upper.fits (Classical.byContradiction norm) u).mpr
        (fun t => h (some t))⟩

variable {g : Graph} {ds : Demands} {ports : Nat → Port Lower}

/-- The path starts at a use and ends at its supplier. A path of
length zero includes the demand at the supplier itself. -/
theorem at_supplier (ok : Bounded g) (ds : Demands) (j : Nat) (x : Lower) (top : Bool) :
    (∀ u, bound g ds j = some u → top = false ∧ fits x u = true) ↔
      ∀ a, Uses g ds j a → top = false ∧ fits x a = true := by
  rw [pass]
  simp only [Upper.bound_iff ok]
  constructor
  · intro h a use
    exact (pass x top (some a)).mpr (fun t need => h t need a use) _ rfl
  · intro h t need a use
    exact (pass x top (some a)).mp (by simpa using h a use) t need

/-- Exact membership of the ordered failure list. This connects the
word intersection to independent tests against every reachable use,
without a normality or supported-mask restriction on either side. -/
theorem endpoints (ok : Bounded g)
    (full : ∀ j, j < g.size → (ports j).upper = bound g ds j)
    (lo : Covers g.size (positive Lower.empty ports) pos)
    (hi : Covers g.size (capped ports) neg) (checkTop : Bool) (j : Nat) :
    j ∈ (indices g.size (both pos neg)).filter (rejected fits checkTop ports) ↔
      ∃ i, i < g.size ∧ Path g i j ∧ ∃ a ∈ ds i,
        ((checkTop && (ports j).top) || !fits (ports j).lower a) = true := by
  rw [failures lo hi fits_empty, List.mem_filter, List.mem_range]
  by_cases lt : j < g.size
  · have eq := at_supplier ok ds j (ports j).lower (checkTop && (ports j).top)
    rw [← full j lt] at eq
    have passAt : rejected fits checkTop ports j = false ↔
        ∀ a, Uses g ds j a → (checkTop && (ports j).top) = false ∧
          fits (ports j).lower a = true := by
      rw [← eq]
      cases upper : (ports j).upper <;> simp [rejected, upper]
    rw [and_iff_right lt, ← Bool.not_eq_false, passAt]
    have fail (a b : Bool) : ¬(a = false ∧ b = true) ↔ (a || !b) = true := by
      cases a <;> cases b <;> decide
    simp only [Classical.not_forall, Uses, fail]
    constructor
    · rintro ⟨a, ⟨i, hi, path, m⟩, bad⟩
      exact ⟨i, hi, path, a, m, bad⟩
    · rintro ⟨i, hi, path, a, m, bad⟩
      exact ⟨a, ⟨i, hi, path, m⟩, bad⟩
  · exact ⟨fun h => (lt h.1).elim, fun ⟨_, hi, path, _⟩ => (lt (path.lt ok hi)).elim⟩

/-- A rejection exists precisely when some individual demand rejects
some supplier, including a supplier at the very same port. -/
theorem rejects_iff (ok : Bounded g)
    (full : ∀ j, j < g.size → (ports j).upper = bound g ds j)
    (lo : Covers g.size (positive Lower.empty ports) pos)
    (hi : Covers g.size (capped ports) neg) (checkTop : Bool) :
    ((indices g.size (both pos neg)).find? (rejected fits checkTop ports)).isSome = true ↔
      ∃ i, i < g.size ∧ ∃ a ∈ ds i, ∃ j, Path g i j ∧
        ((checkTop && (ports j).top) = true ∨ meetLower (ports j).lower a ≠ (ports j).lower) := by
  rw [List.find?_isSome]
  simp only [← List.mem_filter, endpoints ok full lo hi, Bool.or_eq_true,
    Bool.not_eq_true', fits, decide_eq_false_iff_not]
  constructor
  · rintro ⟨j, i, h, path, a, m, bad⟩
    exact ⟨i, h, a, m, j, path, bad⟩
  · rintro ⟨i, h, a, m, j, path, bad⟩
    exact ⟨j, i, h, path, a, m, bad⟩

end Yulang.UnifiedInference.SignedSupport
