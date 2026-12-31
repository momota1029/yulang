import Yulang.DemandPorts

/-!
# Solving port tests with separate value and row slots

A lower bound supplies both coordinates in the same alternative. Only
the unused coordinate of each upper bound is constrained artificially.
It can always be chosen empty on the value side and bottom on the row
side. The converse reads the two relevant projections of an arbitrary
satisfying assignment.
-/
namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural

variable {n d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "T" => Test (Fin n) d K
local notation "B" => Bound (Fin (n+n)) C

def emit : T → Circuit B
  | .lo i a => .both (.atom (.lo (Fin.castAdd n i) (a.1, [])))
      (.atom (.lo (Fin.natAdd n i) (.bottom, a.2)))
  | .value i t => .atom (.hi (Fin.castAdd n i) (t, []))
  | .row i r => .atom (.hi (Fin.natAdd n i) (.top, r))

def translate (q : Circuit T) : Circuit B := q.subst emit

def encode (v : Fin n → C) : Fin (n+n) → C :=
  Fin.addCases (motive := fun _ => C)
    (fun i => ((v i).1, [])) (fun i => (.bottom, (v i).2))

def decode (w : Fin (n+n) → C) (i : Fin n) : C :=
  ((w (Fin.castAdd n i)).1, (w (Fin.natAdd n i)).2)

/-- Exact even at a fixed original valuation. -/
theorem encode_iff (q : Circuit T) (v : Fin n → C) :
    (translate q).Holds (Bound.Holds (encode v)) ↔ q.Holds (Test.Holds v) := by
  unfold translate
  apply Circuit.subst_iff
  intro t
  cases t <;> simp only [emit, Circuit.Holds, Bound.Holds, encode, Fin.addCases_left,
    Fin.addCases_right, Test.Holds]
  · exact ⟨fun h => ⟨h.1.1, h.2.2⟩,
      fun h => ⟨⟨h.1, row_refl _⟩, .refl _, h.2⟩⟩
  · exact and_iff_left (row_refl _)
  · exact and_iff_right (.top _)

/-- No normalization of a solver witness is required. -/
theorem decode_sound {q : Circuit T} {w : Fin (n+n) → C}
    (h : (translate q).Holds (Bound.Holds w)) : q.Holds (Test.Holds (decode w)) := by
  have original : q.Holds (fun t => (emit t).Holds (Bound.Holds w)) :=
    (q.subst_iff emit _ _ (fun _ => Iff.rfl)).mp h
  refine q.Holds_mono (fun t ht => ?_) original
  cases t with
  | lo => exact ⟨ht.1.1, ht.2.2⟩
  | value => exact ht.1
  | row => exact ht.2

theorem translate_iff (q : Circuit T) :
    (translate q).Feasible (.isolated _) ↔ ∃ v, q.Holds (Test.Holds v) := by
  constructor
  · rintro ⟨w, _, h⟩
    exact ⟨decode w, decode_sound h⟩
  · rintro ⟨v, h⟩
    refine ⟨encode v, ?_, (encode_iff q v).mpr h⟩
    intro i j eq
    change decide (i = j) = true at eq
    cases of_decide_eq_true eq
    exact ⟨.refl _, row_refl _⟩

/-- Every lower test adds a conjunction and one additional atom.
Neither conjunctions nor alternatives in the input are duplicated. -/
def lowerCount : Circuit T → Nat
  | .atom (.lo ..) => 1
  | .both p q | .either p q => lowerCount p + lowerCount q
  | _ => 0

theorem translate_size (q : Circuit T) :
    (translate q).nodeCount = q.nodeCount + 2 * lowerCount q ∧
    (translate q).atomCount = q.atomCount + lowerCount q ∧
    lowerCount q ≤ q.atomCount := by
  unfold translate
  induction q with
  | yes | no => simp [Circuit.subst, Circuit.nodeCount, Circuit.atomCount, lowerCount]
  | atom t =>
    cases t <;> simp [Circuit.subst, emit, Circuit.nodeCount, Circuit.atomCount, lowerCount]
  | both p q hp hq | either p q hp hq =>
    simp only [Circuit.subst, Circuit.nodeCount, Circuit.atomCount, lowerCount]
    omega

theorem translate_size_le (q : Circuit T) :
    (translate q).nodeCount ≤ q.nodeCount + 2 * q.atomCount ∧
    (translate q).atomCount ≤ 2 * q.atomCount := by
  have h := translate_size q
  omega

variable [DecidableEq K]

def solve (cap : Option Nat) (q : Circuit T) : Option Bool :=
  Spine.decide cap (translate q)

theorem solve_iff {cap : Option Nat} {q : Circuit T} {b : Bool} (h : solve cap q = some b) :
    b = true ↔ ∃ v, q.Holds (Test.Holds v) :=
  (Spine.decide_iff h).trans (translate_iff q)

theorem solve_unlimited (q : Circuit T) : ∃ b, solve none q = some b :=
  ⟨_, rfl⟩

theorem solve_none_iff (q : Circuit T) :
    solve none q = some true ↔ ∃ v, q.Holds (Test.Holds v) := by
  obtain ⟨b, hit⟩ := solve_unlimited q
  rw [hit, Option.some.injEq, solve_iff hit]

end Yulang.Demand.Interface
