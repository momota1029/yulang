import Fresh.UnionExpr
import Yulang.NominalListIndex

/-! §3.2. Realize the list Index implementation on a contiguous set of
    immutable locals. A negative index fails before any conversion to Nat.
    Reading cannot run the original element computation a second time. -/
namespace Fresh.Interval.UnionFlow.ListSpan
open Yulang.NominalListViews (integerIndex ValidIndex)

variable {α β : Type}

def get (r : ListSpan) (s : Nat → α) : Int → Option α
  | .ofNat j => if j < r.count then some (s (r.start + j)) else none
  | .negSucc _ => none

theorem get_exact (r : ListSpan) (s : Nat → α) (i) :
    r.get s i = integerIndex (r.slots.map s) i := by
  cases i with
  | negSucc => rfl
  | ofNat j =>
    simp only [get,integerIndex,Yulang.NominalListViews.index,List.getElem?_map,slots]
    split
    next lt => rw [List.getElem?_range' lt,Nat.one_mul]; rfl
    next ge => rw [List.getElem?_eq_none (by simpa using ge)]; rfl

theorem missing (r : ListSpan) (s : Nat → α) (i) :
    r.get s i = none ↔ ¬ (0 ≤ i ∧ i < (r.count : Int)) := by
  rw [get_exact,Yulang.NominalListViews.integerIndex_none_iff]
  simp [ValidIndex,slots]

theorem obtains {r : ListSpan} {s : Nat → α} {i a} (h : r.get s i = some a) :
    ∃ j ∈ r.slots, s j = a := by
  cases i with
  | negSucc => contradiction
  | ofNat i =>
    rw [get] at h
    split at h
    next lt =>
      exact ⟨r.start + i,List.mem_range'_1.mpr ⟨Nat.le_add_right ..,
        Nat.add_lt_add_left lt r.start⟩,Option.some.inj h⟩
    contradiction

/-- The least element type and all its widenings. -/
theorem principal (r : ListSpan) (ns : List Nat) (t : Env β) (u : Ty β) :
    r.Fits ns t u ↔ r.slots ⊆ ns ∧ Sub (fun a => ∃ j ∈ r.slots, t j a) u := by
  constructor
  · intro h
    exact ⟨fun j m => (h j m).1,fun a ⟨j,m,p⟩ => (h j m).2 a p⟩
  · rintro ⟨h,w⟩ j m
    exact ⟨h m,fun a p => w a ⟨j,m,p⟩⟩

def message (r : ListSpan) (i : Int) :=
  "index " ++ toString i ++ " out of bounds for length " ++ toString r.count

def read (r : ListSpan) (s : Nat → Value) : Value → Outcome
  | .num i => match r.get s i with
    | some v => .ok v
    | none => .abort (r.message i)
  | _ => .stuck

theorem abort_iff (r : ListSpan) (s i msg) :
    r.read s (.num i) = .abort msg ↔
    ¬ (0 ≤ i ∧ i < (r.count : Int)) ∧ r.message i = msg := by
  rw [← missing r s,read]
  cases r.get s i <;> simp

theorem safe {r : ListSpan} {s : Nat → Value} {u : Ty Base}
    (h : ∀ j ∈ r.slots, u (s j).kind) {v : Value} (ok : atom .int v.kind) :
    (r.read s v).Safe u := by
  cases v with
  | num i =>
    rw [read]
    split
    next _ hit =>
      obtain ⟨j,m,rfl⟩ := obtains hit
      exact h j m
    exact trivial
  | _ => contradiction

end Fresh.Interval.UnionFlow.ListSpan
