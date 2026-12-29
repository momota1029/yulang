import Yulang.EmptyColumns

/-!
# Empty lanes of a fold (§4b.1)

Each write has a set of already empty immutable inputs. The *only*
extra fact available at the back edge is that the same accumulator
lane was empty before that write. Lengths of all other inputs can vary
freely at every iteration. Both arms of a selection are possible.

This characterizes the length abstraction below. The set of writes,
the external facts, and the correspondence between a packed payload
and its lane are inputs. No invariance of sibling lanes is assumed.
-/
namespace Yulang.VacantColumns

open PacketLayouts (Layout)
open RecursiveColumns (Row pack)
open EmptyColumns (Change)

/-- The zero-preserving operation includes slicing, copying and taking
a subcolumn. Other lengths of such an operation are left unspecified. -/
inductive Op
  | concat (inputs : List Nat)
  | select (yes no : Nat)
  | preserve (source : Nat)
  | unknown

def Op.eval (read : Nat → Nat) (size : Nat) : Op → Prop
  | .concat xs => (xs.map read).sum = size
  | .select i j => read i = size ∨ read j = size
  | .preserve i => read i = 0 → size = 0
  | .unknown => True

def Op.check (zero : Nat → Bool) : Op → Bool
  | .concat xs => xs.all zero
  | .select i j => zero i && zero j
  | .preserve i => zero i
  | .unknown => false

private theorem sum_zero (xs : List Nat) (read : Nat → Nat) :
    (xs.map read).sum = 0 ↔ ∀ i ∈ xs, read i = 0 := by
  induction xs <;> simp_all

theorem Op.zero_iff (op : Op) (read : Nat → Nat) :
    op.check (fun i => decide (read i = 0)) = true ↔
    ∀ size, op.eval read size → size = 0 := by
  cases op with
  | concat xs => simp [check, eval, sum_zero]
  | select i j => simp [check, eval, or_imp, forall_and]
  | preserve i =>
    by_cases h : read i = 0
    · simp [check, eval, h]
    · simp only [check, eval, h, decide_false, false_implies, true_implies]
      exact iff_of_false (by decide) (fun all => Nat.one_ne_zero (all 1))
  | unknown =>
    exact iff_of_false (by simp [check]) (fun all => Nat.one_ne_zero (all 1 trivial))

theorem Op.mono {f g : Nat → Bool} (op : Op) (h : ∀ i, f i = true → g i = true)
    (ok : op.check f = true) : op.check g = true := by
  cases op <;> simp [check] at *
  · exact fun i mem => h i (ok i mem)
  · exact ⟨h _ ok.1, h _ ok.2⟩
  · exact h _ ok

structure Write where
  known : List Nat
  op : Op

def Write.check (slot : Nat) (w : Write) : Bool :=
  w.op.check (fun i => decide (i = slot ∨ i ∈ w.known))

def Write.step (slot before after : Nat) (w : Write) : Prop :=
  ∃ read : Nat → Nat, read slot = before ∧ (∀ i ∈ w.known, read i = 0) ∧ w.op.eval read after

theorem Write.exact (slot : Nat) (w : Write) :
    w.check slot = true ↔ ∀ size, w.step slot 0 size → size = 0 := by
  constructor
  · rintro ok size ⟨read, prior, known, run⟩
    apply (Op.zero_iff w.op read).mp _ size run
    refine w.op.mono (f := fun i => decide (i = slot ∨ i ∈ w.known)) ?_ ok
    intro i
    simp only [decide_eq_true_eq]
    rintro (rfl | mem)
    · exact prior
    · exact known _ mem
  · intro all
    let read (i : Nat) := if i = slot ∨ i ∈ w.known then 0 else 1
    have ok := (w.op.zero_iff read).mpr fun size run =>
      all size ⟨read, by simp [read], fun i h => by simp [read, h], run⟩
    have eq : (fun i => decide (read i = 0)) =
        (fun i => decide (i = slot ∨ i ∈ w.known)) := by
      funext i
      by_cases h : i = slot ∨ i ∈ w.known <;> simp [read, h]
    rw [eq] at ok
    exact ok

inductive Reach (slot : Nat) (initial : Bool) (writes : List Write) : Nat → Prop
  | start (size) (bound : initial = true → size = 0) : Reach slot initial writes size
  | step {a b} {w : Write} (prev : Reach slot initial writes a)
      (member : w ∈ writes) (run : w.step slot a b) : Reach slot initial writes b

def check (slot : Nat) (initial : Bool) (writes : List Write) : Bool :=
  initial && writes.all (Write.check slot)

theorem exact (slot : Nat) (initial : Bool) (writes : List Write) :
    check slot initial writes = true ↔ ∀ n, Reach slot initial writes n → n = 0 := by
  simp only [check, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨seed, all⟩ _ path
    induction path with
    | start _ h => exact h seed
    | @step a b w _ mem run ih =>
      subst a
      exact (Write.exact slot w).mp (all w mem) _ run
  · intro h
    constructor
    · cases initial with
      | true => rfl
      | false => exact (Nat.one_ne_zero (h 1 (.start 1 (by simp)))).elim
    · intro w mem
      exact (Write.exact slot w).mpr fun n run =>
        h n (.step (.start 0 (fun _ => rfl)) mem run)

theorem complete {slot initial writes} (ok : check slot initial writes = true)
    (a b : Layout) (xs : List (Row a)) (run : Reach slot initial writes xs.length) :
    Change.apply (.empty a b) (pack a xs) = some (pack b []) := by
  have h := List.length_eq_zero_iff.mp ((exact slot initial writes).mp ok _ run)
  subst xs
  exact (Change.exact (.empty a b) [] []).mpr rfl

namespace Replay

def verify (slot : Nat) (initial : Bool) (writes : List Write) (reported : Bool) : Bool :=
  check slot initial writes == reported

theorem exact {slot initial writes reported}
    (h : verify slot initial writes reported = true) :
    reported = true ↔ ∀ n, Reach slot initial writes n → n = 0 := by
  simp only [verify, beq_iff_eq] at h
  rw [← h, VacantColumns.exact]

end Replay
end Yulang.VacantColumns
