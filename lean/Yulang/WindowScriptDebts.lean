import Yulang.WindowScriptProbe

/-!
# One-way compression during Script search

A Script crossing imposes another protection or replaces an entire row.
It never subtracts from a coordinate of the existing row. A positive
coordinate therefore prevents *every future offer on this version of the
row*. Replace that row by a single disabled bit. A later transfer or reset
still assigns its new source, even to a disabled destination. This argument
does not apply to the general reversible cross/back system.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt

open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark Sign)
open Directed (allowNone)
variable {n : Nat} {m : Mark n Nat}

inductive Row (n : Nat) where
  | disabled
  | pending (due : Mark n Nat)

def nonpositive (m : Mark n Nat) : Bool :=
  m.weights.toList.all fun p => decide (p.2 ≤ 0)

def compress (m : Mark n Nat) : Row n :=
  if nonpositive m then .pending m else .disabled

def Row.pay (i : Fin n) : Row n → Row n
  | .disabled => .disabled
  | .pending m =>
    if m.weights[i]?.isSome then .pending (m.move .protect i allowNone) else .disabled

def Row.visible : Row n → Bool
  | .disabled => false
  | .pending m => m.weights.isEmpty

theorem nonpositive_iff (m : Mark n Nat) :
    nonpositive m = true ↔ ∀ i, m.read.weights i ≤ 0 := by
  simp only [nonpositive,List.all_eq_true,decide_eq_true_eq,Mark.read]
  constructor
  · intro all i
    cases eq : m.weights[i]? with
    | none => exact Int.le_refl _
    | some z => exact all (i,z) (Std.TreeMap.mem_toList_iff_getElem?_eq_some.mpr eq)
  · rintro all ⟨i,z⟩ mem
    have eq := Std.TreeMap.mem_toList_iff_getElem?_eq_some.mp mem
    simpa only [eq,Option.getD_some] using all i

theorem visible_eq (live : m.live) :
    (compress m).visible = m.catches m.key := by
  have iff := Mark.catches_eq live m.key
  change m.catches m.key = true ↔ Directed.Capturable [m.read.key] m.read at iff
  simp only [Directed.Capturable,List.mem_singleton,true_and] at iff
  apply Bool.eq_iff_iff.mpr
  rw [iff]
  unfold compress
  split
  · exact Mark.empty live
  next no =>
    exact iff_of_false Bool.false_ne_true fun all =>
      no ((nonpositive_iff _).mpr fun i => Int.le_of_eq (all i))

theorem point (m : Mark n Nat) (i j : Fin n) :
    (m.move .protect i allowNone).read.weights j =
      m.read.weights j + if j = i then 1 else 0 := by
  rw [Mark.move_eq]
  by_cases eq : i = j
  · subst j; simp [Directed.shift,allowNone,Sign.delta]
  · simp [Directed.shift,allowNone,Ne.symm eq]

theorem next_iff (live : m.live) (i : Fin n) :
    nonpositive (m.move .protect i allowNone) = true ↔
      nonpositive m = true ∧ m.weights[i]?.isSome = true := by
  simp only [nonpositive_iff,point]
  constructor
  · intro later
    constructor
    · intro j
      specialize later j
      split at later <;> omega
    · specialize later i
      cases eq : m.weights[i]? with
      | none => simp [Mark.read,eq] at later
      | some _ => rfl
  · rintro ⟨all,mem⟩ j
    by_cases here : j = i
    · subst j
      obtain ⟨z,eq⟩ := Option.isSome_iff_exists.mp mem
      have ne : z ≠ 0 := fun zero => live i (zero ▸ eq)
      specialize all i
      simp only [Mark.read,eq,Option.getD_some,ite_true] at all ⊢
      omega
    · simpa [here] using all j

theorem pay_eq (live : m.live) (i : Fin n) :
    (compress m).pay i = compress (m.move .protect i allowNone) := by
  simp only [compress,next_iff live]
  cases nonpositive m <;> simp [Row.pay]

theorem pay_shrinks (old : Row n) (i : Fin n) {after : Mark n Nat}
    (h : old.pay i = .pending after) (j : Fin n) (present : j ∈ after.weights) :
    ∃ before, old = .pending before ∧ j ∈ before.weights := by
  cases old with
  | disabled => contradiction
  | pending m =>
    refine ⟨m,rfl,?_⟩
    simp only [Row.pay] at h
    split at h
    next mem =>
      cases h
      by_cases eq : i = j
      · exact eq ▸ Std.TreeMap.mem_iff_isSome_getElem?.mpr mem
      · have h := Std.TreeMap.mem_iff_isSome_getElem?.mp present
        apply Std.TreeMap.mem_iff_isSome_getElem?.mpr
        change ((m.weights.alter i
          (ArrowPackets.Windows.Bytecode.Physical.Routing.change .protect))[j]?).isSome = true at h
        simpa [Std.TreeMap.getElem?_alter,eq] using h
    · contradiction

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt
