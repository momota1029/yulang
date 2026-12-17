import Yulang.DispatchRegisters
import Yulang.OutputReplay

/-!
# Fixed method inputs at a use

The packed pass supplies the two widening keys. A closed numeric entry
can also return an untagged integer. The wave which solved the method
has already inspected all predecessors. Retain its decision for this
particular occurrence, without another graph search or an assumption
that an operand bounded by a numeric type is an integer.

`delivered_iff` links the consumed answer to every later completion
and every admissible valuation. `faithful` quantifies over the actual
payload, operation and result. The frontend still supplies the graph,
the two port addresses, and the correspondence of the live payload
with this input. The replay checks actual observations of these fields.
-/
namespace Yulang.UnifiedInference.GroundedDispatch

open Fresh (Base)
open AssociatedBounds (Fixed Admissible atom)
open AssociatedBounds.Wave (Completion)
open DispatchRepresentation (Item IsValue atom_contains)
open DispatchRegisters (Tag demand)
open OutputReplay (Snapshot Read)

structure Address where
  receiver : Nat
  input : Nat
  result : Nat
  start : Nat
  stop : Nat
  deriving DecidableEq

/-- These scalar keys cannot have a strictly narrower payload. -/
def direct (b : Base) : Bool :=
  match b with
  | .int | .bool | .str => true
  | .rat | .float => false

theorem direct_iff (b : Base) : direct b ↔ ∀ a : Base, a.below b → a = b := by
  cases b with
  | rat => exact ⟨fun _x => by contradiction, fun h => by have := h .int rfl; contradiction⟩
  | float => exact ⟨fun _x => by contradiction, fun h => by have := h .int rfl; contradiction⟩
  | _ =>
    constructor
    · intro _ a le
      cases a <;> first | rfl | contradiction
    · intro _; rfl

def candidate (r : Read) : Option Base :=
  if r.blocked then none else
    [.int,.bool,.str].find? fun a => decide (r.exact = some (atom a))

theorem candidate_iff (r : Read) (b : Base) :
    candidate r = some b ↔ direct b ∧ r.blocked = false ∧ r.exact = some (atom b) := by
  unfold candidate
  cases h : r.blocked with
  | true => simp
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, true_and]
    constructor
    · intro eq
      have ok := List.find?_some eq
      have mem := List.mem_of_find?_eq_some eq
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      refine ⟨?_, of_decide_eq_true ok⟩
      rcases mem with rfl | rfl | rfl <;> rfl
    · rintro ⟨d,e⟩
      rw [e]
      cases b <;> first | rfl | contradiction

/-- Pair an original direct demand with the successful scalar read.
The range is that of the method at the use, not the callee's body. -/
def deliver (s : Snapshot) (r : Read) (source dest : Address) : Option Base :=
  if source = dest ∧ s.start = dest.input then candidate r else none

variable {s : Snapshot} {r : Read} {source dest : Address}

theorem delivered_iff (ok : OutputReplay.check s r) (b : Base) :
    deliver s r source dest = some b ↔
      source = dest ∧ s.start = dest.input ∧ direct b ∧
      ∀ q, Completion s.pending s.query q → Fixed q b := by
  rw [←OutputReplay.selects ok b, deliver]
  split
  · next h => simp [h.1,h.2,candidate_iff]
  · next h => exact ⟨fun _x => by contradiction, fun f => False.elim (h ⟨f.1,f.2.1⟩)⟩

theorem faithful {α β} {b : Base} (ok : OutputReplay.check s r)
    (result : deliver s r source dest = some b)
    {q : AssociatedBounds.Query Nat} (later : Completion s.pending s.query q)
    {ξ : Nat → Base} (admit : Admissible q.cap ξ) {v : Item α} (live : IsValue q ξ v)
    (convert : Base → Item α → Item α) (identity : convert v.kind v = v)
    (dispatch : Base → Item α → β) :
    let t := (Tag.upper none).recover (deliver s r source dest)
    v.kind = b ∧ t.key = some b ∧ demand convert dispatch v t = some (dispatch b v) := by
  obtain ⟨_,_,closed,fixed⟩ := (delivered_iff ok b).mp result
  have le := (atom_contains v.kind b).mp ((fixed q later ξ admit _).mp live)
  have eq := (direct_iff b).mp closed _ le
  rw [result]
  refine ⟨eq,rfl,?_⟩
  change some (dispatch b (convert b v)) = _
  rw [←eq,identity]

/-- No algorithm-selected key is used to decide the proposed answer. -/
def check (s : Snapshot) (r : Read) (source dest : Address) (output : Option Base) :=
  OutputReplay.check s r && decide (deliver s r source dest = output)

theorem checked {b : Base} :
    check s r source dest (some b) ↔
      OutputReplay.check s r ∧ source = dest ∧ s.start = dest.input ∧ direct b ∧
      ∀ q, Completion s.pending s.query q → Fixed q b := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨fun h => ⟨h.1,(delivered_iff h.1 b).mp h.2⟩,
    fun h => ⟨h.1,(delivered_iff h.1 b).mpr h.2⟩⟩

end Yulang.UnifiedInference.GroundedDispatch
