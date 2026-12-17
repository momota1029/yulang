import Yulang.WindowBytePattern
import Yulang.WindowByteEager

/-!
# Specialization directly into the active frame array

Each selected operand layout builds either a single next job or an
address and one cell to push. There is no recursive constructor for a
pending frame in the generated output. The immediate stack update
preserves both the decoded job and its enclosing evaluation context.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder

open Image (Word)
open Byte (Op Addr Cells)
open Control (TermTag Command Operands Instruction unpack termRow)

variable {n : Nat} {Key Atom α : Type}

inductive Transfer (n : Nat) (Key : Type) where
  | job (x : Physical.Work n Key)
  | save (x : Addr n Key Word) (f : Physical.Cell n Key)

def Plan.emit (e : Physical.Env n Key) : Plan → Operands n Key → Option (Transfer n Key)
  | .slot, .slot i => some (.job (e[i]?.getD .stuck))
  | .literal, .word w => some (.job (.value (.leaf w)))
  | .capture, .one x => some (.job (.value (.closure x e)))
  | .empty, .empty => some (.job (.value .emptyRecord))
  | .push .apply, .two x y => some (.save x (.apply (.eval y e)))
  | .push .letE, .two x y => some (.save x (.letE y e))
  | .push .branch, .three x y z => some (.save x (.branch (.eval y e) (.eval z e)))
  | .push .left, .two x y => some (.save x (.left (.eval y e)))
  | .push .fst, .one x => some (.save x .fst)
  | .push .snd, .one x => some (.save x .snd)
  | .push .first, .field j x y => some (.save x (.first j (.eval y e)))
  | .push .field, .label j x => some (.save x (.field j))
  | .push .variant, .label j x => some (.save x (.variant j))
  | .push .emit, .request k x => some (.save x (.emit k))
  | .cross, .barrier b x => some (.save x (.boundary b))
  | .handle, .handler k x y z => some (.save x (.handle k y z e))
  | _, _ => none

def transfer (e : Physical.Env n Key) (i : Instruction n Key) :=
  (specialize (tag i)).bind fun p => p.emit e (unpack i).2

def Transfer.pending (e : Physical.Env n Key) : Transfer n Key → Physical.Work n Key
  | .job x => x
  | .save x f => .frame (.eval x e) f

def Transfer.install (e : Physical.Env n Key) (s : Physical.Stack n Key) :
    Transfer n Key → Physical.State n Key
  | .job x => ⟨x,s⟩
  | .save x f => ⟨.eval x e,Physical.push s f⟩

theorem pending_eq (e : Physical.Env n Key) (i : Instruction n Key) :
    (transfer e i).map (Transfer.pending e) = some (Physical.enter e i) := by
  cases i <;> simp only [transfer,tag,specialize,termRow,Control.lookup_eq] <;> rfl

theorem installed (e : Physical.Env n Key) (s : Physical.Stack n Key) (t : Transfer n Key) :
    (t.install e s).read = (Physical.State.mk (t.pending e) s).read := by
  cases t with
  | job => rfl
  | save => simp only [Transfer.install,Transfer.pending,Physical.State.read,Physical.push_eq,
      List.map_append,List.map_singleton,attach_one,Physical.Work.read]

theorem equivalent (e : Physical.Env n Key) (s : Physical.Stack n Key) (i : Instruction n Key) :
    ∃ t, transfer e i = some t ∧
      (t.install e s).read = (Physical.State.mk (Physical.enter e i) s).read ∧
      (t.install e s).stack.cells.length ≤ s.cells.length + 1 := by
  obtain ⟨t,hit,eq⟩ := Option.map_eq_some_iff.mp (pending_eq e i)
  refine ⟨t,hit,by rw [← eq,installed],?_⟩
  cases t <;> simp [Transfer.install,Physical.push_eq]


/-- Equality of the complete physical output. In particular, no
normalization or decoding is needed on this path. -/
theorem eager (e : Physical.Env n Key) (s : Physical.Stack n Key) (i : Instruction n Key) :
    (transfer e i).map (Transfer.install e s) = some (Physical.Eager.enter e s i) := by
  cases i <;> simp only [transfer,tag,specialize,termRow,Control.lookup_eq] <;> rfl

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder
