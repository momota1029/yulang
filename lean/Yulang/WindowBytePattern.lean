import Yulang.WindowByteLoader

/-!
# Specialize instruction dispatch before compiling the interpreter

The tag fixes both the operand layout and the operation. A row for the
native interpreter must supply exactly the child addresses, in order,
and preserve the non-address argument. A missing entry or mismatched
action is a failure here, distinct even from the valid stuck job.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder

open Image (Word)
open Byte (Op Addr Cells)
open Control (TermTag Command Operands Instruction unpack termRow)

variable {n : Nat} {Key Atom α : Type}

inductive DataField where
  | index | word | key | boundary
  deriving DecidableEq

/-- At most one initial data field. Every remaining field is an address. -/
structure Pattern where
  first : Option DataField
  arity : Nat
  deriving DecidableEq

inductive Frame where
  | apply | letE | branch | left | fst | snd | first | field | variant | emit

inductive Plan where
  | slot | literal | capture | empty
  | push (f : Frame) | cross | handle

def select : Command → Option Plan
  | .Lookup => some .slot
  | .Literal => some .literal
  | .Capture => some .capture
  | .EvalApply => some (.push .apply)
  | .EvalLet => some (.push .letE)
  | .EvalBranch => some (.push .branch)
  | .EvalLeft => some (.push .left)
  | .EvalFst => some (.push .fst)
  | .EvalSnd => some (.push .snd)
  | .Empty => some .empty
  | .EvalFirst => some (.push .first)
  | .EvalField => some (.push .field)
  | .EvalVariant => some (.push .variant)
  | .EvalEmit => some (.push .emit)
  | .EvalBoundary => some .cross
  | .EvalHandler => some .handle
  | _ => none

/-- This function runs in the generator. -/
def specialize (t : TermTag) := select (termRow t)

def Plan.pattern : Plan → Pattern
  | .slot => ⟨some .index,0⟩
  | .literal => ⟨some .word,0⟩
  | .empty => ⟨none,0⟩
  | .capture | .push .fst | .push .snd => ⟨none,1⟩
  | .push .apply | .push .letE | .push .left => ⟨none,2⟩
  | .push .branch => ⟨none,3⟩
  | .push .first => ⟨some .index,2⟩
  | .push .field | .push .variant => ⟨some .index,1⟩
  | .push .emit => ⟨some .key,1⟩
  | .cross => ⟨some .boundary,1⟩
  | .handle => ⟨some .key,3⟩

def tag : Op n Key Atom α → TermTag
  | .var .. => .Var
  | .lit .. => .Lit
  | .lam .. => .Lam
  | .app .. => .App
  | .letE .. => .LetE
  | .branch .. => .Branch
  | .pair .. => .Pair
  | .fst .. => .Fst
  | .snd .. => .Snd
  | .emptyRecord => .EmptyRecord
  | .record .. => .Record
  | .field .. => .Field
  | .variant .. => .Variant
  | .request .. => .Request
  | .boundary .. => .Boundary
  | .handler .. => .Handler

def dataField : Op n Key Atom α → Option DataField
  | .var .. | .record .. | .field .. | .variant .. => some .index
  | .lit .. => some .word
  | .request .. | .handler .. => some .key
  | .boundary .. => some .boundary
  | _ => none

theorem shape (i : Op n Key Atom α) :
    (specialize (tag i)).map Plan.pattern = some ⟨dataField i, i.children.length⟩ := by
  cases i <;> simp only [specialize,termRow,Control.lookup_eq,tag] <;> rfl

theorem short (t : TermTag) :
    ∃ p, specialize t = some p ∧ p.pattern.arity ≤ 3 := by
  cases t <;> simp only [specialize,termRow,Control.lookup_eq] <;> exact ⟨_,rfl,by decide⟩

/-- The register operations of one arm of the generated match. -/
def Plan.issue (env : Env n Key) : Plan → Operands n Key → Option (Work n Key)
  | .slot, .slot i => some (env[i]?.getD .stuck)
  | .literal, .word w => some (.value (.leaf w))
  | .capture, .one x => some (.value (.closure x env))
  | .empty, .empty => some (.value .emptyRecord)
  | .push .apply, .two x y => some (.frame (.eval x env) (.apply (.eval y env)))
  | .push .letE, .two x y => some (.frame (.eval x env) (.letE y env))
  | .push .branch, .three x y z =>
      some (.frame (.eval x env) (.branch (.eval y env) (.eval z env)))
  | .push .left, .two x y => some (.frame (.eval x env) (.left (.eval y env)))
  | .push .fst, .one x => some (.frame (.eval x env) .fst)
  | .push .snd, .one x => some (.frame (.eval x env) .snd)
  | .push .first, .field j x y => some (.frame (.eval x env) (.first j (.eval y env)))
  | .push .field, .label j x => some (.frame (.eval x env) (.field j))
  | .push .variant, .label j x => some (.frame (.eval x env) (.variant j))
  | .push .emit, .request k x => some (.frame (.eval x env) (.emit k))
  | .cross, .barrier b x => some (.seal (.eval x env) (.boundary b))
  | .handle, .handler k x y z => some (.seal (.eval x env) (.handle k y z env))
  | _, _ => none

def issue (env : Env n Key) (i : Instruction n Key) :=
  (specialize (tag i)).bind fun p => p.issue env (unpack i).2

theorem issued (env : Env n Key) (i : Instruction n Key) :
    issue env i = some (Bytecode.enter env i) := by
  cases i <;> simp only [issue,tag,specialize,termRow,Control.lookup_eq] <;> rfl

theorem at_address (env : Env n Key) (a : Addr n Key Word) :
    issue env a.fetch = some (Control.evaluate env a.fetch) := by
  rw [issued, Control.evaluate_eq]


end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Decoder
