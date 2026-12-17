import Yulang.JumpLayout
import Fresh.WordMachine

/-!
# Scalar commands with operands

One command produces a change of control and, for ordinary sequencing,
the next stack. The following module implements frame changes. The raw
machine uses ordinary values. The prepared machine uses canonical
packed words, including a checked small-integer path with an exact
fallback. Primitive meanings are those of Fresh.Interval.UnionFlow.
-/

namespace Yulang.Jump.VM
open Fresh.Interval.UnionFlow (Value Outcome Cast binary showValue)
open Fresh.WordMachine (Word unpack pack roundtrip fast fast_exact)

abbrev Primitive := Fresh.Interval.UnionFlow.Op

inductive Binary where
  | prim (op : Primitive)
  | textEq | textLess | textGreater
  deriving DecidableEq

def Binary.eval : Binary → Value → Value → Outcome
  | .prim op, x, y => binary op x y
  | .textEq, .text x, .text y => .ok (.bit (decide (x = y)))
  | .textLess, .text x, .text y => .ok (.bit (decide (x < y)))
  | .textGreater, .text x, .text y => .ok (.bit (decide (y < x)))
  | _, _, _ => .stuck

inductive Unary where
  | cast (c : Cast)
  | display | stop
  deriving DecidableEq

def Unary.eval : Unary → Value → Outcome
  | .cast c, x => .ok (c.run x)
  | .display, x => .ok (.text (showValue x))
  | .stop, .text s => .abort s
  | .stop, _ => .stuck

variable {α : Type}

/-- Emit cancellation/abort rather than pushing a value in that case. -/
inductive Move (α : Type) where
  | go (pc : Nat) (stack : Array α)
  | enter (pc slot : Nat) (tail : Bool)
  | leave (result : α)
  | fail (why : Outcome)

def Move.packAt (ρ : Nat → Nat) : Move Value → Move Word
  | .go p s => .go (ρ p) (s.map pack)
  | .enter p j b => .enter (ρ p) j b
  | .leave x => .leave (pack x)
  | .fail e => .fail e

def emit (encode : Value → α) (p : Nat) (stack : Array α) : Outcome → Move α
  | .ok v => .go p (stack.push (encode v))
  | e => .fail e

def slow (p : Nat) (stack : Array Value) (op : Binary) (x y : Value) :=
  emit id p stack (op.eval x y)

def quick (op : Binary) (x y : Word) :=
  match op with
  | .prim f => fast f x y
  | _ => none

def optimized (p : Nat) (stack : Array Word) (op : Binary) (x y : Word) : Move Word :=
  match quick op x y with
  | some w => .go p (stack.push w)
  | none => emit pack p stack (op.eval (unpack x) (unpack y))

@[simp] private theorem small_roundtrip (i : Int64) : pack (.num i.toInt) = .small i := by
  have h : Fresh.WordMachine.fits i.toInt = true :=
    decide_eq_true ⟨Int64.le_toInt i,Int64.toInt_lt i⟩
  simp [pack,h]

private theorem fast_canonical {op x y w} (h : fast op x y = some w) :
    pack (unpack w) = w := by
  cases x <;> cases y <;> cases op <;> simp only [fast] at h <;> try contradiction
  all_goals first
    | cases h; rfl
    | unfold Fresh.WordMachine.checked at h
      split at h <;> try contradiction
      cases h; exact small_roundtrip _

theorem quick_exact {op x y w} (h : quick op (pack x) (pack y) = some w) :
    ∃ v, op.eval x y = .ok v ∧ w = pack v := by
  cases op with
  | prim f =>
    have e : fast f (pack x) (pack y) = some w := h
    exact ⟨unpack w,by simpa [roundtrip,Binary.eval] using fast_exact e,(fast_canonical e).symm⟩
  | _ => contradiction

theorem emit_eq (ρ : Nat → Nat) (p : Nat) (s : Array Value) (out : Outcome) :
    emit pack (ρ p) (s.map pack) out = (emit id p s out).packAt ρ := by
  cases out <;> simp [emit,Move.packAt]

theorem arithmetic (ρ : Nat → Nat) (p : Nat) (s : Array Value) (op : Binary) (x y : Value) :
    optimized (ρ p) (s.map pack) op (pack x) (pack y) = (slow p s op x y).packAt ρ := by
  unfold optimized slow
  cases h : quick op (pack x) (pack y) with
  | none => simp [roundtrip,emit_eq]
  | some w =>
    obtain ⟨v,e,rfl⟩ := quick_exact h
    simp [e,emit,Move.packAt]

inductive Command (α : Type) where
  | get (src : Source α)
  | pair (x y : Source α) (op : Binary)
  | binary (op : Binary)
  | unary (op : Unary)
  | invoke (slot : Nat) (tail : Bool)
  | jump (d : Nat)
  | test (d : Nat)
  | ret
  deriving DecidableEq

def packed : Source Value → Source Word
  | .literal v => .literal (pack v)
  | .cell i => .cell i
  | .local i => .local i

def Command.translate (ρ : Nat → Nat) : Command Value → Command Word
  | .get x => .get (packed x)
  | .pair x y op => .pair (packed x) (packed y) op
  | .binary op => .binary op
  | .unary op => .unary op
  | .invoke i tail => .invoke i tail
  | .jump d => .jump (ρ d)
  | .test d => .test (ρ d)
  | .ret => .ret

structure Backend (α : Type) where
  encode : Value → α
  decode : α → Value
  apply : Nat → Array α → Binary → α → α → Move α
  test : α → Option Bool

def plain : Backend Value :=
  ⟨id,id,slow,fun | .bit b => some b | _ => none⟩

def words : Backend Word :=
  ⟨pack,unpack,optimized,fun | .bit b => some b | _ => none⟩

/-- The two machines use different cell and stack representations.
Here p is the fall-through address, in the machine's own units. -/
def execute (b : Backend α) (cells s : Array α) (base p : Nat) : Command α → Move α
  | .get src =>
    match read cells s base src with
    | some x => .go p (s.push x)
    | _ => .fail .stuck
  | .pair x y op =>
    match pair cells s base x y (b.apply p s op) with
    | some (_,m) => m
    | _ => .fail .stuck
  | .binary op =>
    match s.back?, s.pop.back? with
    | some y, some x => b.apply p s.pop.pop op x y
    | _, _ => .fail .stuck
  | .unary op =>
    match s.back? with
    | some v => emit b.encode p s.pop (op.eval (b.decode v))
    | _ => .fail .stuck
  | .invoke slot tail => .enter p slot tail
  | .jump d => .go d s
  | .test d =>
    match s.back?.bind b.test with
    | some cond => .go (if cond then p else d) s.pop
    | none => .fail .stuck
  | .ret =>
    match s.back? with
    | some v => .leave v
    | none => .fail .stuck

theorem read_eq (cells s : Array Value) (base : Nat) (x : Source Value) :
    read (cells.map pack) (s.map pack) base (packed x) = (read cells s base x).map pack := by
  cases x <;> simp [packed,read]

private theorem test_eq (v : Value) : words.test (pack v) = plain.test v := by
  cases v <;> simp [plain,words,pack]
  rename_i n; cases h : Fresh.WordMachine.fits n <;> rfl

/-- No arithmetic agreement hypothesis: even overflow, failure, and
noncommutative operations are compared at their actual operands. -/
theorem execute_eq (ρ : Nat → Nat) (cells s : Array Value) (base p : Nat) (cmd : Command Value) :
    execute words (cells.map pack) (s.map pack) base (ρ p) (cmd.translate ρ) =
      (execute plain cells s base p cmd).packAt ρ := by
  cases cmd with
  | get x =>
    simp only [Command.translate,execute,read_eq]
    cases read cells s base x <;> simp [Move.packAt]
  | pair x y op =>
    simp only [Command.translate,execute,pair,after_eq,read_eq]
    cases read cells s base x with
    | none => rfl
    | some v =>
      simp [← Array.map_push,read_eq]
      cases read cells (s.push v) base y <;> simp [words,plain,arithmetic,Move.packAt]
  | binary op =>
    simp only [Command.translate,execute,Array.back?_map,← Array.map_pop]
    cases s.back? <;> cases s.pop.back? <;> simp [plain,words,-Array.map_pop,arithmetic,Move.packAt]
  | unary op =>
    simp only [Command.translate,execute,Array.back?_map,← Array.map_pop]
    cases s.back? <;> simp [plain,words,roundtrip,-Array.map_pop,emit_eq,Move.packAt]
  | test d =>
    simp only [Command.translate,execute,Array.back?_map]
    cases s.back? with
    | none => rfl
    | some x =>
      simp only [Option.map_some,Option.bind_some,test_eq]
      cases plain.test x with
      | none => rfl
      | some b => cases b <;> simp [Move.packAt]
  | ret => simp only [Command.translate,execute,Array.back?_map]; cases s.back? <;> rfl
  | jump | invoke => rfl

end Yulang.Jump.VM
