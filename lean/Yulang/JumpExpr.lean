import Yulang.JumpContract

/-!
# Resolved scalar expressions and absolute-address compilation

The source semantics has neither a program counter nor a call-site
table. Calls name a function and pass a scalar. At positive depth, a
subcall consumes one unit, including a tail call. Its siblings retain
the original depth. The budget below counts *additional* activations.

A resolved expression uses ordered immutable locals, including the argument at zero, and
module cells. Numeric precision decisions belong to resolution.
-/

namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value Outcome)
open Replay (File lookup resolve)

inductive Term where
  | literal (v : Value)
  | slot (index : Nat)
  | cell (i : Nat)
  | unary (op : Unary) (x : Term)
  | binary (op : Binary) (a b : Term)
  | branch (test yes no : Term)
  | call (target : Nat) (x : Term)

/-- All local definitions are evaluated, including unused ones. -/
inductive Chain where
  | result (e : Term)
  | bind (rhs : Term) (rest : Chain)

abbrev Defs := Array Chain
abbrev Calls := Nat → Value → Outcome

def eval (cells locals : Array Value) (calls : Calls) : Term → Outcome
  | .literal v => .ok v
  | .slot i => (locals[i]?.map Outcome.ok).getD .stuck
  | .cell i => (cells[i]?.map Outcome.ok).getD .stuck
  | .unary op a => (eval cells locals calls a).bind op.eval
  | .binary op a b => (eval cells locals calls a).bind fun x =>
      (eval cells locals calls b).bind (op.eval x)
  | .branch test yes no => (eval cells locals calls test).bind fun
    | .bit true => eval cells locals calls yes
    | .bit false => eval cells locals calls no
    | _ => .stuck
  | .call target a => (eval cells locals calls a).bind (calls target)

def Term.scoped (size : Nat) : Term → Bool
  | .slot i => decide (i < size)
  | .literal _ | .cell _ => true
  | .call _ e | .unary _ e => e.scoped size
  | .binary _ a b => a.scoped size && b.scoped size
  | .branch t a b => t.scoped size && a.scoped size && b.scoped size

def Chain.scoped : Chain → Nat → Bool
  | .result e, n => e.scoped n
  | .bind rhs rest, n => rhs.scoped n && rest.scoped (n+1)

def Chain.evalAll (cells : Array Value) (calls : Calls) : Chain → Array Value → Outcome
  | .result e, vs => eval cells vs calls e
  | .bind rhs rest, vs =>
    (eval cells vs calls rhs).bind fun x => rest.evalAll cells calls (vs.push x)

def run (defs : Defs) (cells : Array Value) : Nat → Calls
  | 0 => fun _ _ => .timeout
  | n+1 => fun i arg =>
    match defs[i]? with
    | none => .stuck
    | some e => e.evalAll cells (run defs cells n) #[arg]

/-- Code positions and dense call slots advance independently. Both
arms contribute slots, including the arm skipped at run time. -/
structure Block where
  ops : List Instr
  targets : List Nat

def Block.stop (b : Block) (pc : Nat) := pc + b.ops.length
def Block.next (b : Block) (slot : Nat) := slot + b.targets.length
def Block.seq (a b : Block) := Block.mk (a.ops ++ b.ops) (a.targets ++ b.targets)

def op (x : Instr) : Block := ⟨[x],[]⟩
def call (slot target : Nat) : Block := ⟨[.invoke slot],[target]⟩

def compile : Term → Nat → Nat → Block
  | .literal v, _, _ => op (.get (.literal v))
  | .slot i, _, _ => op (.get (.local i))
  | .cell i, _, _ => op (.get (.cell i))
  | .unary f x, p, j => (compile x p j).seq (op (.unary f))
  | .binary f x y, p, j =>
    let a := compile x p j
    let b := compile y (a.stop p) (a.next j)
    a.seq (b.seq (op (.binary f)))
  | .call t x, p, j =>
    let a := compile x p j
    a.seq (call (a.next j) t)
  | .branch test yes no, p, j =>
    let a := compile test p j
    let y := a.stop p + 1
    let b := compile yes y (a.next j)
    let n := b.stop y + 1
    let c := compile no n (b.next (a.next j))
    a.seq ((op (.test n)).seq (b.seq ((op (.jump (c.stop n))).seq c)))

def Chain.compileAt : Chain → Nat → Nat → Block
  | .result e, p, j => (compile e p j).seq (op .ret)
  | .bind rhs rest, p, j =>
    let a := compile rhs p j
    a.seq (rest.compileAt (a.stop p) (a.next j))

def body (e : Chain) := e.compileAt 0 0

/-! ## Check the original instructions and each active entry -/

local instance : DecidableEq Instr := by
  intro a b
  exact decidable_of_iff (a.single (fun _ => false) = b.single (fun _ => false)) (by
    cases a <;> cases b <;> simp [Instr.single])

def entry (b : Block) (e : Replay.Entry) :=
  decide ((e.calls.toList.map (· / 6)) = b.targets)

def row (b : Block) (r : Replay.Row) :=
  decide (r.raw.toList = b.ops) && r.entries.toList.all fun e =>
    match e with | none => true | some active => entry b active

def checkWith (compiler : Chain → Block) (defs : Defs) (rs : File) :=
  defs.size == rs.size && (List.range rs.size).all fun i =>
    match defs[i]?,rs[i]? with
    | some e, some r => e.scoped 1 && row (compiler e) r
    | _,_ => false

def check := checkWith body

/-- A block can be used at any instruction and call-slot offset.
The image table may use SWITCH or a direct address. Every successful
resolution must name the source function and an active entry. -/
def Fits (rs : File) (id pc slot : Nat) (b : Block) : Prop :=
  (∀ k x, b.ops[k]? = some x → ((Replay.source rs #[]).body id)[pc+k]? = some x) ∧
  (∀ k t, b.targets[k]? = some t → ∀ a d, resolve rs id (slot+k) a = some d →
    d/6 = t ∧ ∃ e, lookup rs d = some e)

variable {defs : Defs} {rs : File} {id pc slot : Nat} {a b : Block}

theorem Fits.split (h : Fits rs id pc slot (a.seq b)) :
    Fits rs id pc slot a ∧ Fits rs id (a.stop pc) (a.next slot) b := by
  constructor
  · constructor
    · intro k x hit
      exact h.1 k x (by simpa [Block.seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose] using hit)
    · intro k t hit
      exact h.2 k t (by simpa [Block.seq,List.getElem?_append_left (List.getElem?_eq_some_iff.mp hit).choose] using hit)
  · constructor
    · intro k x hit
      simpa [Block.stop,Nat.add_assoc] using h.1 (a.ops.length+k) x (by
        simp [Block.seq,List.getElem?_append_right,hit])
    · intro k t hit
      simpa [Block.next,Nat.add_assoc] using h.2 (a.targets.length+k) t (by
        simp [Block.seq,List.getElem?_append_right,hit])

theorem Fits.first {i : Instr} (h : Fits rs id pc slot (op i)) (cells : Array Value) :
    ((Replay.source rs cells).body id)[pc]? = some i := h.1 0 _ rfl

theorem address_body (i : Nat) (a : Fresh.Base) : Replay.address i a / 6 = i := by
  cases a <;> simp [Replay.address,Replay.tag] <;> omega

theorem linked (ok : check defs rs = true) {e} (live : lookup rs id = some e) :
    ∃ x, defs[id/6]? = some x ∧ x.scoped 1 = true ∧ Fits rs id 0 0 (body x) := by
  obtain ⟨r,found,active⟩ := Option.bind_eq_some_iff.mp live
  obtain ⟨x,hit⟩ : ∃ x, defs[id/6]? = some x := by
    have sz := beq_iff_eq.mp (Bool.and_eq_true_iff.mp ok).1
    exact ⟨_,Array.getElem?_eq_getElem (by rw [sz]; exact (Array.getElem?_eq_some_iff.mp found).choose)⟩
  have test := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _ <|
    List.mem_range.mpr (Array.getElem?_eq_some_iff.mp found).choose
  simp only [found,hit,row,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨scopedOK,test⟩ := test
  refine ⟨x,hit,scopedOK,?_,?_⟩
  · intro k i h
    simpa [Replay.source,found] using show r.raw.toList[k]? = some i by rw [test.1,h]
  intro k t h a d dest
  have mem : some e ∈ r.entries.toList := by
    cases rowEq : r.entries[id%6]? with
    | none => simp [rowEq] at active
    | some w =>
      have : w = some e := by simpa [rowEq] using active
      subst w
      simpa using Array.mem_of_getElem? rowEq
  have same : entry (body x) e = true := List.all_eq_true.mp test.2 _ mem
  have known : (e.calls.toList.map (· / 6))[k]? = some t := by
    rw [of_decide_eq_true same,h]
  simp only [resolve,live,Nat.zero_add,Option.bind_eq_bind,Option.bind_some] at dest
  obtain ⟨j,idx,rest⟩ := Option.bind_eq_some_iff.mp dest
  simp [idx] at known
  split at rest <;> obtain ⟨_,active,eq⟩ := Option.bind_eq_some_iff.mp rest <;>
    cases eq <;> exact ⟨by simpa only [address_body] using known,_,active⟩

end Yulang.Jump.VM.Expr
