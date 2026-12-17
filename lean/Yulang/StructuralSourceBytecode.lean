import Yulang.StructuralSourceCertified
import Yulang.WindowByteAssurance

/-!
# Strict interfaces and the measured postorder instruction array

The checker compares data, including every address and literal payload.
Its input has no proof of well-formedness and does not carry a syntax tree.
After checking, the array itself supplies the executable entry address.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading

open Call (Op)
open ArrowPackets
open ArrowPackets.Windows.Image (Word)
open ArrowPackets.Windows
open DictionaryParameters (Assignment)

local instance : DecidableEq Word := by
  intro x y
  cases x <;> cases y
  case unit.unit => exact isTrue rfl
  case int.int a b => exact decidable_of_iff (a = b) ⟨congrArg Word.int,Word.int.inj⟩
  case str.str a b => exact decidable_of_iff (a = b) ⟨congrArg Word.str,Word.str.inj⟩
  case bool.bool a b => exact decidable_of_iff (a = b) ⟨congrArg Word.bool,Word.bool.inj⟩
  case rat.rat a b => exact decidable_of_iff (a = b) ⟨congrArg Word.rat,Word.rat.inj⟩
  case float.float a b => exact decidable_of_iff (a = b) ⟨congrArg Word.float,Word.float.inj⟩
  all_goals exact isFalse (fun h => nomatch h)

inductive Instruction where
  | var (i : Nat)
  | lit (a : Word)
  | request (key : Op) (arg : Nat)
  | branch (guard yes no : Nat)
  deriving DecidableEq

variable {n : Nat}

def Instruction.encode (n : Nat) : Instruction → Byte.Op n Op Word Nat
  | .lit a => .lit a
  | .var i => .var i
  | .branch c x y => .branch c x y
  | .request k x => .request k x

private theorem injective (n : Nat) : Function.Injective (Instruction.encode n) := by
  intro x y
  cases x <;> cases y <;> simp [Instruction.encode]

/-- Keep row dimension out of the wire format. Child addresses refer to
the final cells of the corresponding postorder subexpressions. -/
def post : Expr Word → Array Instruction → Array Instruction
  | .lit a, xs => xs.push (.lit a)
  | .var i, xs => xs.push (.var i)
  | .ask k x, xs =>
    let args := post x xs
    args.push (.request k (args.size-1))
  | .branch c x y, xs =>
    let cs := post c xs
    let ys := post x cs
    let ns := post y ys
    ns.push (.branch (cs.size-1) (ys.size-1) (ns.size-1))

theorem post_eq (n : Nat) (e : Expr Word) (xs : Array Instruction) :
    (post e xs).map (Instruction.encode n) =
      Byte.emit e.term (xs.map (Instruction.encode n)) := by
  induction e generalizing xs with
  | lit | var => simp only [post,Expr.term,Byte.emit,Array.map_push,Instruction.encode]
  | ask k x ih =>
    simp only [post,Expr.term,Byte.emit,Array.map_push,Instruction.encode,← ih,Array.size_map]
  | branch c x y hc hx hy =>
    simp only [post,Expr.term,Byte.emit,Array.map_push,Instruction.encode,← hc,← hx,← hy,Array.size_map]

variable (r : Reading) (ops : List Instruction)

def cells (n : Nat) := ops.toArray.map (Instruction.encode n)

def checkCode := decide (ops = (post r.body #[]).toList)

/-- Exact equality of the arrays rules out trailing or unreachable cells,
operands in the wrong order, and same-tag literal substitutions. -/
theorem checkCode_iff (n : Nat) :
    r.checkCode ops ↔ cells ops n = (Byte.compile r.body.term).cells := by
  have e := post_eq n r.body #[]
  simp only [Array.map_empty] at e
  simp only [checkCode,decide_eq_true_eq,cells,Byte.compile,← e]
  constructor
  · intro h; rw [h,Array.toArray_toList]
  · intro h
    have h := congrArg Array.toList h
    simp only [Array.toList_map] at h
    exact (List.map_inj_right (f := Instruction.encode n) (fun _ _ h => injective n h)).mp h

variable (ok : r.checkCode ops)

/-- Construct a bounded runtime address using the supplied instructions
alone. The reading is used only to justify indexing at runtime. -/
def address (n : Nat) (ok : r.checkCode ops) : Byte.Addr n Op Word :=
  let same := (r.checkCode_iff ops n).mp ok
  ⟨cells ops n, (cells ops n).size-1,
    by rw [same]; exact (Byte.compile r.body.term).valid,
    by rw [same]; exact (Byte.compile r.body.term).bound⟩

include ok

theorem compiled (n : Nat) :
    r.address ops n ok = Byte.compile r.body.term := by
  have same := (r.checkCode_iff ops n).mp ok
  simp only [address,same,Byte.compile]

theorem recovered (n : Nat) :
    extract (r.address ops n ok).read = some r.body := by
  rw [r.compiled ops ok,Byte.read_compile,extracted]

theorem unique (s : Reading) (ok' : s.checkCode ops) : r.body = s.body := by
  have h := r.recovered ops ok 0
  rw [show r.address ops 0 ok = s.address ops 0 ok' by rfl,s.recovered ops ok'] at h
  exact (Option.some.inj h).symm

def program (n : Nat) (ok : r.checkCode ops) : Byte.PC n Op Word :=
  ⟨#[r.address ops n ok],0,by simp⟩

theorem program_eq (n : Nat) :
    r.program ops n ok = Byte.build (r.expression n).body := by
  unfold program
  rw [r.compiled ops ok n]
  rfl

def runtime (n : Nat) : Bytecode.Runtime n Op := Bytecode.assemble (Image.prepare #[])

/-- The measured program is the only entry. No helpers, library or
dictionary jobs are preinstalled for this source fragment. -/
def launch (ok : r.checkCode ops) (env : Certified.Env n Op) : Bytecode.State n Op :=
  ⟨.code (r.program ops n ok) (Bytecode.inputs env),[]⟩

theorem launch_eq (σ : Assignment n Op Symbols) (env : Certified.Env n Op)
    (left right : Clients n) :
    let code := Bytecode.lower (declarations n).dictionaries
      (Certified.emit (declarations n) (r.expression n) left right)
    Bytecode.run (declarations n) code σ env = some (r.launch ops ok env) := by
  unfold launch
  rw [r.program_eq ops ok]
  rfl

theorem observations (σ : Assignment n Op Symbols) (env : Certified.Env n Op)
    (log : Transcript n Op Word) (z : ArrowPackets.Head n Op Word) :
    Bytecode.Dialogue (runtime n) log (r.launch ops ok env) z ↔
    ∃ x, Certified.referenceRun (declarations n) (r.context n) (r.expression n) σ env = some x ∧
      Reference (machine n) log x z := by
  have obs := Bytecode.observations (declarations n) (r.context n)
    (r.expression n) σ [] [] env log z
  dsimp only at obs
  simp only [r.launch_eq ops ok σ env [] [],Option.some.injEq,exists_eq_left'] at obs
  exact obs

theorem sound (left right : Clients n) (cut : Nat) (units : List Nat)
    (checked : check r.trial) (caps : maximal r.trial units) :
    ∃ I, r.infer left right cut = some I ∧ r.Published units I ∧
      (Bytecode.lower (dictionaries n) I.code).body = r.program ops n ok ∧
      ∀ (τ : Parameters n) ws, r.Fits τ ws → ∀ c : Computation n,
        Public c.1 → claims r.trial τ c → ∀ depth,
          Bytecode.Prefix (runtime n) (api (machine n) (bare r.scope) τ)
            depth c (r.launch ops ok (inputs ws)) := by
  obtain ⟨I,built,published⟩ := r.certified left right cut units checked caps
  have emitted := Certified.planned (declarations n) (r.context n) (r.expression n) left right built
  refine ⟨I,built,published,?_,?_⟩
  · rw [emitted,r.program_eq ops ok]
    rfl
  · intro τ ws fit c pub claimed depth
    have member := ((published.instances τ c pub).mp claimed).2
    have safe := Bytecode.sound depth valid built member (r.environment τ ws fit)
    dsimp only at safe
    rw [emitted,r.launch_eq ops ok] at safe
    obtain ⟨_,eq,prefixOK⟩ := safe
    cases Option.some.inj eq
    exact prefixOK

/-- A direct computation on the checked instruction array observes the
same pulse, including the continuation carried by a pending request. -/
theorem drive_eq (n : Nat) (ws : List Word) (extra : Nat) :
    some (Bytecode.drive (runtime n) extra (r.launch ops ok (inputs ws))).tree =
      r.observe ws extra n := by
  rw [Bytecode.drive_eq,runtime,Bytecode.assemble_eq]
  have h := Bytecode.run_eq (Δ := declarations n) (σ := r.valuation (zero n))
    (env := inputs ws) (Certified.emit (declarations n) (r.expression n) [] [])
  rw [r.launch_eq ops ok,Option.map_some] at h
  dsimp only [observe]
  rw [← h]
  rfl

omit ok

/-! Inverse extraction. Pop only adjacent, finished subexpressions,
and check the actual operands against the corresponding root addresses.
Even a legal backward jump to a non-root cell is rejected. -/
private abbrev Pending := List (Nat × Expr Word)

private def reduce : Option Pending → Instruction × Nat → Option Pending
  | some s, (.var i,k) => some ((k,.var i)::s)
  | some s, (.lit a,k) => some ((k,.lit a)::s)
  | some ((i,x)::s), (.request key a,k) =>
    if i = a then some ((k,.ask key x)::s) else none
  | some ((i,x)::(j,y)::(l,z)::s), (.branch a b c,k) =>
    if l = a ∧ j = b ∧ i = c then some ((k,.branch z y x)::s) else none
  | _, _ => none

private def scanCode (xs : Array Instruction) :=
  xs.toList.zipIdx.foldl reduce (some [])

private theorem scan_push (xs : Array Instruction) (op : Instruction) :
    scanCode (xs.push op) = reduce (scanCode xs) (op,xs.size) := by
  simp [scanCode,List.zipIdx_append]

private theorem scan_post (xs : Array Instruction) (e : Expr Word) :
    scanCode (post e xs) =
      (scanCode xs).map (fun s => (((post e xs).size-1,e)::s)) := by
  induction e generalizing xs with
  | lit | var =>
    rw [post,scan_push]
    cases scanCode xs <;> simp [reduce]
  | ask k x ih =>
    rw [post,scan_push,ih]
    cases scanCode xs <;> simp [reduce]
  | branch c x y hc hx hy =>
    rw [post,scan_push,hy,hx,hc]
    cases scanCode xs <;> simp [reduce]

/-- A successfully read prefix consists of exactly the completed
subtrees on the stack, oldest first in the instruction array. -/
private inductive Printed : Array Instruction → Pending → Prop
  | empty : Printed #[] []
  | push {xs s} (h : Printed xs s) (e : Expr Word) :
    Printed (post e xs) (((post e xs).size-1,e)::s)

private theorem advance {xs : Array Instruction} {s t : Pending} (h : Printed xs s)
    (op : Instruction) (next : reduce (some s) (op,xs.size) = some t) : Printed (xs.push op) t := by
  cases op with
  | lit a => cases next; simpa [post] using h.push (.lit a)
  | var i => cases next; simpa [post] using h.push (.var i)
  | request k i =>
    cases h with
    | empty => contradiction
    | push h e =>
      simp only [reduce] at next
      split at next
      · subst i; cases next; simpa [post] using h.push (.ask k e)
      · contradiction
  | branch a b c =>
    cases h with
    | empty => contradiction
    | push h no =>
      cases h with
      | empty => contradiction
      | push h yes =>
        cases h with
        | empty => contradiction
        | push h guard =>
          simp only [reduce] at next
          split at next
          · rename_i matchAll
            rcases matchAll with ⟨rfl,rfl,rfl⟩
            cases next
            simpa [post] using h.push (.branch guard yes no)
          · contradiction

private theorem printed {xs : Array Instruction} {s : Pending} (h : scanCode xs = some s) :
    Printed xs s := by
  induction xs using Byte.push_induction generalizing s with
  | init => cases h; exact .empty
  | next xs op ih =>
    rw [scan_push] at h
    cases e : scanCode xs with
    | none => rw [e] at h; contradiction
    | some t => rw [e] at h; exact advance (ih e) op h

/-- The decoder has no reading, type, or source graph argument. -/
def decode : Option (Expr Word) :=
  match scanCode ops.toArray with
  | some [(_,e)] => some e
  | _ => none

private theorem complete {xs : Array Instruction} {i : Nat} {e : Expr Word}
    (done : Printed xs [(i,e)]) : xs = post e #[] := by
  cases done with
  | push previous _ => cases previous; rfl

theorem decode_iff : decode ops = some r.body ↔ r.checkCode ops := by
  rw [checkCode,decide_eq_true_eq]
  constructor
  · intro h
    unfold decode at h
    split at h
    · rename_i e
      cases h
      exact congrArg Array.toList (complete (printed e))
    · contradiction
  · intro h
    rw [h,decode,Array.toArray_toList,scan_post]
    rfl

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay.Reading
