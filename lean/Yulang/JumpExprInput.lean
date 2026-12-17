import Yulang.JumpExprScript
import Yulang.JumpExprBuilder
import Yulang.JumpPrecision

/-!
# Reading the scalar input of Program::closed

The entry body and its detached initializers are module frames.
A positive Read there names a cell with a one-slot shift, since
zero is the argument. Capture uses a declaration-position lookup.
Other frames number immutable bindings from one, after the argument. Select is
represented by its ordered nested branches. Precision comes from the resolved
expressions and the weak cell constraints, before seeing any image.
-/
namespace Yulang.Jump.VM.Expr
open Fresh.Interval.UnionFlow (Value)

inductive Raw where
  | literal (v : Value)
  | read (slot : Nat)
  | capture (pos : Nat)
  | unary (op : Unary) (a : Raw)
  | binary (op : Binary) (a b : Raw)
  | branch (test yes no : Raw)
  | call (target : Nat) (arg : Raw)
  | ascribe (types : Typing.Mask) (a : Raw)

open Yulang.Jump.Precision (Ranks Network param output collect ByPaths)
open Fresh.Interval.UnionFlow.Precision (choose higher)

def select (r : Ranks) (x y : Nat) : Binary → Binary
  | .prim f =>
    if r.text x || r.text y then
      match f with
      | .add => .prim .append
      | .eq => .textEq
      | .less => .textLess
      | .greater => .textGreater
      | f => .prim f
    else .prim (choose (higher (r.number x) (r.number y)) f)
  | other => other

theorem numeric (r : Ranks) (x y : Nat) (f : Primitive) (pending : f.input = .int)
    (left : r.text x = false) (right : r.text y = false) :
    let domain := higher (r.number x) (r.number y)
    let op := select r x y (.prim f)
    Fresh.Interval.UnionFlow.Precision.rank (Typing.domain op) = domain ∧
      Fresh.Interval.UnionFlow.Precision.rank (Typing.range op) =
        (if f.output = .bool then 0 else
          higher (Fresh.Interval.UnionFlow.Precision.rank f.output) domain) := by
  simpa only [select,left,right,Bool.false_or,Bool.false_eq_true,↓reduceIte,Typing.domain,
    Typing.range] using Fresh.Interval.UnionFlow.Precision.choice f pending (r.number x) (r.number y)

structure Input where
  slots : Array (Option Nat)
  entry : Raw
  functions : List (List Raw × Raw)
  bindings : List Raw
  equal : List (Nat × Nat)
  flow : List (Nat × Nat)
  steps : Array Script.Step

private structure Layout where
  next : Nat
  graph : Network

private abbrev Build := StateT Layout Option

private def fresh : Build Nat := do
  let l ← get
  set {l with next := l.next+1}
  return l.next

private def update (f : Network → Network) : Build Unit :=
  modify fun l => {l with graph := f l.graph}

private def seed (i : Nat) (a : Fresh.Base) : Build Unit := do
  if a == .rat || a == .float || a == .str then
    update fun g => {g with seeds := (i,a)::g.seeds}

private def edge (i j : Nat) : Build Unit :=
  update fun g => {g with ordinary := (i,j)::g.ordinary}

private structure Scope where
  slots : Array (Option Nat)
  first : Nat
  owner : Nat
  locals : Array Nat

private structure Node where
  id : Nat
  term : Ranks → Term

private def capture (s : Scope) (i : Nat) : Build Node := do
  let dest ← fresh
  let target := s.first + i
  update fun g => {g with uses := (s.owner,target)::g.uses}
  edge (output target) dest
  return ⟨dest,fun _ => .cell i⟩

private def place (s : Scope) : Raw → Build Node
  | .literal v => do
    let j ← fresh
    seed j v.kind
    return ⟨j,fun _ => .literal v⟩
  | .read i => do
    if i > 0 && (s.owner == 0 || s.first ≤ s.owner) then
      capture s (i-1)
    else
      let some j := s.locals[i]? | failure
      return ⟨j,fun _ => .slot i⟩
  | .capture i => do
    let some j := s.slots[i]?.join | failure
    capture s j
  | .unary f a => do
    let x ← place s a
    let j ← fresh
    match f with
    | .display => seed j .str
    | .cast c => seed j (c.tag .int)
    | .stop => pure ()
    return ⟨j,fun r => .unary f (x.term r)⟩
  | .binary f a b => do
    let x ← place s a
    let y ← place s b
    let j ← fresh
    seed j (Typing.range f)
    if Typing.domain f == .int && Typing.range f != .bool then
      update fun g => {g with temporary := (x.id,j)::(y.id,j)::g.temporary}
    return ⟨j,fun r => .binary (select r x.id y.id f) (x.term r) (y.term r)⟩
  | .branch t a b => do
    let test ← place s t
    let x ← place s a
    let y ← place s b
    let j ← fresh
    edge x.id j
    edge y.id j
    return ⟨j,fun r => .branch (test.term r) (x.term r) (y.term r)⟩
  | .call i a => do
    let x ← place s a
    let j ← fresh
    edge (output i) j
    update fun g => {g with
      uses := (s.owner,i)::g.uses
      sites := ⟨s.owner,i,x.id,j⟩::g.sites}
    return ⟨j,fun r => .call i (x.term r)⟩
  | .ascribe m a => do
    let x ← place s a
    let j ← fresh
    for t in m do seed j t
    return ⟨j,fun r =>
      if m.contains .float then .unary (.cast ⟨true,false⟩) (x.term r)
      else if m.contains .rat then .unary (.cast ⟨false,true⟩) (x.term r)
      else x.term r⟩

private def chain (s : Scope) (body : Raw) : List Raw → Build (Ranks → Chain)
  | [] => do
    let x ← place s body
    edge x.id (output s.owner)
    return fun r => .result (x.term r)
  | a :: rest => do
    let x ← place s a
    let j ← fresh
    edge x.id j
    let k ← chain {s with locals := s.locals.push j} body rest
    return fun r => .bind (x.term r) (k r)

private def connect (first : Nat) (both : Bool) (pair : Nat × Nat) : Build Unit := do
  let a := first + pair.1
  let b := first + pair.2
  update fun g => {g with uses := (a,b)::(b,a)::g.uses}
  edge (output a) (output b)
  if both then edge (output b) (output a)

private def build (i : Input) (first : Nat) : Build (Ranks → Module) := do
  let scope (k : Nat) : Scope := ⟨i.slots,first,k,#[param k]⟩
  let main ← chain (scope 0) i.entry []
  let fs ← i.functions.zipIdx.mapM fun ((xs,body),k) => chain (scope (k+1)) body xs
  let vs ← i.bindings.zipIdx.mapM fun (e,k) => chain (scope (first+k)) e []
  i.equal.forM (connect first true)
  i.flow.forM (connect first false)
  return fun r =>
    ⟨(main r :: fs.map (· r)).toArray,(vs.map (· r)).toArray,i.steps⟩

def Input.plan (i : Input) : Option (Network × (Ranks → Module)) := do
  let first := i.functions.length + 1
  let (f,l) ← (build i first).run ⟨2*(first+i.bindings.length),{}⟩
  return (l.graph,f)

def Input.read (i : Input) : Option Module :=
  i.plan.map fun (g,code) => code (collect g)

/-- All choices solving the source precision constraints give exactly
the same module, including operators in never-executed branches. -/
theorem selection {i : Input} {m : Module} :
    i.read = some m ↔ ∃ g code r, i.plan = some (g,code) ∧ ByPaths g r ∧ code r = m := by
  rw [Input.read,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨g,f⟩,hit,rfl⟩
    exact ⟨g,f,_,hit,Precision.by_paths g,rfl⟩
  rintro ⟨g,f,r,hit,ok,rfl⟩
  exact ⟨(g,f),hit,congrArg f (Precision.determined (Precision.selected g) (Precision.selected_iff.mpr ok))⟩

local instance : DecidableEq Script.Step := by
  intro x y
  cases x <;> cases y
  case eval.eval a b => exact decidable_of_iff (a = b) (by simp)
  case jump.jump a b => exact decidable_of_iff (a = b) (by simp)
  case copy.copy a b c d => exact decidable_of_iff (a = c ∧ b = d) (by simp)
  case test.test a b c d => exact decidable_of_iff (a = c ∧ b = d) (by simp)
  all_goals exact isFalse (fun h => nomatch h)

def verify (i : Input) (p : Script.Program) :=
  match i.read with
  | none => false
  | some m => m.initializers.size == p.count &&
    decide (m.steps.toList = p.code.toList) && Builder.check m.defs p.rows

variable {i : Input} {p : Script.Program}

theorem present (h : verify i p = true) : i.read.isSome = true := by
  unfold verify at h
  split at h
  · contradiction
  simp [‹i.read = some _›]

def moduleOf (h : verify i p = true) := i.read.get (present h)

theorem verified (h : verify i p = true) :
    i.read = some (moduleOf h) ∧
    check (moduleOf h).defs p.rows = true ∧ (moduleOf h).program p.rows = p := by
  have hit : i.read = some (moduleOf h) := (Option.some_get (present h)).symm
  simp only [verify,hit,Builder.check_eq,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  refine ⟨hit,h.2,?_⟩
  have eq := congrArg List.toArray h.1.2
  simp only [Array.toArray_toList] at eq
  rw [Module.program,h.1.1,eq]

theorem certified (h : verify i p = true) (safe : Script.check p = true) :
    Script.check ((moduleOf h).program p.rows) = true := by
  rw [(verified h).2.2]
  exact safe

end Yulang.Jump.VM.Expr
