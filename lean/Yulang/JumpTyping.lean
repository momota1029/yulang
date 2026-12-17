import Yulang.JumpReplay

/-!
# Checking stack types at original instruction boundaries

Types are sets of concrete scalar representation tags. Substitution
of a more precise tag set is inclusion. Numeric widening occurs only
in primitive domains and explicit Cast. Stack types are top first.
The checker has two parts. A forward scan proposes types using joins.
A separate local check validates the entry and every marked instruction,
including all edges, both arms of tests and every possible call target.
Only acceptance of the local checks is used in the soundness proof.
-/

namespace Yulang.Jump.VM.Typing
open Fresh (Base)
open Fresh.Interval.UnionFlow (Value Outcome)
open Replay (File Entry lookup resolve address atoms)

abbrev Mask := List Base
abbrev Stack := List Mask
abbrev Table := Array (Option Stack)
abbrev Edges := List (Nat × Stack)

structure Env where
  file : File
  cells : Array Mask
  roots : List Nat

structure Proc where
  row : Nat
  input : Base
  result : Mask

def Proc.id (p : Proc) := address p.row p.input

def Proc.body (p : Proc) (δ : Env) : Body :=
  (Replay.source δ.file #[]).body p.id

def sub (small large : Mask) : Bool := small.all large.contains

def fits : Stack → Stack → Bool
  | [], [] => true
  | x::xs, y::ys => sub x y && fits xs ys
  | _, _ => false

def accepts (t : Table) (i : Nat) (s : Stack) :=
  match t[i]? with
  | some (some expected) => fits s expected
  | _ => false

def slot (i : Nat) : Stack → Option Mask
  | [] => none
  | m :: ms => if i = ms.length then some m else slot i ms

def access (δ : Env) (s : Stack) : Source Value → Option Mask
  | .cell i => δ.cells[i]?
  | .local i => slot i s
  | .literal v => some [v.kind]

def domain : Binary → Base
  | .prim op => op.input
  | _ => .str

def range : Binary → Base
  | .prim op => op.output
  | _ => .bool

def need (m : Mask) (a : Base) := m.all (fun k => k.below a)

/-- The destination must be the entry for the *actual* input tag,
including when the compiler selected a direct address. -/
def callee (δ : Env) (p : Proc) (j : Nat) (a : Base) : Option Entry := do
  let d ← resolve δ.file p.id j a
  if δ.roots.contains (d/6) && d == address (d/6) a then
    lookup δ.file d
  else none

def callable (δ : Env) (p : Proc) (j : Nat) (m : Mask) :=
  m.all fun a => (callee δ p j a).isSome

def results (δ : Env) (p : Proc) (j : Nat) (m : Mask) : Mask :=
  m.flatMap fun a => ((callee δ p j a).map Entry.results).getD []

def send (ok : Bool) (edges : Edges) := if ok then some edges else none

def transfer (δ : Env) (p : Proc) (i : Nat) : Command Value → Stack → Option Edges
  | .get src, s => (access δ s src).map fun m => [(i+1,m::s)]
  | .binary op, y::x::s =>
    send (need x (domain op) && need y (domain op)) [(i+1,[range op]::s)]
  | .unary (.cast c), x::s => some [(i+1,x.map c.tag::s)]
  | .unary .display, _::s => some [(i+1,[.str]::s)]
  | .unary .stop, x::_ => send (sub x [.str]) []
  | .test d, x::s => send (sub x [.bool]) [(i+1,s),(d,s)]
  | .jump d, s => some [(d,s)]
  | .ret, x::_ => send (sub x p.result) []
  | .invoke j true, x::_ =>
    send (callable δ p j x && sub (results δ p j x) p.result) []
  | .invoke j false, x::s =>
    send (callable δ p j x) [(i+1,results δ p j x::s)]
  | _, _ => none

def successors (δ : Env) (p : Proc) (i : Nat) (s : Stack) :=
  transfer δ p i ((p.body δ).raw i) s

/-- Independently checkable candidate. A bad join (including unequal
heights) is harmless because the checker rechecks every inclusion. -/
def merge (s : Stack) (prior : Option Stack) : Option Stack :=
  match prior with
  | none => some s
  | some old => some (List.zipWith (fun x y => atoms.filter fun a => x.contains a || y.contains a) old s)

def propose (δ : Env) (p : Proc) : Table :=
  let n := (p.body δ).size
  let start := (Array.replicate n none).setIfInBounds 0 (some [[p.input]])
  (List.range n).foldl (fun t i =>
    match (t[i]?).join.bind (successors δ p i) with
    | none => t
    | some edges => edges.foldl (fun u e => u.modify e.1 (merge e.2)) t) start

def localCheck (δ : Env) (p : Proc) (t : Table) (i : Nat) : Bool :=
  match (t[i]?).join with
  | none => true
  | some s =>
    match successors δ p i s with
    | none => false
    | some edges => edges.all fun e => accepts t e.1 e.2

def validate (δ : Env) (p : Proc) (t : Table) : Bool :=
  t.size == (p.body δ).size && accepts t 0 [[p.input]] &&
    (List.range t.size).all (localCheck δ p t)

def check (δ : Env) : Bool :=
  δ.roots.all fun i => atoms.all fun a =>
    match lookup δ.file (address i a) with
    | none => true
    | some e =>
      let p : Proc := ⟨i,a,e.results⟩
      validate δ p (propose δ p)

/-! ## Eliminating the executable checks -/

variable {δ : Env} {p : Proc} {i j : Nat} {m : Mask} {a : Base}

theorem sub_mem {n : Mask} (h : sub m n = true) (mem : a ∈ m) : a ∈ n :=
  List.contains_iff_mem.mp (List.all_eq_true.mp h a mem)

theorem selected (h : callable δ p j m = true) (mem : a ∈ m) :
    ∃ b e, b ∈ δ.roots ∧ resolve δ.file p.id j a = some (address b a) ∧
      lookup δ.file (address b a) = some e ∧
      ∀ k ∈ e.results, k ∈ results δ p j m := by
  obtain ⟨e,he⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp h a mem)
  have included : ∀ k ∈ e.results, k ∈ results δ p j m := by
    intro k hk
    exact List.mem_flatMap.mpr ⟨a,mem,by simpa [he] using hk⟩
  unfold callee at he
  obtain ⟨d,eq,hd⟩ := Option.bind_eq_some_iff.mp he
  split at hd
  · rename_i valid
    simp only [Bool.and_eq_true,List.contains_iff_mem,beq_iff_eq] at valid
    exact ⟨d/6,e,valid.1,eq.trans (congrArg some valid.2),
      by rw [← valid.2]; exact hd,included⟩
  contradiction

def Enabled (δ : Env) (p : Proc) : Prop :=
  p.row ∈ δ.roots ∧ ∃ e, lookup δ.file p.id = some e ∧ p.result = e.results

theorem validated (ok : check δ = true) (live : Enabled δ p) :
    validate δ p (propose δ p) = true := by
  obtain ⟨i,a,r⟩ := p
  obtain ⟨root,e,hit,rfl⟩ := live
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok i root) a (Replay.exhaustive a)
  change lookup δ.file (address i a) = some e at hit
  rw [hit] at h
  exact h

def Marked (δ : Env) (p : Proc) (i : Nat) (s : Stack) : Prop :=
  (propose δ p)[i]? = some (some s)

theorem valid_at {s} (ok : check δ = true) (live : Enabled δ p) (h : Marked δ p i s) :
    i < (p.body δ).size ∧ ∃ edges, successors δ p i s = some edges ∧
      ∀ j u, (j,u) ∈ edges → accepts (propose δ p) j u = true := by
  have valid := validated ok live
  simp only [validate,Bool.and_eq_true,beq_iff_eq] at valid
  have lt := (Array.getElem?_eq_some_iff.mp h).choose
  have row := List.all_eq_true.mp valid.2 i (List.mem_range.mpr lt)
  refine ⟨by rwa [←valid.1.1],?_⟩
  unfold Marked at h
  simp only [localCheck,h,Option.join_some] at row
  cases e : successors δ p i s with
  | none => simp [e] at row
  | some edges =>
    rw [e] at row
    exact ⟨_,rfl,fun j u mem => List.all_eq_true.mp row (j,u) mem⟩

end Yulang.Jump.VM.Typing
