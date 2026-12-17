import Yulang.JumpContract

/-!
# Scalar scripts: deriving types for the store at every step

A cell starts with a physical false but no initialized type. Joining
paths retains a type only for cells written on both paths. Calls may
read only those cells. A successful Eval or Set installs a type at the
destination. The local checks inspect all incoming edges, including
loop back edges. They do not rely on convergence of the proposal.
-/

namespace Yulang.Jump.VM.Script
open Fresh (Base)
open Fresh.Interval.UnionFlow (Value)
open Replay (File Entry lookup address atoms)
open Typing (Mask Env)

inductive Step where
  | eval (i : Nat)
  | copy (to fromSlot : Nat)
  | test (i target : Nat)
  | jump (target : Nat)

structure Program where
  rows : File
  count : Nat
  code : Array Step

def Program.first (p : Program) := p.rows.size - p.count

def Program.entry (p : Program) (i : Nat) := lookup p.rows (address (p.first + i) .bool)

abbrev Types := Array (Option Mask)
abbrev Chart := Array (Option Types)

def Program.blank (p : Program) : Types := Array.replicate p.count none

def Types.read (s : Types) (i : Nat) := s[i]?.join

def Types.write (s : Types) (i : Nat) (m : Mask) := s.setIfInBounds i (some m)

/-- Every capture from a checked body needs an initialized slot.
The coverage test is conservative even on unreachable instructions. -/
def available (p : Program) (s : Types) (j : Nat) : Bool :=
  match p.rows[j]? with
  | none => false
  | some r => r.raw.toList.all fun op =>
    match op with
    | .get (.cell i) => (s.read i).isSome
    | _ => true

def scope (p : Program) (s : Types) (i : Nat) : Env :=
  ⟨p.rows,s.map (fun m => m.getD atoms),(p.first+i) :: List.range p.first⟩

def evalCheck (p : Program) (s : Types) (i : Nat) : Bool :=
  let env := scope p s i
  env.roots.all (available p s) && Typing.check env

def included (s t : Types) : Bool :=
  s.size == t.size && (List.range t.size).all fun j =>
    match t.read j with
    | none => true
    | some dst =>
      match s.read j with
      | none => false
      | some src => Typing.sub src dst

def edge (chart : Chart) (pc : Nat) (s : Types) : Bool :=
  match chart[pc]?.join with
  | none => false
  | some t => included s t

def valid (p : Program) (chart : Chart) (pc : Nat) (s : Types) : Bool :=
  match p.code[pc]? with
  | none => pc == p.code.size
  | some (.eval i) =>
    match p.entry i with
    | none => false
    | some e => decide (i < s.size) && evalCheck p s i &&
      edge chart (pc+1) (s.write i e.results)
  | some (.copy to src) =>
    match s.read src, p.entry to with
    | some m, some e => decide (to < s.size) && Typing.sub m e.results &&
      edge chart (pc+1) (s.write to m)
    | _, _ => false
  | some (.test i d) =>
    match s.read i with
    | none => false
    | some m => Typing.sub m [.bool] && edge chart (pc+1) s && edge chart d s
  | some (.jump d) => edge chart d s

def validate (p : Program) (chart : Chart) : Bool :=
  decide (p.count ≤ p.rows.size) && chart.size == p.code.size+1 && edge chart 0 p.blank &&
    (List.range chart.size).all fun i =>
      match chart[i]?.join with
      | none => true
      | some s => valid p chart i s

/-! ## Computing a candidate chart -/

def merge (s t : Types) : Types :=
  s.zipWith (fun x y =>
    match x,y with
    | some a,some b => some (atoms.filter fun k => a.contains k || b.contains k)
    | _,_ => none) t

def add (c : Chart) (pc : Nat) (s : Types) : Chart :=
  c.modify pc fun t => some (match t with | none => s | some old => merge old s)

def visit (p : Program) (c : Chart) (pc : Nat) : Chart :=
  match c[pc]?.join, p.code[pc]? with
  | some s, some (.eval i) =>
    match p.entry i with
    | some e => add c (pc+1) (s.write i e.results)
    | _ => c
  | some s, some (.copy to src) =>
    match s.read src with
    | some m => add c (pc+1) (s.write to m)
    | _ => c
  | some s, some (.test _ d) => add (add c (pc+1) s) d s
  | some s, some (.jump d) => add c d s
  | _, _ => c

def sweep (p : Program) : Nat → Chart → Chart
  | 0,c => c
  | n+1,c =>
    let d := (List.range p.code.size).foldl (visit p) c
    if c == d then d else sweep p n d

/-- Bounded iteration is only a search heuristic. A missed fixpoint
can cause conservative rejection. No evidence of convergence is used. -/
def infer (p : Program) : Chart :=
  let c := (Array.replicate (p.code.size+1) none).setIfInBounds 0 (some p.blank)
  sweep p (2 + 6*p.count*p.code.size) c

def check (p : Program) : Bool := Replay.check p.rows && validate p (infer p)

/-! ## Store interpretation -/

structure Typed (s : Types) (xs : Array Value) : Prop where
  size : s.size = xs.size
  slot : ∀ (j : Nat) (m : Mask), s.read j = some m →
    ∃ x : Value, xs[j]? = some x ∧ x.kind ∈ m

variable {s t : Types} {xs : Array Value} {p : Program} {c : Chart} {i pc : Nat}

theorem Typed.includeIn (h : Typed s xs) (sub : included s t = true) : Typed t xs := by
  obtain ⟨sz,all⟩ := Bool.and_eq_true_iff.mp sub
  refine ⟨(beq_iff_eq.mp sz).symm.trans h.size,?_⟩
  intro j m hit
  have lt : j < t.size := by
    apply Nat.lt_of_not_ge; intro hj
    simp [Types.read,Array.getElem?_eq_none hj] at hit
  have item := List.all_eq_true.mp all j (List.mem_range.mpr lt)
  rw [hit] at item
  cases e : s.read j with
  | none => simp [e] at item
  | some n =>
    obtain ⟨x,r,hx⟩ := h.slot j n e
    exact ⟨x,r,Typing.sub_mem (by simpa [e] using item) hx⟩

theorem Typed.update (h : Typed s xs) {x : Value} {m : Mask} (hx : x.kind ∈ m) (i : Nat) :
    Typed (s.write i m) (xs.setIfInBounds i x) := by
  refine ⟨by simp [Types.write,h.size],?_⟩
  intro j n read
  simp only [Types.write,Types.read,Array.getElem?_setIfInBounds,h.size] at read
  by_cases e : i = j
  · subst j
    by_cases lt : i < xs.size
    · simp [lt] at read; subst n
      exact ⟨x,by rw [Array.getElem?_setIfInBounds]; simp [lt],hx⟩
    simp [lt] at read
  · simp only [e,↓reduceIte] at read
    rw [Array.getElem?_setIfInBounds,ite_eq_right e]
    exact h.slot j n read

theorem Typed.cells (h : Typed s xs) (p : Program) (i : Nat) :
    Typing.Cells (scope p s i) xs := by
  intro j m hit
  simp only [scope,Array.getElem?_map] at hit
  obtain ⟨o,ho,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases o with
  | none =>
    have lt := (Array.getElem?_eq_some_iff.mp ho).choose
    rw [h.size] at lt
    exact ⟨_,Array.getElem?_eq_getElem lt,Replay.exhaustive _⟩
  | some n => exact h.slot _ _ (by simp [Types.read,ho])

def At (c : Chart) (pc : Nat) (xs : Array Value) : Prop :=
  ∃ s, c[pc]?.join = some s ∧ Typed s xs

theorem follows (h : Typed s xs) (e : edge c pc s = true) : At c pc xs := by
  unfold edge at e
  split at e
  · contradiction
  exact ⟨_,‹_›,h.includeIn e⟩

theorem local_ok (h : validate p c = true) (here : At c pc xs) :
    ∃ s, c[pc]?.join = some s ∧ Typed s xs ∧ valid p c pc s = true := by
  obtain ⟨s,hit,typed⟩ := here
  have lt : pc < c.size := by
    apply Nat.lt_of_not_ge
    intro ge
    simp [Array.getElem?_eq_none ge] at hit
  have row := List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 pc (List.mem_range.mpr lt)
  exact ⟨s,hit,typed,by simpa [hit] using row⟩

/-- Every syntactic cell load in the evaluated body or any possible
callee has an initialized slot. This is stronger than merely relying
on an implementation's default false for an unwritten cell. -/
theorem captured (ok : evalCheck p s i = true) (h : Typed s xs) {j slot : Nat}
    (target : j ∈ (scope p s i).roots) {r} (row : p.rows[j]? = some r)
    (load : Instr.get (.cell slot) ∈ r.raw.toList) :
    ∃ m v, s.read slot = some m ∧ xs[slot]? = some v ∧ Value.kind v ∈ m := by
  have availableRow := List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).1 j target
  rw [available,row] at availableRow
  have found : (s.read slot).isSome = true := List.all_eq_true.mp availableRow _ load
  obtain ⟨m,hit⟩ := Option.isSome_iff_exists.mp found
  obtain ⟨v,read,kind⟩ := h.slot slot m hit
  exact ⟨m,v,hit,read,kind⟩

end Yulang.Jump.VM.Script
