import Yulang.WindowScriptCache

/-!
# Checking compressed probes against independently supplied initial weights

Offsets add as signed integers, without unary expansion. Script owner IDs
in the actual report are machine words. The mathematical statements before
`address` also permit distinct IDs to select the same coordinate.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt

open ArrowPackets.Windows.Bytecode.Physical
open ArrowPackets.Windows.Bytecode.Physical.Routing (Mark)
open Directed (Occurrence)
open Origins (Source Route Body)
open CallbackDenial (GrantSource)

variable {n : Nat} (coord : Nat → Fin n)

abbrev Offsets := List (Nat × Int)

def credit (delta : Int) (entry : Option Int) : Option Int :=
  let total := entry.getD 0 + delta
  if total = 0 then none else some total

def balances (op : Nat) : Offsets → Mark n Nat
  | [] => Routing.zero op
  | (i,d) :: xs =>
    let prev := balances op xs
    ⟨op,prev.weights.alter (coord i) (credit d)⟩

theorem credit_eq (delta : Int) (entry : Option Int) :
    (credit delta entry).getD 0 = entry.getD 0 + delta := by
  simp only [credit]
  split
  · next eq => exact eq.symm
  · rfl

theorem live (op : Nat) (offsets : Offsets) : (balances coord op offsets).live := by
  induction offsets with
  | nil => exact Routing.zero_live _
  | cons x xs ih =>
    intro i
    rw [balances,Std.TreeMap.getElem?_alter]
    split
    · simp only [credit]
      split <;> simp_all
    · exact ih i

def total (offsets : Offsets) (i : Fin n) : Int :=
  (offsets.filterMap fun p => if coord p.1 = i then some p.2 else none).sum

theorem balances_eq (op : Nat) (offsets : Offsets) :
    (balances coord op offsets).read = ⟨op,total coord offsets⟩ := by
  induction offsets with
  | nil => rw [balances,Routing.zero_eq]; rfl
  | cons p xs ih =>
    obtain ⟨i,d⟩ := p
    refine Occurrence.ext rfl ?_
    intro j
    have rest := congrArg (fun t => t.weights j) ih
    simp only [Mark.read] at rest
    by_cases eq : coord i = j
    · subst j
      simp [balances,Mark.read,credit_eq,rest,total,Int.add_comm]
    · simp [balances,Mark.read,Std.TreeMap.getElem?_alter,eq,rest,total]

structure Input where
  offsets : Offsets
  debits : Option Debits

def run (src : Source) (links : List GrantSource) (prior : List ScriptEdge) (op cursor : Nat)
    (fs : List ScriptEdge) (t : Input) : List Sample :=
  trace coord op cursor
    (prior.foldl (step coord op)
      (machine coord (balances coord op t.offsets) src links t.debits)) fs

theorem exact_run (src : Source) (links : List GrantSource) (prior : List ScriptEdge)
    (op cursor : Nat) (fs : List ScriptEdge) (t : Input) :
    run coord src links prior op cursor fs t =
      specification coord ⟨op,total coord t.offsets⟩ op cursor
        (prior.foldl (Origins.move op) (source src links t.debits)) fs := by
  have h := live coord op t.offsets
  have r := history coord (initial coord h src links t.debits) h op prior
  rw [run,exact_trace coord r h,Weights.exact_trace coord r.exact h,balances_eq]

theorem compare (src : Source) (links : List GrantSource) (prior : List ScriptEdge)
    (op cursor : Nat) (fs : List ScriptEdge) (t : Input) (body : Route → Body n Atom s) :
    let a := prior.foldl (Origins.move op) (source src links t.debits)
    project op cursor fs (run coord src links prior op cursor fs t) =
      Bridge.signed ⟨op,total coord t.offsets⟩
        (Origins.assemble coord body op (Origins.routes op cursor a fs)) := by
  have h := live coord op t.offsets
  have r := history coord (initial coord h src links t.debits) h op prior
  rw [run,exact_trace coord r h,comparison coord r.exact h _ _ _ body,balances_eq]

def normal : Input := ⟨[],none⟩

theorem mask_history (x : Machine n) (op : Nat) (prior : List ScriptEdge) :
    (prior.foldl (Weights.step coord op) x).mask =
      prior.foldl (RequestCrossing.advance op) x.mask := by
  induction prior generalizing x with
  | nil => rfl
  | cons f _ ih => exact ih _

theorem first_normal (src : Source) (links : List GrantSource) (prior : List ScriptEdge)
    (op cursor : Nat) (fs : List ScriptEdge) :
    (run coord src links prior op cursor fs normal).findSome? Prod.snd =
      (RequestSearch.search op cursor (Origins.before src links prior op) fs).2 := by
  have sim := Weights.history coord (init_compiled coord
    (Routing.pack (n := n) (Directed.raw op)) src links) op prior
  have r := Weights.exact_trace coord sim (Routing.pack_live _) op cursor fs
  rw [Routing.pack_eq] at r
  have eq : run coord src links prior op cursor fs normal = _ :=
    (exact_run coord src links prior op cursor fs normal).trans r.symm
  rw [eq,← Weights.first,Weights.zero coord sim,mask_history]
  rfl

/-- All test addresses are Rust `usize` on 32 or 64 bit targets. This
bound does not cause an allocation. The checker enumerates sparse entries
only, never the coordinate space used by the dense statement. -/
abbrev capacity := 18446744073709551616

def address (i : Nat) : Fin capacity := Fin.ofNat capacity i

theorem unique {i j : Nat} (a : i < capacity) (b : j < capacity) :
    address i = address j ↔ i = j := by
  change (⟨i % capacity,_⟩ : Fin capacity) = ⟨j % capacity,_⟩ ↔ _
  simp [Fin.ext_iff,Nat.mod_eq_of_lt a,Nat.mod_eq_of_lt b]

def pivot (fs : List ScriptEdge) :=
  ((fs.find? fun f => match f.mode with
    | .active _ => true
    | _ => false).map RequestCrossing.Frame.owner).getD 0

/-- First test the ordinary projection, then supply *additional*
inputs. The last five vary true coordinate histories which are absent
from Send. A report missing even one run is rejected. -/
def probes (i j : Nat) : List Input :=
  [normal, ⟨[(i,-1)],none⟩,
    ⟨[(i,-1)],some [(i,i)]⟩,
    ⟨[(i,-1)],some [(i,i),(i,i)]⟩,
    ⟨[(i,-2)],some [(i,i),(i,i)]⟩,
    ⟨[(i,-1)],some [(i,j)]⟩,
    ⟨[(i,-1),(j,1),(i,-1),(j,-1)],some [(i,i),(i,i)]⟩]

def schedule (fs : List ScriptEdge) :=
  let i := pivot fs
  probes i (i ^^^ 1)

abbrev Results := List (List Sample)

def check (src : Source) (slots : List Origins.Slot) (links : List GrantSource)
    (prior : List ScriptEdge) (op : Nat) (hidden guards : List Nat)
    (current : Mask) (cursor : Nat) (fs : List ScriptEdge) (actual : RequestSearch.Answer)
    (active : List Bool) (measurements : Results) (q : Cuts) (uses : List Shot) : Bool :=
  Script.check src slots links prior op hidden guards current cursor fs actual active q uses &&
    decide ((schedule fs).map (run address src links prior op cursor fs) = measurements)

variable {src : Source} {slots : List Origins.Slot} {links : List GrantSource}
    {prior fs : List ScriptEdge} {op cursor : Nat} {hidden guards : List Nat}
    {current : Mask} {actual : RequestSearch.Answer} {active : List Bool} {q : Cuts}
    {uses : List Shot} {measurements : Results}

theorem checked
    (ok : check src slots links prior op hidden guards current cursor fs actual active
      measurements q uses = true) :
    Script.check src slots links prior op hidden guards current cursor fs actual active q uses = true ∧
    measurements.head?.bind (fun t => t.findSome? Prod.snd) = actual.2 ∧
    measurements = (schedule fs).map (fun t =>
      specification address ⟨op,total address t.offsets⟩ op cursor
        (prior.foldl (Origins.move op) (source src links t.debits)) fs) := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨original,rfl⟩ := ok
  refine ⟨original,?_,List.map_congr_left fun t _ => exact_run ..⟩
  obtain ⟨_,_,_,_,state,visits⟩ := Origins.inputs (Script.verified original).1
  have eq := (Bridge.visits visits).1
  simp only [MeasuredRequest.checkAfter,RequestSearch.check,
    Bool.and_eq_true,decide_eq_true_eq] at eq
  change (run address src links prior op cursor fs normal).findSome? Prod.snd = actual.2
  rw [first_normal,← state,eq.2.2]

theorem detects {other : Results}
    (ok : check src slots links prior op hidden guards current cursor fs actual active
      measurements q uses = true) :
    check src slots links prior op hidden guards current cursor fs actual active other q uses =
      true ↔ measurements = other := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok ⊢
  simp only [ok.1,ok.2,true_and]

/-- This count reads only frame tags and actual hits. It does not rerun
the cursor or consult the visibility bits. -/
def position : List ScriptEdge → List Sample → Option Nat
  | f :: fs, (_,hit) :: ys =>
    match f.mode with
    | .active _ => if hit.isSome then some 1 else (position fs ys).map Nat.succ
    | _ => position fs ys
  | _, _ => none

theorem position_exact (op cursor : Nat) (p : Probe n) (fs : List ScriptEdge) :
    position fs (trace coord op cursor p fs) =
      Bridge.ordinal (project op cursor fs (trace coord op cursor p fs)) := by
  induction fs generalizing p cursor with
  | nil => rfl
  | cons f fs ih =>
    specialize ih 0 (step coord op p f)
    obtain ⟨id,mode⟩ := f
    cases mode with
    | idle | shallow => exact ih
    | active cs =>
      simp only [trace,position,project,ih,choose_eq,candidate]
      cases ((step coord op p ⟨id,.active cs⟩).cache.atOwner id).visible <;>
        simp only [Bool.false_eq_true,↓reduceIte,Option.isSome_map,List.isSome_find?] <;>
        cases (cs.zipIdx.drop cursor).any (fun a => a.1.1 == op) <;>
        simp [Bridge.ordinal]

/-- Full statement for any initial occurrence. The compressed execution
never needs to read an unvisited element of the weight domain. Its first
hit is enough to justify dispatch on the typed comparison stack. -/
theorem dispatch_exact (o : Occurrence n Nat) (src : Source) (links : List GrantSource)
    (debits : Option Debits) (prior : List ScriptEdge) (cursor : Nat)
    (fs : List ScriptEdge) (body : Route → Body n Atom s) :
    let y := prior.foldl (step coord o.key) (machine coord (Routing.pack o) src links debits)
    let a := prior.foldl (Origins.move o.key) (source src links debits)
    let observations := trace coord o.key cursor y fs
    let stop := position fs observations
    let stack := Origins.assemble coord body o.key (Origins.routes o.key cursor a fs)
    observations = specification coord o o.key cursor a fs ∧
    (∀ i, stop = some i ↔ Bridge.Earliest (Bridge.signed o stack) i) ∧
    ∀ k d, Bridge.cut stop o k stack = some (dispatch o k stack) ∧
      Refines (stack.wrap (.ask o d k.cont)) ((dispatch o k stack).act d) := by
  intro y a observations stop stack
  have h := Routing.pack_live o
  have rel := history coord (initial coord h src links debits) h o.key prior
  have eq : stop = Bridge.ordinal (Bridge.signed o stack) := by
    dsimp only [stop,stack,observations,y,a]
    rw [position_exact,exact_trace coord rel h,comparison coord rel.exact h _ _ _ body,
      Routing.pack_eq]
  rw [eq]
  exact ⟨by dsimp only [observations,y,a]
            rw [exact_trace coord rel h,Weights.exact_trace coord rel.exact h,Routing.pack_eq],
    Bridge.earliest _,fun k d => ⟨Bridge.cut_exact ..,dispatch_correct ..⟩⟩

end Yulang.UnifiedInference.SequentialExecution.Windows.Script.Weights.Debt
