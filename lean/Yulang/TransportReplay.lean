import Yulang.DispatchTransport
import Yulang.DispatchReplay

/-!
# Replay an instantiated body with transported inputs

The input is a snapshot of the uncollapsed graph and a list of argument
facts *before* merging repeated bindings. A fact may come from a scalar
value or from a caller's type port. Bit closure on the original graph
computes an independent oracle. It checks every port, including the
negative information forwarded on calls for which no numeric key fires.
When the cold path omits the extra table only the decisions are observable.
-/
namespace Yulang.UnifiedInference.TransportReplay

open Fresh (Base)
open AssociatedBounds (Query)
open SccProjection (Bounded)
open DispatchReplay (Snapshot mask mask_eq)
open DispatchRepresentation (Wider)
open DispatchTransport (Bits Data select add atPort run key)
open InstantiatedDispatch (prepare)

structure Fact where
  port : Nat
  wide : Bits
  rational : Bits

def inputs (args : List Fact) : Data := fun i b =>
  let present := fun (f : Fact) => if b = .float then f.wide else f.rational
  ⟨args.any (fun f => f.port == i && (present f).hit),
   args.any (fun f => f.port == i && (present f).excluded)⟩

def propagate (q : Query Nat) (D : Data) (b : Base) : Nat → Bits :=
  let lo := mask q.graph fun j => (D j b).hit
  let hi := mask q.graph fun j => (D j b).excluded
  fun i => ⟨lo.testBit i, hi.testBit i⟩

def replay (q : Query Nat) (D : Data) : Data :=
  let static := fun j => DispatchTransport.encode q.cap (q.terms j)
  let wide := propagate q static .float
  let rat := propagate q static .rat
  let extraWide := propagate q D .float
  let extraRat := propagate q D .rat
  fun i b => if b = .float then add (wide i) (extraWide i) else add (rat i) (extraRat i)

theorem replay_eq (q : Query Nat) (D : Data) {i : Nat}
    (ok : Bounded q.graph) (lt : i < q.graph.size) {b : Base} (wide : Wider b) :
    replay q D i b = run (prepare q) D i b := by
  rcases wide with rfl|rfl <;> simp only [replay,propagate,mask_eq ok lt] <;> rfl

abbrev Flags := Bits × Bits
abbrev Observation := List (Option Base) × Option (List Flags)

def read (n : Nat) (active : Bool) (D : Data) : Observation :=
  let ps := List.range n
  (ps.map (key D), if active then some (ps.map fun i => (D i .float,D i .rat)) else none)

theorem read_eq (q : Query Nat) (D : Data) (active : Bool) (ok : Bounded q.graph) :
    read q.graph.size active (replay q D) = read q.graph.size active (run (prepare q) D) := by
  have keys : (List.range q.graph.size).map (key (replay q D)) =
      (List.range q.graph.size).map (key (run (prepare q) D)) := by
    apply List.map_congr_left
    intro i mem
    have eq := @replay_eq q D i ok (List.mem_range.mp mem)
    simp only [key, eq (.inl rfl : Wider .float), eq (.inr rfl : Wider .rat)]
  simp only [read, keys]
  cases active
  · rfl
  simp only [ite_true, Prod.mk.injEq, true_and, Option.some.injEq]
  apply List.map_congr_left
  intro i mem
  exact Prod.ext (replay_eq q D ok (List.mem_range.mp mem) (.inl rfl))
    (replay_eq q D ok (List.mem_range.mp mem) (.inr rfl))

def check (s : Snapshot) (args : List Fact) (actual : Observation) : Bool :=
  DispatchReplay.wellFormed s && args.all (fun f => decide (f.port < s.edges.size)) &&
  decide (actual = read s.edges.size actual.2.isSome (replay (s.query 0) (inputs args)))

theorem check_iff {s : Snapshot} {args : List Fact} {actual : Observation} (start : Nat) :
    check s args actual ↔ DispatchReplay.Valid s ∧ (∀ f ∈ args, f.port < s.edges.size) ∧
      actual = read s.edges.size actual.2.isSome (run (prepare (s.query start)) (inputs args)) := by
  simp only [check, Bool.and_eq_true, DispatchReplay.wellFormed_iff, List.all_eq_true,
    decide_eq_true_eq, and_assoc]
  apply and_congr_right
  intro valid
  rw [show read s.edges.size actual.2.isSome (replay (s.query 0) (inputs args)) =
    read s.edges.size actual.2.isSome (run (prepare (s.query start)) (inputs args))
    from read_eq (s.query 0) _ _ valid.bounded]

end Yulang.UnifiedInference.TransportReplay
