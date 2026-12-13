import Fresh.EffectMethodChain
import Fresh.UnionInterval
import Fresh.Inference

/-! A closed computation with a scalar result can occur at any point
    in a recursive expression. The independent handler step budget bounds
    a single evaluation. A checked method chain is compiled just once. -/
namespace Fresh.Interval.UnionFlow

inductive Value where
  | num (n : Int)
  | bit (b : Bool)
  | text (s : String)
  deriving Repr, DecidableEq

def Value.kind : Value → Base
  | .num _ => .int
  | .bit _ => .bool
  | .text _ => .str

inductive Outcome where
  | ok (v : Value)
  | abort (message : String)
  | timeout
  | stuck
  deriving Repr, DecidableEq

def Outcome.bind (x : Outcome) (k : Value → Outcome) : Outcome :=
  match x with
  | .ok v => k v
  | other => other

def Outcome.Safe (t : Ty Base) : Outcome → Prop
  | .ok v => t v.kind
  | .abort _ | .timeout => True
  | .stuck => False

open Fresh.Effect

structure Payload where
  n : Nat
  code : Branch.Machine.Instr n
  fuel : Nat

instance : Repr Payload where
  reprPrec p _ := "handler(" ++ repr p.fuel ++ ")"

namespace Payload

def convert : Branch.Value → Outcome
  | .int i => .ok (.num i)
  | .bit b => .ok (.bit b)
  | .tag .. => .stuck

def decode {n : Nat} : Option (Branch.Machine.Cmd n) → Outcome
  | none => .timeout
  | some (.ret (some v)) => convert v
  | _ => .stuck

def reference (p : Payload) := decode (Branch.Machine.run p.fuel (Branch.Machine.start p.code))

def execute (p : Payload) :=
  decode ((Branch.Machine.Seg.run p.fuel (Branch.Machine.Seg.start p.code)).map Branch.Machine.Seg.control)

theorem execution (p : Payload) : p.execute = p.reference := by
  rw [execute,Branch.Machine.Seg.run_exact]; rfl

end Payload

structure Action where
  private mk ::
  n : Nat
  fuel : Nat
  source : Branch.Method.Source n
  lowered : Option (Branch.Method.Plan n)
  correct : source.lower = lowered

instance : Repr Action where
  reprPrec a _ := "action(" ++ repr a.fuel ++ ")"

namespace Action
variable {n : Nat}

def prepare (fuel : Nat) (x : Branch.Method.Source n) : Action := ⟨n,fuel,x,x.lower,rfl⟩

/-- Reuse a checked expansion supplied by a front end. The equality
    proof is erased, so packaging does not traverse the term again. -/
def checked (fuel : Nat) (p : Branch.Method.Plan n)
    (ok : p.expanded.Typing {} p.summary) : Action :=
  ⟨n,fuel,.action p.expanded,some p,(Branch.Method.Source.exact ..).mpr ⟨rfl,ok⟩⟩

def kind : Branch.Point → Option Base
  | .int _ => some .int
  | .bit _ => some .bool
  | .tag .. => none

def Closed (s : Branch.Summary n) :=
  s.row = [] ∧ ∀ p ∈ s.vals, ∃ k, kind p = some k

def boundary (s : Branch.Summary n) :=
  s.row.isEmpty && s.vals.all fun p => (kind p).isSome

theorem boundary_exact (s : Branch.Summary n) : boundary s = true ↔ Closed s := by
  simp [boundary,Closed,Option.isSome_iff_exists]

def mask (s : Branch.Summary n) (k : Base) :=
  s.vals.any fun p => decide (kind p = some k)

def Admits (x : Action) (r : Ty Base) :=
  ∃ p, x.source.Typing p ∧ p.summary.row = [] ∧
    ∀ a ∈ p.summary.vals, ∃ k, kind a = some k ∧ r k

def infer (x : Action) : Option (Base → Bool) :=
  x.lowered.bind fun p => if boundary p.summary then some (mask p.summary) else none

def out (x : Action) := x.infer.getD (fun _ => false)

theorem lowered_exact (x : Action) (p) : x.lowered = some p ↔ x.source.Typing p := by
  rw [← x.correct,Branch.Method.Source.exact]

theorem exact (x : Action) (r) :
    x.Admits r ↔ ∃ u, x.infer = some u ∧ ∀ k, u k = true → r k := by
  simp only [Admits,← lowered_exact,infer,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨p,hit,pure,values⟩
    have closed := (boundary_exact p.summary).mpr
      ⟨pure,fun a m => (values a m).imp fun _ h => h.1⟩
    refine ⟨_,⟨_,hit,ite_eq_left closed⟩,?_⟩
    intro k h
    obtain ⟨a,m,eq⟩ := List.any_eq_true.mp h
    obtain ⟨j,same,ok⟩ := values a m
    rwa [← Option.some.inj (same.symm.trans (of_decide_eq_true eq))]
  · rintro ⟨u,⟨p,hit,eq⟩,ok⟩
    split at eq
    next closed =>
      cases eq
      obtain ⟨pure,all⟩ := (boundary_exact ..).mp closed
      refine ⟨_,hit,pure,fun a m => ?_⟩
      obtain ⟨k,e⟩ := all a m
      exact ⟨_,e,ok k (List.any_eq_true.mpr ⟨_,m,decide_eq_true e⟩)⟩
    contradiction

def emit (x : Action) : Option Payload :=
  x.lowered.map fun p => ⟨x.n,Branch.Machine.emit p.expanded,x.fuel⟩

def eval (x : Action) : Outcome := (x.emit.map Payload.reference).getD .stuck

theorem converted {v k} (hit : kind (Branch.point v) = some k) :
    ∃ w : Value, Payload.convert v = .ok w ∧ w.kind = k := by
  cases v <;> cases hit <;> exact ⟨_,rfl,rfl⟩

theorem safe {x : Action} {r} (ok : x.Admits r) :
    x.eval.Safe (fun k => x.out k = true ∧ r k) := by
  obtain ⟨p,ty,pure,members⟩ := ok
  have hit := (x.lowered_exact _).mpr ty
  have allowed := (boundary_exact p.summary).mpr
    ⟨pure,fun a m => (members a m).imp fun _ h => h.1⟩
  have valid := (p.expanded.exact ..).mpr (Branch.Method.Source.expansion ty)
  obtain ⟨v,run,mem⟩ := p.expanded.returns valid pure
  obtain ⟨k,knd,inside⟩ := members _ mem
  obtain ⟨w,val,tag⟩ := converted knd
  have sim := Branch.Machine.simulation p.expanded
  rw [run] at sim
  simp only [eval,emit,hit,Option.map_some,Option.getD_some,Payload.reference,out,
    infer,Option.bind_some,ite_eq_left allowed]
  cases e : Branch.Machine.run x.fuel (Branch.Machine.start (Branch.Machine.emit p.expanded)) with
  | none => trivial
  | some c =>
    cases sim.observe e
    rw [Payload.decode,val]
    exact ⟨List.any_eq_true.mpr ⟨_,mem,decide_eq_true (tag.symm ▸ knd)⟩,tag.symm ▸ inside⟩

theorem reaches {x : Branch.Method.Source n} {r} {budget}
    (ok : (prepare budget x).Admits r) :
    ∃ p v w fuel, x.Typing p ∧ p.expanded.run {} = .ret (some v) ∧
      Payload.convert v = .ok w ∧ r w.kind ∧
      Branch.Machine.Seg.run fuel (Branch.Machine.Seg.start (Branch.Machine.emit p.expanded)) = some (.ret (some v)) := by
  obtain ⟨p,ty,pure,members⟩ := ok
  have valid := (p.expanded.exact ..).mpr (Branch.Method.Source.expansion ty)
  have compiled : Branch.Machine.compile p.expanded = some (p.summary.compact,Branch.Machine.emit p.expanded) := by
    simp only [Branch.Machine.compile,Branch.Term.summarize,valid,Option.map_some]
  obtain ⟨fuel,v,run,sem,mem⟩ := Branch.Machine.Seg.pure_result compiled (by simp [Branch.Summary.compact,pure])
  obtain ⟨k,eq,inside⟩ := members _ (List.mem_eraseDups.mp mem)
  obtain ⟨w,val,tag⟩ := converted eq
  exact ⟨_,_,_,_,ty,sem,val,tag.symm ▸ inside,run⟩

end Action

namespace Action
variable {n : Nat}
open Fresh.Effect.Branch

mutual
  def nodes : Term n → Nat
    | .bind x y => 1 + nodes x + nodes y
    | .tagged _ x | .isZero x => 1 + nodes x
    | .casesOf x t => 1 + nodes x + values t
    | .handle x _ _ os vs => 1 + nodes x + operations os + values vs
    | _ => 1

  def values : ValueArms n → Nat
    | .nil => 0
    | .cons _ b g t => 1 + nodes b + test g + values t

  def operations : OpArms n → Nat
    | .nil => 0
    | .cons _ _ b g t => 1 + nodes b + test g + operations t

  def test : Option (Term n) → Nat
    | none => 0
    | some g => nodes g
end

mutual
  def instructions : Machine.Instr n → Nat
    | .seq x y => 1 + instructions x + instructions y
    | .tag _ x | .zero x => 1 + instructions x
    | .cases x t => 1 + instructions x + table t
    | .install x os vs => 1 + instructions x + table os + table vs
    | _ => 1

  def table : Machine.Table n → Nat
    | .nil => 0
    | .cons _ _ b g t => 1 + instructions b + guardSize g + table t

  def guardSize : Option (Machine.Instr n) → Nat
    | none => 0
    | some g => instructions g
end

open Fresh.Effect.Branch.Machine in
theorem emitted_nodes (x : Term n) : instructions (Machine.emit x) = nodes x := by
  refine Term.rec
    (motive_1 := fun e => instructions (Machine.emit e) = nodes e)
    (motive_2 := fun as => table (emitValues as) = values as)
    (motive_3 := fun as => ∀ z, table (emitOps z as) = operations as)
    (motive_4 := fun g => guardSize (emitTest g) = test g)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ x <;>
    intros <;> simp only [Machine.emit,emitValues,emitOps,emitTest,nodes,operations,
      values,test,instructions,table,guardSize, *]

def volume (x : Action) := (x.lowered.map fun p => nodes p.expanded).getD 0

def words (p : Option Payload) := (p.map fun q => instructions q.code).getD 0

theorem emitted_size (x : Action) : words x.emit = x.volume := by
  simp [words,volume,Action.emit,Function.comp_def,emitted_nodes]

end Action
end Fresh.Interval.UnionFlow
