import Yulang.DemandDagArena

/-! # Replace a compound expression with a stable reference

Keep atomic coordinates visible. In particular a known arrow stays
callable even if the computation also has a compound row. The body
guard stays at the definition site and never enters the index.
-/
namespace Yulang.Demand.Interface.Dag

open SignedStructural
open Inference (Comp)

variable {d k : Nat} {K : Type}
local notation "P" => Port (Fin k ⊕ Nat) d K
local notation "F" => Form (Fin k ⊕ Nat) d K

local notation "G" => Arena k d K

variable [DecidableEq K]
variable {v : (Fin k ⊕ Nat) → Comp (model d K)} {p q : Form (Fin k ⊕ Nat) d K}
  {a b : Arena k d K}

def link (i : Nat) (p : P) : P :=
  ⟨match p.out with
    | .known t => .known t
    | .slot j => .slot j
    | _ => .slot (.inr i),
   match p.fx with
    | .known r => .known r
    | .slot j => .slot j
    | _ => .slot (.inr i)⟩

def pin (a : G) (p : F) : G × F :=
  if p.port.leaf then (a, p)
  else match a.find p.port with
    | some i => (a, ⟨link i p.port, p.guard⟩)
    | none => (a.push p.port, ⟨link a.size p.port, p.guard⟩)

theorem link_read {i : Nat} {p : P} (eq : v (.inr i) = p.read v) :
    (link i p).read v = p.read v := by
  apply Prod.ext
  · have e := congrArg Prod.fst eq
    cases h : p.out <;> simp only [link, Port.read, h, Output.read] at * <;> first | rfl | assumption
  · have e := congrArg Prod.snd eq
    cases h : p.fx <;> simp only [link, Port.read, h, Footprint.read] at * <;> first | rfl | assumption

theorem Closed.linked {i n : Nat} {p : P} (hp : Closed n p) (lt : i < n) :
    Closed n (link i p) := by
  intro v w e
  have arg := e.2 i lt
  apply Prod.ext
  · have out := hp.out e
    have eq := congrArg Prod.fst arg
    cases h : p.out <;> simp only [link, Port.read, h, Output.read] at * <;> first | rfl | assumption
  · have fx := hp.fx e
    have eq := congrArg Prod.snd arg
    cases h : p.fx <;> simp only [link, Port.read, h, Footprint.read] at * <;> first | rfl | assumption

theorem pinned (ha : a.Valid) (hp : Stable a.size p) (hit : pin a p = (b,q)) :
    b.Valid ∧ a.Extends b ∧ Stable b.size q ∧ q.guard = p.guard ∧
    ∀ v, b.Fits v → q.port.read v = p.port.read v := by
  unfold pin at hit
  split at hit
  · cases hit
    exact ⟨ha, .refl _, hp, rfl, fun _ _ => rfl⟩
  split at hit
  · rename_i i found
    cases hit
    have get := Arena.find_ok found
    exact ⟨ha, .refl _, ⟨hp.1.linked (ha.before i _ get).1, hp.2⟩, rfl,
      fun _ fits => link_read (fits i _ get)⟩
  · cases hit
    have old := hp.weaken (Nat.le_succ _)
    exact ⟨ha.push hp.1, ha.extends_push _, ⟨old.1.linked (Nat.lt_succ_self _), old.2⟩,
      rfl, fun _ fits => link_read (fits a.size _ (by rw [Arena.push_lookup, ite_eq_left rfl]))⟩

end Yulang.Demand.Interface.Dag
