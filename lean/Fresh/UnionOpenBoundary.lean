import Fresh.UnionOpenArrow
import Yulang.NominalConstructions

/-! §6.5. A resolved construction of invariant arguments. Expectations
    belong to weak centers, even if a use supplies one much later. The
    original sites are checked before passing any values to the graph. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Boundary
open Yulang.NominalConstructions (Construction Plan PlanTyping)

abbrev Ground := Yulang.Casts.Ty
abbrev Targets := Nat → Option Ground
abbrev Value := Named.Head Ground

structure Pending (k : Nat) where
  source : Construction k
  center : Fin k → Nat

variable {k n : Nat} (p : Pending k) (target : Targets)
variable (fits : Yulang.Casts.Compatibility) (reg : Yulang.CastGraph.Registry n)

def Pending.expected := target ∘ p.center

def members : Yulang.LiteralCasts.ElementType → List Value
  | .expected t => [.atom t]
  | .unionOf ts => ts.map .atom

/-- After checking the original sites, a fixed target contributes its
    type once, even for an empty literal. EOF fallback contributes
    the source descriptors for this parameter only. -/
def feed (slot : Fin k → Nat) (plan : Plan k) : Problem Value where
  seeds := (List.finRange k).flatMap fun i =>
    (members (plan.parameterTypes i)).map fun v => (slot i,v)
  guards := (List.finRange k).filterMap fun i =>
    match plan.parameterTypes i with
    | .expected t => some (slot i,fun v => decide (v = .atom t))
    | .unionOf _ => none

def Supplies (slot : Fin k → Nat) (plan : Plan k) (s : Env Value) :=
  ∀ i, match plan.parameterTypes i with
    | .expected t => ∀ v, s (slot i) v ↔ v = .atom t
    | .unionOf ts => ∀ a ∈ ts, s (slot i) (.atom a)

theorem feed_exact (slot : Fin k → Nat) (plan : Plan k) (s) :
    Models (feed slot plan) s ↔ Supplies slot plan s := by
  constructor
  · intro h i
    have seeds (v) (m : v ∈ members (plan.parameterTypes i)) : s (slot i) v :=
      h.seed _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange _,List.mem_map.mpr ⟨v,m,rfl⟩⟩)
    cases e : plan.parameterTypes i with
    | unionOf ts =>
      rw [e] at seeds
      exact fun a m => seeds _ (List.mem_map.mpr ⟨a,m,rfl⟩)
    | expected t =>
      have cap : (slot i,fun v => decide (v = Named.Head.atom t)) ∈ (feed slot plan).guards :=
        List.mem_filterMap.mpr ⟨i,List.mem_finRange _,by simp [e]⟩
      intro v
      exact ⟨fun m => of_decide_eq_true (h.guard _ cap v m),fun eq =>
        seeds _ (by simp [e,members,eq])⟩
  · intro h
    refine ⟨?_,by simp [feed],?_⟩
    · intro x m
      obtain ⟨i,_,inRow⟩ := List.mem_flatMap.mp m
      obtain ⟨v,mem,rfl⟩ := List.mem_map.mp inRow
      have here := h i
      cases e : plan.parameterTypes i <;> rw [e] at mem here
      · exact (here v).mpr (List.mem_singleton.mp mem)
      · obtain ⟨a,old,rfl⟩ := List.mem_map.mp mem
        exact here a old
    · intro g m v b
      obtain ⟨i,_,hit⟩ := List.mem_filterMap.mp m
      have here := h i
      cases e : plan.parameterTypes i <;> rw [e] at hit here
      · cases hit
        exact decide_eq_true ((here v).mp b)
      contradiction

def run (c : Named.Call Ground) : Option (Plan k × Fresh.Mono.Index (List Value)) :=
  (Yulang.NominalConstructions.finish fits reg p.source (p.expected target)).bind fun plan =>
  let caller := extend c.caller (feed p.center plan)
  ({c with caller} : Named.Call Ground).solve.map fun m => (plan,m)

theorem principal (c : Named.Call Ground) (plan : Plan k) (r) :
    (∃ m, run p target fits reg c = some (plan,m) ∧ (sparse _).Contains m r) ↔
    PlanTyping fits reg p.source (p.expected target) plan ∧
    ∃ s out, Named.Typed c.caller c.needs s ∧ Supplies p.center plan s ∧
      (∃ b, Models c.body b) ∧ (∀ u ∈ c.uses, Admit c.body u (s u.param) out) ∧
      (∀ i, Sub (out i) (r i)) ∧
      ∀ x ∈ c.expected, ∀ v, out x.1 v → Named.Meets s x.2 v := by
  have step :
      (∃ m, run p target fits reg c = some (plan,m) ∧ (sparse _).Contains m r) ↔
      PlanTyping fits reg p.source (p.expected target) plan ∧
      ({c with caller := extend c.caller (feed p.center plan)} : Named.Call Ground).Supports r := by
    rw [← Yulang.NominalConstructions.finish_exact,← Named.Call.principal]
    simp only [run,Option.bind_eq_some_iff,Option.map_eq_some_iff,Prod.mk.injEq]
    constructor
    · rintro ⟨m,⟨a,h,t,ok,rfl,rfl⟩,sub⟩
      exact ⟨h,_,ok,sub⟩
    · rintro ⟨h,m,ok,sub⟩
      exact ⟨m,⟨_,h,_,ok,rfl,rfl⟩,sub⟩
  rw [step]
  simp only [Named.Call.Supports,Named.Typed,extend_eq,within,feed_exact,and_assoc,and_left_comm,and_comm]

end Fresh.Interval.UnionFlow.OpenFlow.Boundary
