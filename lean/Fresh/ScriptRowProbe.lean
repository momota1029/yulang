import Fresh.ScriptRowStages
import Fresh.Horn

/-! §7.3. A computation can in turn call a computation. Each probe
    uses the edges left for its key (or all edges for existence).
    A result cannot use its own conditional edge to justify opening it. -/
namespace Fresh.Effect.ScriptRows.Composition.Stage
open Fresh.Horn

structure Probe where
  edges : List (Nat × Nat)
  /-- Gate, computation argument, observed result arrow. -/
  queries : List (Nat × Nat × Nat)

namespace Probe

inductive Fact where
  | reached (source row : Nat)
  | active (gate : Nat)
  deriving DecidableEq

variable (g : Probe)

def gates := g.queries.map Prod.fst

def requires (i : Nat) : List Fact :=
  if i ∈ g.gates then [.active i] else []

/-- Finite evidence. Each application of a conditional edge needs
    an independent derivation of its consumer's use of the input. -/
inductive Derives (g : Probe) : Fact → Prop where
  | start {k s t} : (k,s,t) ∈ g.queries →
      (∀ x ∈ g.requires s, Derives g x) → Derives g (.reached s s)
  | step {k s t i j} : (k,s,t) ∈ g.queries → (i,j) ∈ g.edges →
      Derives g (.reached s i) → (∀ x ∈ g.requires j, Derives g x) →
      Derives g (.reached s j)
  | use {k s t} : (k,s,t) ∈ g.queries → Derives g (.reached s t) → Derives g (.active k)

def rules : List (Clause Fact) :=
  g.queries.flatMap fun (k,s,t) =>
    ⟨.reached s s,g.requires s⟩ :: ⟨.active k,[.reached s t]⟩ ::
    g.edges.map fun (i,j) => ⟨.reached s j,.reached s i :: g.requires j⟩

def solve := close g.rules []

private theorem sound : Closed g.rules g.Derives := by
  intro rule mem
  obtain ⟨⟨k,s,t⟩,q,h⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp h with rfl | h
  · exact .start q
  rcases List.mem_cons.mp h with rfl | h
  · exact fun ok => .use q (ok _ (.head _))
  obtain ⟨⟨i,j⟩,edge,rfl⟩ := List.mem_map.mp h
  exact fun ok => .step q edge (ok _ (.head _)) (fun _ m => ok _ (.tail _ m))

theorem exact (x : Fact) : x ∈ g.solve ↔ g.Derives x := by
  refine ⟨least (xs := []) g.sound (by simp) x, ?_⟩
  have add : Closed g.rules (· ∈ g.solve) := closed _ _
  intro d
  induction d with
  | @start k s t q _ ih =>
    exact add ⟨.reached s s,g.requires s⟩ (List.mem_flatMap.mpr ⟨(k,s,t),q,.head _⟩) ih
  | @step k s t i j q edge _ _ prev ih =>
    refine add ⟨.reached s j,.reached s i :: g.requires j⟩
      (List.mem_flatMap.mpr ⟨(k,s,t),q,.tail _ (.tail _ (List.mem_map.mpr ⟨(i,j),edge,rfl⟩))⟩) ?_
    intro a m
    exact (List.mem_cons.mp m).elim (fun e => e.symm ▸ prev) (ih a)
  | @use k s t q _ ih =>
    refine add ⟨.active k,[.reached s t]⟩
      (List.mem_flatMap.mpr ⟨(k,s,t),q,.tail _ (.head _)⟩) ?_
    intro a m
    exact (List.mem_singleton.mp m).symm ▸ ih

def check (blocked : List Nat) : Bool :=
  let facts := g.solve
  g.gates.all fun k => decide ((Fact.active k ∈ facts) ↔ k ∉ blocked)

theorem certified (blocked : List Nat) (ok : g.check blocked = true) :
    ∀ k ∈ g.gates, g.Derives (.active k) ↔ k ∉ blocked := by
  intro k mem
  rw [← g.exact]
  exact of_decide_eq_true (List.all_eq_true.mp ok k mem)

theorem no_self_support (k s : Nat) :
    ¬ (Probe.mk [(s,k)] [(k,s,k)]).Derives (.active k) := by
  rw [← exact]
  let P : Fact → Prop
    | .active i => i ≠ k
    | .reached _ i => i ≠ k
  have safe : Closed (Probe.mk [(s,k)] [(k,s,k)]).rules P := by
    by_cases e : s = k
    · subst s
      simp [Closed,rules,requires,gates,P]
    · simp [Closed,rules,requires,gates,P,e]
  intro h
  exact least (xs := []) safe (by simp) _ h rfl

end Probe
end Fresh.Effect.ScriptRows.Composition.Stage
