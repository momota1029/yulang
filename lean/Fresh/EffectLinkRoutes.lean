import Fresh.EffectLinkDeclare

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

/-! Each alternative records both ends of every call in occurrence
    order. A route is checked with one common ambient assignment. -/
abbrev Route := List (Nat × Signature)

def signatures : List Signature :=
  [⟨.int,.int⟩,⟨.int,.bool⟩,⟨.bool,.int⟩,⟨.bool,.bool⟩]

theorem exhaustive (sig : Signature) : sig ∈ signatures := by
  obtain ⟨a,b⟩ := sig
  cases a <;> cases b <;> decide

def requests (r : Route) : Scc.Requests := r.map fun (i,s) => (i,s.ty)

def Allows (p : Scc.Program) (ρ : Named.Env) (r : Route) :=
  ∀ d ∈ r, Admits p ρ d.1 d.2

theorem meets (p : Scc.Program) (ρ r) :
    p.Meets (requests r) ρ ↔ p.Valid ρ ∧ Allows p ρ r := by
  simp only [Scc.Program.Meets,requests,List.forall_mem_map,Allows,Admits]

theorem allows_cons (p : Scc.Program) (ρ i s r) :
    Allows p ρ ((i,s) :: r) ↔ Admits p ρ i s ∧ Allows p ρ r := by
  simp only [Allows,List.forall_mem_cons]

namespace Uses
variable {fs : Functions}

def routes : Uses fs → List Route
  | .result _ => [[]]
  | .letVal _ _ b | .apply _ _ _ b | .call _ _ _ b => b.routes
  | .invoke _ i _ b =>
    signatures.flatMap fun sig => b.routes.map fun tail => (i,sig) :: tail

theorem invoke_routes (x i arg) (b : Uses fs) (r) :
    r ∈ (invoke x i arg b).routes ↔
      ∃ sig tail, tail ∈ b.routes ∧ r = (i,sig) :: tail := by
  simp only [routes,List.mem_flatMap,List.mem_map,exhaustive,true_and]
  exact exists_congr fun _ => exists_congr fun _ => and_congr_right' Eq.comm

def crossings : Uses fs → Nat
  | .result _ => 0
  | .letVal _ _ b | .apply _ _ _ b | .call _ _ _ b => b.crossings
  | .invoke _ _ _ b => b.crossings + 1

theorem route_count (b : Uses fs) : b.routes.length = 4 ^ b.crossings := by
  induction b with
  | result => rfl
  | letVal _ _ _ h | apply _ _ _ _ h | call _ _ _ _ h => exact h
  | invoke _ _ _ _ h =>
    simp only [routes,signatures,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_map,List.length_nil,h,crossings,Nat.pow_succ]
    omega

end Uses

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
