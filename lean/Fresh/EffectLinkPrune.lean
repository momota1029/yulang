import Fresh.EffectLinkPrincipal

/-! Reject impossible suffixes before enumerating their extensions.
    Keep all choices admitting some common assignment to the captures.
    A witness for a suffix must not fix the witness for a longer route. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval

variable {g : Scc.Group} {x : Scc.Output}

def available (x : Scc.Output) (r : Route) : Bool :=
  (x.exports.solve (requests r)).isSome

theorem available_exact (run : Scc.Online.infer g = some x) (r) :
    available x r = true ↔ ∃ ρ, Scc.Online.Meets g (requests r) ρ := by
  rw [available,Option.isSome_iff_exists,Scc.Exports.solve_exact]
  exact exists_congr (Scc.Online.query_exact run _)

theorem available_subset (run : Scc.Online.infer g = some x) {a b : Route} (sub : a ⊆ b)
    (ok : available x b = true) : available x a = true := by
  obtain ⟨ρ,plan,resolved,valid,all⟩ := (available_exact run b).mp ok
  refine (available_exact run a).mpr ⟨ρ,plan,resolved,valid,?_⟩
  intro q hit
  obtain ⟨p,mem,eq⟩ := List.mem_map.mp hit
  exact all q (List.mem_map.mpr ⟨p,sub mem,eq⟩)

/-- The initial group check already discharged the empty query. -/
theorem available_empty (run : Scc.Online.infer g = some x) : available x [] = true := by
  obtain ⟨steps,h⟩ := (Scc.Online.infer_exact _ _).mp run
  obtain ⟨⟨ρ,valid⟩,_⟩ := (Scc.Program.infer_exact _ _).mp h
  exact (available_exact run []).mpr
    ⟨ρ,_,steps,(steps.valid _).mp valid,fun _ bad => by contradiction⟩

def keep (x : Scc.Output) (r : Route) : Bool := r.isEmpty || available x r

theorem keep_eq (run : Scc.Online.infer g = some x) : keep x = available x := by
  funext r
  cases r with
  | nil => exact (available_empty run).symm
  | cons => rfl

namespace Uses
variable {fs : Functions}

/-- The recursive result is filtered once, outside the loop over
    signatures. Leave the last check to the consumer. -/
def candidates (x : Scc.Output) : Uses fs → List Route
  | .result _ => [[]]
  | .letVal _ _ b | .apply _ _ _ b | .call _ _ _ b => b.candidates x
  | .invoke _ i _ b =>
    let tails := (b.candidates x).filter (keep x)
    signatures.flatMap fun sig => tails.map fun tail => (i,sig) :: tail

def pruned (x : Scc.Output) (b : Uses fs) :=
  (b.candidates x).filter (keep x)

theorem pruned_eq (run : Scc.Online.infer g = some x) (b : Uses fs) :
    b.pruned x = b.routes.filter (available x) := by
  induction b with
  | result => simp only [pruned,candidates,routes,keep_eq run]
  | letVal _ _ _ ih | apply _ _ _ _ ih | call _ _ _ _ ih => exact ih
  | invoke _ i _ b ih =>
    change (signatures.flatMap fun sig =>
      (b.pruned x).map fun tail => (i,sig) :: tail).filter (keep x) = _
    rw [ih,routes,keep_eq run,List.filter_flatMap,List.filter_flatMap]
    apply congrArg (fun f => signatures.flatMap f)
    funext sig
    rw [List.filter_map,List.filter_map,List.filter_filter]
    apply congrArg (List.map _)
    apply List.filter_congr
    intro tail _
    simp only [Function.comp_apply]
    cases h : available x ((i,sig) :: tail) with
    | false => rfl
    | true =>
      have hit : available x tail = true :=
        available_subset run (fun _ mem => .tail _ mem) h
      rw [hit]
      rfl

theorem pruned_exact (run : Scc.Online.infer g = some x) (b : Uses fs) (r) :
    r ∈ b.pruned x ↔ r ∈ b.routes ∧ ∃ ρ, Scc.Online.Meets g (requests r) ρ := by
  rw [pruned_eq run,List.mem_filter,available_exact run]

theorem pruned_bound (run : Scc.Online.infer g = some x) (b : Uses fs) :
    (b.pruned x).length ≤ 4 ^ b.crossings := by
  rw [pruned_eq run,← route_count]
  exact List.filter_sublist.length_le

theorem extension_count (x : Scc.Output) (name i arg) (b : Uses fs) :
    ((invoke name i arg b).candidates x).length = 4 * (b.pruned x).length := by
  simp only [candidates,pruned,signatures,List.flatMap_cons,List.flatMap_nil,
    List.length_append,List.length_map,List.length_nil]
  omega

end Uses
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
