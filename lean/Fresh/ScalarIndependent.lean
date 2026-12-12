import Fresh.IntervalIsolated
import Fresh.ScalarProfiles

/-! Closed scalar signatures mention only Int and Bool. For a group
    without type captures, the four probes per target decide all combinations
    of requests, even if a target has more than one possible result. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono

namespace Independent
variable {g : Scc.Group} {x : Scc.Output}

def trimmed (g : Scc.Group) (x : Scc.Output) : Scc.Output :=
  {x with exports := Scc.Online.reuse g x}

theorem trimmed_eq (ok : Scc.Online.infer g = some x) (r) :
    available (trimmed g x) r = available x r := by
  apply Bool.eq_iff_iff.mpr
  rw [available_exact ok,available,Option.isSome_iff_exists]
  exact Scc.Online.reuse_solve_exact ok _

private theorem move (p : Scc.Program) (closed : p.captured = []) (ρ τ i s) :
    Admits p ρ i s ↔ Admits p τ i s := by
  have ty : Named.eval ρ s.ty = Named.eval τ s.ty := by
    obtain ⟨a,b⟩ := s
    cases a <;> cases b <;> rfl
  unfold Admits
  rw [ty]
  exact exists_congr fun _ =>
    and_congr_left' (Scc.Program.captured_eq (by simp [closed]))

theorem all_profiles (ok : Scc.Online.infer g = some x) (closed : g.captured = []) (r : Route) (ρ) :
    Scc.Online.Meets g (requests r) ρ ↔ ∀ d ∈ r, d.2 ∈ profile x d.1 := by
  constructor
  · intro h d mem
    exact List.mem_filter.mpr ⟨exhaustive _,available_subset ok
      (List.cons_subset.mpr ⟨mem,List.nil_subset _⟩) ((available_exact ok _).mpr ⟨ρ,h⟩)⟩
  · intro all
    obtain ⟨steps,run⟩ := (Scc.Online.infer_exact _ _).mp ok
    obtain ⟨⟨_,valid⟩,_⟩ := (Scc.Program.infer_exact _ _).mp run
    refine ⟨x.plan,steps,(meets ..).mpr ⟨Scc.Program.valid_all
      ((steps.valid _).mp valid) closed ρ,?_⟩⟩
    intro d mem
    obtain ⟨τ,plan,resolved,hit⟩ :=
      (available_exact ok [d]).mp (List.mem_filter.mp (all _ mem)).2
    rw [← steps.unique resolved] at hit
    exact (move _ closed τ ρ _ _).mp (((meets ..).mp hit).2 d (.head _))

def permits (t : Profiles) (r : Route) := r.all fun d => decide (d.2 ∈ offered t d.1)

def prepare (g : Scc.Group) (x : Scc.Output) (is : List Nat) :=
  survey (trimmed g x) .empty is

theorem prepare_eq (ok : Scc.Online.infer g = some x) {is i} (hit : i ∈ is) :
    offered (prepare g x is) i = profile x i := by
  rw [prepare,offered,survey_read,Index.read_empty,Option.none_or,ite_eq_left hit]
  change profile (trimmed g x) i = _
  unfold profile
  exact List.filter_congr fun _ _ => trimmed_eq ok _

theorem permits_exact (ok : Scc.Online.infer g = some x) (closed : g.captured = [])
    {is r} (cover : r.map Prod.fst ⊆ is) (ρ) :
    permits (prepare g x is) r = true ↔ Scc.Online.Meets g (requests r) ρ := by
  rw [all_profiles ok closed]
  simp only [permits,List.all_eq_true,decide_eq_true_eq]
  apply forall_congr'
  intro d
  apply forall_congr'
  intro e
  rw [prepare_eq ok (cover (List.mem_map.mpr ⟨_,e,rfl⟩))]

theorem permits_eq (ok : Scc.Online.infer g = some x) (closed : g.captured = [])
    {is r} (cover : r.map Prod.fst ⊆ is) :
    permits (prepare g x is) r = available x r := by
  apply Bool.eq_iff_iff.mpr
  rw [available_exact ok]
  exact ⟨fun h => ⟨fun _ => .any,(permits_exact ok closed cover _).mp h⟩,
    fun ⟨ρ,m⟩ => (permits_exact ok closed cover ρ).mpr m⟩

theorem profile_bound (g x) (is : List Nat) :
    (queries (trimmed g x) is).length ≤ 4 * is.eraseDups.length :=
  queries_le _ _ _ (fun _ h => List.mem_eraseDups.mpr h)

end Independent
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
