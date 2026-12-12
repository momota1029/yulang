import Fresh.ScalarCandidate
import Fresh.ScalarExecute

/-! Source to monomorphic code with no enumeration of scalar routes
    when the group has no type captures. The store of captured values
    in the client is unrestricted. -/
namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

def fast (ds : Definitions) (s : Store) (b : Link.Uses []) : Option ScalarProgram := do
  let x ← (resolve ds).result
  let a ← if ds.captured.isEmpty then
      (Local.fastChoice s b ds.group x).map fun v => Local.Choice.mk v.1 v.2 (fun _ => .any)
    else Local.validateFirst s b ds.group x
  let body ← lower b a.route
  return ⟨body,s,assemble ds x.plan,a.output,a.witness⟩

def refresh (ds : Definitions) (p : ScalarProgram) :=
  if ds.captured.isEmpty then {p with witness := fun _ => .any} else p

variable {ds : Definitions} {s : Store} {b : Link.Uses []} {p : ScalarProgram}

theorem fast_eq (ds s b) :
    fast ds s b = (direct ds s b).map (refresh ds) := by
  rw [fast,direct,resolve_eq]
  cases found : Scc.Online.infer ds.group with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,Local.validateFirst_eq s b found]
    by_cases nil : ds.captured.isEmpty = true
    · rw [ite_eq_left nil,Local.fastChoice_eq s b found (List.isEmpty_iff.mp nil)]
      cases Local.choose ds.group s b x with
      | none => rfl
      | some a =>
        simp only [Option.map_some,Option.bind_some,Local.Choice.answer]
        cases lower b a.route <;> simp [refresh,nil]
    · rw [ite_eq_right nil]
      cases Local.choose ds.group s b x with
      | none => rfl
      | some a =>
        simp only [Option.bind_some]
        cases lower b a.route <;> simp [refresh,nil]

theorem fast_program (ds s b) :
    (fast ds s b).map ScalarProgram.program = compile (scalarModule ds s b) := by
  rw [fast_eq,← direct_eq]
  cases direct ds s b <;> cases h : ds.captured.isEmpty <;> simp [refresh,h,ScalarProgram.program]

open Fresh.Effect.Branch.Regular.Nested in
theorem fast_rejected (ds s b) :
    fast ds s b = none ↔
      ¬ ∃ (ρ : Named.Env) (T : Type) (m : Graph 0 T) (v : Ref (scalarModule ds s b).block.size → T),
        ∃ z n row, (scalarModule ds s b).Typed ρ z n m v row := by
  rw [fast_eq,← direct_rejected]
  cases direct ds s b <;> simp

theorem fast_witness (out : fast ds s b = some p) :
    ∃ r ∈ (scalarModule ds s b).infer, r.Offers p.witness ∧
      r.report.answer.types.output = p.output.ref ∧ r.report.remaining = 0 := by
  rw [fast_eq] at out
  obtain ⟨u,orig,rfl⟩ := Option.map_eq_some_iff.mp out
  obtain ⟨r,mem,witness,ty,n⟩ := direct_witness orig
  refine ⟨r,mem,?_⟩
  rw [refresh]
  split
  next nil =>
    refine ⟨?_,ty,n⟩
    rw [Rec.Module.infer,Block.pruned_eq] at mem
    have run : Scc.Online.infer ds.group = some r.group :=
      (((scalarModule ds s b).block.inferred _).mp mem).1
    have closed : ds.group.captured = [] := List.isEmpty_iff.mp nil
    have all := (Independent.all_profiles run closed r.route _).mp
      ((Scc.Online.query_exact run _ _).mp witness)
    exact (Scc.Online.query_exact run _ _).mpr
      ((Independent.all_profiles run closed r.route _).mpr all)
  · exact ⟨witness,ty,n⟩

theorem fast_safe (out : fast ds s b = some p) (depth) :
    (p.run depth).Safe p.output.Accepts := by
  rw [fast_eq] at out
  obtain ⟨u,orig,rfl⟩ := Option.map_eq_some_iff.mp out
  rw [refresh]
  split <;> exact direct_safe orig depth

theorem fast_execution (out : fast ds s b = some p) {r}
    (mem : r ∈ (scalarModule ds s b).infer) (depth) :
    observe (p.run depth) = (scalarModule ds s b).run r depth := by
  rw [fast_eq] at out
  obtain ⟨u,orig,rfl⟩ := Option.map_eq_some_iff.mp out
  rw [refresh]
  split <;> exact direct_execution orig mem depth

end Fresh.Mono
