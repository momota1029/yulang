import Fresh.ScalarWork
import Fresh.IntervalProbeCost

/-! From a recursive group and scalar client to a monomorphic program.
    The resolved group supplies both the export schemes for inference
    and the method plan for code generation. -/
namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

structure ScalarProgram where
  body : Client []
  captured : Store
  code : Table
  output : Scalar
  witness : Named.Env

def ScalarProgram.program (p : ScalarProgram) : Program := ⟨[],p.body,p.captured,p.code⟩

variable (ds : Definitions) (s : Store) (b : Link.Uses [])

def scalarModule : Rec.Module := ⟨ds,[],b,s⟩

def resolve := Probe.run ds.group (fun _ h => by contradiction) [] ds.group.dots []

theorem resolve_eq : (resolve ds).result = Scc.Online.infer ds.group :=
  (Probe.infer_bound ds.group (fun _ h => by contradiction)).1

/-- Even sites that remain pending across several rounds read a shared
    lower row. No individual receiver closure is needed for this syntax. -/
theorem resolve_shared :
    ∀ d ∈ (Probe.history ds.group [] ds.group.dots []).flatMap Prod.fst,
      ∃ i, d.receiver = .var i := by
  intro d hit
  have mem := Probe.history_subset ds.group [] ds.group.dots [] hit
  obtain ⟨i,_,body⟩ := List.mem_flatMap.mp mem
  obtain ⟨act,_,site⟩ := List.mem_flatMap.mp body
  cases act <;> simp [Action.dots] at site
  subst d
  exact ⟨_,rfl⟩

theorem resolve_work :
    let xs := Probe.trace ds.group [] ds.group.dots []
    (resolve ds).graphs = xs.length ∧
    (resolve ds).trials = (xs.map Probe.trials).sum ∧
    (resolve ds).trials ≤ (xs.map fun cs => Probe.limit cs.length (nodes cs).length).sum :=
  let cov : ∀ k, ds.group.variance k ≠ .invariant := fun _ h => by contradiction
  let h := Probe.run_trace ds.group cov [] ds.group.dots []
  ⟨h.1,h.2,Probe.total_trials ds.group cov⟩

def direct : Option ScalarProgram := do
  let x ← (resolve ds).result
  let a ← Local.choose ds.group s b x
  let body ← lower b a.route
  return ⟨body,s,assemble ds x.plan,a.output,a.witness⟩

theorem direct_eq :
    (direct ds s b).map ScalarProgram.program = compile (scalarModule ds s b) := by
  let e := scalarModule ds s b
  let l := Local.client ds.group s b
  have eq := Local.select_eq ds.group s b
  rw [← Block.firstResult_eq,Local.select] at eq
  rw [compile,direct,resolve_eq]
  change _ = l.firstResult.bind (generate e)
  cases h : l.firstResult with
  | none =>
    rw [h] at eq
    cases found : Scc.Online.infer ds.group with
    | none => rfl
    | some x =>
      rw [found,Option.bind_some] at eq
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases ok : Local.choose ds.group s b x <;> rw [ok] at eq <;> first | rfl | contradiction
  | some r =>
    have mem := l.firstResult_mem h
    have found : Scc.Online.infer ds.group = some r.group := ((l.inferred _).mp mem).1
    rw [h,found,Option.bind_some] at eq
    rw [found]
    cases ok : Local.choose ds.group s b r.group with
    | none => rw [ok] at eq; contradiction
    | some a =>
      rw [ok] at eq
      have same : a.route = r.route := congrArg Prod.fst (Option.some.inj eq)
      simp only [Option.bind_eq_bind,Option.bind_some,ok,same]
      change Option.map _ ((lower b r.route).bind _) = (lower b r.route).map _
      cases lower b r.route <;> rfl

open Fresh.Effect.Branch.Regular.Nested in
theorem direct_rejected :
    direct ds s b = none ↔
      ¬ ∃ (ρ : Named.Env) (T : Type) (m : Graph 0 T) (v : Ref (scalarModule ds s b).block.size → T),
        ∃ z n row, (scalarModule ds s b).Typed ρ z n m v row := by
  rw [← compile_none,← direct_eq]
  cases direct ds s b <;> simp

end Fresh.Mono
