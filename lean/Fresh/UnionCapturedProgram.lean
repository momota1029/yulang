import Fresh.UnionCapturedImage

/-! One measured compilation. Count worklist pops separately for
    initialization and SCC propagation, including failed checks. -/
namespace Fresh.Interval.UnionFlow.Captured

structure Report where
  file : Option File
  initialization : Nat
  propagation : Nat

def produce (p : Layout) (d : Defs) : Report :=
  if p.check then
    let m := p.expand d
    let (ordered,cost) := Capture.sweep m [] p.jobs
    if ordered && m.deps.closed then
      let (bank,pops) := measure m.defs empty m.groups
      ⟨bank.bind (finish p d),cost,pops⟩
    else ⟨none,cost,0⟩
  else ⟨none,0,0⟩

theorem measured (p d) :
    let m := p.expand d
    let out := produce p d
    out.file = compile p d ∧
    out.initialization ≤ Capture.roots m p.jobs + m.deps.calls.length ∧
    out.propagation ≤ budget m.defs m.groups := by
  let m := p.expand d
  have work := Capture.cost m p.jobs
  have counts := UnionFlow.measured m.defs empty m.groups
  change (produce p d).file = _ ∧ (produce p d).initialization ≤ _ ∧ (produce p d).propagation ≤ _
  simp only [produce,compile,Capture.check,Specialize.analyze]
  cases wf : p.check with
  | false => simp
  | true =>
    by_cases step : (Capture.sweep (p.expand d) [] p.jobs).1 = true
    · by_cases closed : (p.expand d).deps.closed = true
      · simp [step,closed]
        exact ⟨congrArg (fun x => Option.bind x (finish p d)) counts.1,work,counts.2⟩
      · simpa [step,closed,Capture.Calls.deps] using work
    · simpa [step,Capture.Calls.deps] using work

/-- A reader is a singleton even when its clients recurse. Its budget
    is paid once per range, not once per use of the range. -/
theorem reader_cost {p : Layout} {d : Defs} {i : Nat} {r : ListSpan}
    (ok : p.Valid) (order : Capture.Ordered (p.expand d) p.jobs)
    (found : p.lookup i = some r) (hi : i ∈ (p.expand d).names) (prev : Bank) :
    let m := p.expand d
    (checkGroup m.defs prev (m.deps.members i)).2 ≤ 132 * r.count + 199 := by
  let m := p.expand d
  have only := (isolated ok order found hi).2
  have one : m.deps.members i = [i] := by
    have nd : (m.deps.members i).Nodup :=
      List.Pairwise.filter _ (Scc.Program.distinct (fun _ => 1) m.names).1
    have mem := Scc.Program.self (p := m.deps) hi
    change i ∈ m.deps.members i at mem
    change ∀ j ∈ m.deps.members i, i = j at only
    cases eq : m.deps.members i with
    | nil => rw [eq] at mem; contradiction
    | cons j js =>
      rw [eq] at only nd
      obtain ⟨rfl,rest⟩ := List.forall_mem_cons.mp only
      cases js with
      | nil => rfl
      | cons k ks =>
        have eq' := rest k (.head _)
        subst k
        exact False.elim ((List.nodup_cons.mp nd).1 (.head _))
  have body : m.defs i = reader r := (mapped ok found).2
  change (checkGroup m.defs prev (m.deps.members i)).2 ≤ _
  rw [one]
  refine Nat.le_trans (per_group ..) ?_
  simp [allowance,volume,body,reader,Expr.nodes,ListSpan.slots]
  omega

structure Guarantees (p : Layout) (d : Defs) (out : Report) : Prop where
  principal : ∀ t, Typing p d t ↔ ∃ file, out.file = some file ∧ ∀ k ∈ file.returns, t k
  initialization : out.initialization ≤ Capture.roots (p.expand d) p.jobs +
    (p.expand d).deps.calls.length
  propagation : out.propagation ≤ budget (p.expand d).defs (p.expand d).groups
  storage : ∀ file, out.file = some file →
    file.layout = p ∧ file.code.bodies.map Prod.fst = List.range p.limit ∧
    file.code.instructions ≤ 3 * volume d (List.range p.limit) + p.limit ∧
    file.code.operands ≤ atoms.length * (p.physical d).deps.calls.length
  execution : ∀ file, out.file = some file → ∀ n,
    file.execute n = some (evaluate p d n) ∧
    (evaluate p d n).Safe (fun k => k ∈ file.returns)

theorem verified (p d) : Guarantees p d (produce p d) where
  principal := by rw [(measured p d).1]; exact typing_exact p d
  initialization := (measured p d).2.1
  propagation := (measured p d).2.2
  storage := by rw [(measured p d).1]; exact fun _ h => storage h
  execution := by rw [(measured p d).1]; exact fun _ h => end_to_end h

end Fresh.Interval.UnionFlow.Captured
