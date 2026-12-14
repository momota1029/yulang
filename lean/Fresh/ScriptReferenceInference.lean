import Fresh.ScriptReferences
import Fresh.IntervalComponentSolver

/-! Connect lexical reads to component inference. The typing relation
    quantifies over sites, including unused definitions and defaults.
    An external use may choose a fresh instance. A cycle shares one
    assignment. No SCC partition or call list is supplied. -/
namespace Fresh.ScriptReferences.Source
open Interval Interval.Scc Effect.ScriptRows.Modules
open Named (eval)

variable (p : Source)

def Inside (i j : Nat) :=
  j ∈ p.code.map Prod.fst ∧ p.Path i j ∧ p.Path j i

def signature (i : Nat) : Named.Term := .arr (p.arg i) (.var i)

def Needs (i : Nat) (Γ : Context) (σ : Named.Env) (s : Site) (target : Nat) :=
  let expected := eval σ (.arr s.arg s.out)
  (p.Inside i target ∧ Center.Le p.variance (eval σ (p.signature target)) expected) ∨
  (¬p.Inside i target ∧ ∃ t, Γ target σ t ∧ Center.Le p.variance t expected)

def At (p : Source) : Nat → Context
  | 0 => fun _ _ _ => False
  | n+1 => fun i ρ t => i ∈ p.code.map Prod.fst ∧ ∃ σ : Named.Env,
      (∀ k ∈ p.captured, σ k = ρ k) ∧
      (∀ j, p.Inside i j → Center.Satisfies p.variance (p.bounds j) σ) ∧
      (∀ j s d, p.Inside i j → p.Reads j s → Points d s.ref → p.Needs i (p.At n) σ s d) ∧
      t = eval σ (p.signature i)

def WellScoped := ∀ i s, p.Reads i s → ∃ d ∈ p.code.map Prod.fst, Points d s.ref

def Meets (qs : Requests) (ρ : Named.Env) :=
  (p.WellScoped ∧ ∀ i ∈ p.code.map Prod.fst, ∃ t n, p.At n i ρ t) ∧
  ∀ q ∈ qs, ∃ t, (∃ n, p.At n q.1 ρ t) ∧ Center.Le p.variance t (eval ρ q.2)

theorem scope_exact : (p.checked = true ∧ p.program.Closed) ↔ p.WellScoped := by
  rw [checked_exact]
  constructor
  · rintro ⟨ok,closed⟩ i s m
    obtain ⟨d,hit⟩ := ok i s m
    have h := closed ⟨i,d,s.arg,s.out⟩
      ((p.linked _).mpr ⟨s,m,hit,rfl,rfl⟩)
    exact ⟨d,h.2,hit⟩
  · intro ok
    constructor
    · intro i s m
      obtain ⟨d,_,hit⟩ := ok i s m
      exact ⟨d,hit⟩
    · intro c mem
      obtain ⟨s,read,hit,_,_⟩ := (p.linked c).mp mem
      obtain ⟨d,decl,h⟩ := ok _ _ read
      have eq := Option.some.inj (((target_exact s d).mpr h).symm.trans
        ((target_exact s c.target).mpr hit))
      obtain ⟨e,b,_⟩ := read
      exact ⟨List.mem_map.mpr ⟨_,b,rfl⟩,eq ▸ decl⟩

theorem inside (i j : Nat) : p.program.Inside i j ↔ p.Inside i j := by
  rw [← Program.members_exact, p.members]
  rfl

theorem checks (i : Nat) (Γ : Context) (σ : Named.Env) :
    p.program.Checks i Γ σ ↔
      (∀ j, p.Inside i j → Center.Satisfies p.variance (p.bounds j) σ) ∧
      (∀ j s d, p.Inside i j → p.Reads j s → Points d s.ref → p.Needs i Γ σ s d) := by
  simp only [Program.Checks,inside,linked,Program.Accepts,Needs]
  apply and_congr_right
  intro _
  constructor
  · intro h j s d mem read hit
    exact h ⟨j,d,s.arg,s.out⟩ ⟨s,read,hit,rfl,rfl⟩ mem
  · rintro h ⟨j,d,arg,out⟩ ⟨s,read,hit,rfl,rfl⟩ mem
    exact h _ _ _ mem read hit

theorem derivations (n : Nat) : p.program.At n = p.At n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext i ρ t
    apply propext
    rw [Program.At,At,ih]
    simp only [checks,and_assoc]
    rfl

def infer : Option Exports := if p.checked then p.program.infer else none
def solve (qs : Requests) := p.infer.bind fun exports => exports.solve qs

theorem same_inference (f : String → String) :
    ({p with code := p.code.map fun (i,e) => (i,e.relabel f)} : Source).infer = p.infer := by
  unfold infer
  rw [invariant]
  have same : ({p with code := p.code.map fun (i,e) => (i,e.relabel f)} : Source).sites = p.sites := by
    simp [sites,List.flatMap_map,labels]
  unfold checked
  rw [same]

theorem meets (qs : Requests) (ρ : Named.Env) :
    (p.checked = true ∧ p.program.Meets qs ρ) ↔ p.Meets qs ρ := by
  simp only [Meets,← scope_exact,Program.Meets,Program.Valid,Program.Instance,derivations,and_assoc]
  rfl

/-- The same environment must support all declarations and all
    requests. Missing or ambiguous free references reject the file. -/
theorem principal (qs : Requests) (ρ : Named.Env) :
    (∃ x, p.infer = some x ∧ (x.query qs).Sat x.variance ρ) ↔ p.Meets qs ρ := by
  rw [← meets,← Program.principal]
  unfold infer
  split <;> simp_all

theorem sound {qs : Requests} {ρ : Named.Env} (h : p.solve qs = some ρ) :
    p.Meets qs ρ := by
  obtain ⟨x,built,ok⟩ := Option.bind_eq_some_iff.mp h
  exact (p.principal qs ρ).mp ⟨x,built,Exports.sound ok⟩

theorem complete (qs : Requests) :
    (∃ ρ, p.solve qs = some ρ) ↔ ∃ ρ, p.Meets qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩
    exact ⟨ρ,p.sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨x,built,valid⟩ := (p.principal qs ρ).mpr h
    rw [solve,built,Option.bind_some]
    exact (Exports.solve_exact _ _).mpr ⟨ρ,valid⟩

end Fresh.ScriptReferences.Source
