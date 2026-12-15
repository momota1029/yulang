import Yulang.SignedHandler

/-! §6.3. A closed nominal input is an ordinary nullary constructor.
The identity of that constructor survives substitution, unlike a head
parameter. Support for a group is pointwise in the selected format. -/
namespace Yulang.UnifiedInference.RoleInputs
open Roles RoleDictionaries

structure Need where
  role : Nat
  receiver : Nat
  key : Nat

def Need.goal (n : Need) : Goal :=
  ⟨n.role, [.var n.receiver, .app n.key []]⟩

def rule (role owner key id : Nat) (vars : List Nat) (needs : List Need) : Impl :=
  ⟨role, [.app owner (vars.map Term.var), .app key []], needs.map Need.goal, id⟩

variable {role owner key id : Nat} {vars : List Nat} {needs : List Need}

private theorem occurs (v : Nat) (xs : List Nat) :
    0 < argsOccurrences v (xs.map Term.var) ↔ v ∈ xs := by
  induction xs with
  | nil => simp [argsOccurrences]
  | cons a xs ih =>
    by_cases h : v = a
    · subst a
      simp [argsOccurrences, Term.occurrences]
      omega
    · simp [argsOccurrences, Term.occurrences, h, ih]

/-- No measure supplied by a caller. In particular any number of children
can use the same format, including one different from the parent key. -/
theorem wellFormed_iff :
    (rule role owner key id vars needs).WellFormed ↔ ∀ n ∈ needs, n.receiver ∈ vars := by
  constructor
  · intro wf n h
    have count := (wf n.goal (List.mem_map_of_mem h)).2 n.receiver
    simp only [rule, Need.goal, argsOccurrences, Term.occurrences] at count
    exact (occurs _ _).mp (by simp at count; omega)
  · intro ok c h
    obtain ⟨n, hn, rfl⟩ := List.mem_map.mp h
    have member := ok n hn
    constructor
    · simp only [rule, Need.goal, argsSize, Term.size]
      cases vars with
      | nil => contradiction
      | cons x xs => simp [argsSize, Term.size]; omega
    · intro v
      have positive := (occurs n.receiver vars).mpr member
      by_cases eq : v = n.receiver <;>
        simp [rule, Need.goal, argsOccurrences, Term.occurrences, eq] <;> omega

def child (σ : Subst) (n : Need) : Goal :=
  ⟨n.role, [σ n.receiver, .app n.key []]⟩

/-- The resolver checks every requirement at its declared key; a
successful sibling cannot supply an absent implementation. -/
theorem resolve_iff (env : List Impl) (wf : WellFormed env) (g : Goal)
    (unique : candidates env g = [rule role owner key id vars needs]) :
    resolve env wf g = .resolved ↔
      ∀ n ∈ needs, resolve env wf (child (matchingSubst
        (rule role owner key id vars needs).head g.args) n) = .resolved := by
  rw [resolve_one _ _ _ _ unique, combine_eq_resolved]
  simp only [rule, List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  simp [Need.goal, Goal.subst, substArgs, Term.subst, child]

open OperationalTyping InfiniteOperationalCorrespondence
open FieldInference (Layout Program Artifact shapes)
open RecursiveEffects (SchemeEnv)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]

/-- The compiled program and every looked-up dictionary, including
unused requirements. The caller does not provide a dictionary tree. -/
theorem sound (δ : CompanionInference.Decls n Key Atom) (Γ : List Layout)
    (ctx : SchemeEnv Key (Fin n) α) (src : Program n Key Atom)
    (out : Artifact n Key Atom Γ α) (ρ : α → CoreComp n Key) (c : CoreComp n Key)
    (env : Env (Tree n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : CompanionInference.ValidDecls δ)
    (ok : CompanionInference.infer δ src Γ ctx = some out)
    (typed : Instance out.scheme ρ c) (inputs : EnvRel ctx ρ env) :
    SafePrefix c depth (SignedHandler.run env out.code) ∧
    let d := CompanionInference.roles δ
    ∀ index h, (MethodInference.declarations d).lookup index = some h →
      ∃ g, d.references index = some g ∧ MethodInference.Linked d g h ∧
        ∀ r o k i vs ns, candidates d.visible.cores g = [rule r o k i vs ns] →
          ∀ req ∈ ns, Derives d.visible.cores
            (child (matchingSubst (rule r o k i vs ns).head g.args) req) := by
  refine ⟨SignedHandler.companion_sound δ Γ ctx src out ρ c env depth valid ok typed inputs, ?_⟩
  intro d index h lookup
  obtain ⟨g, ref, selected⟩ := Option.bind_eq_some_iff.mp lookup
  obtain ⟨resolved, linked⟩ := MethodInference.dispatch_evidence d g h selected
  refine ⟨g, ref, linked, ?_⟩
  intro r o k i vs ns unique req member
  have sub := (resolve_iff _ _ _ unique).mp resolved req member
  exact (buildResolved d.visible.cores d.decreasing _ sub).derives

end Yulang.UnifiedInference.RoleInputs
