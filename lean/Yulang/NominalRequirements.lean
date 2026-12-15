import Yulang.BindingClauses
import Yulang.AssociatedOutputs

/-! §6.3. A nullary nominal upper bound on the associated result
is checked after input selection. The same constraint may be supplied
by a written premise, by the body or by both. -/
namespace Yulang.UnifiedInference.QualifiedExecution.NominalRequirements

open DictionaryParameters
open Roles (Term Goal AssocDerives assocValue)

mutual
  private def termHash : Term → UInt64
    | .var i => hash i
    | .app k ts => mixHash (hash k) (argsHash ts)
  private def argsHash : List Term → UInt64
    | [] => 0
    | t :: ts => mixHash (termHash t) (argsHash ts)
end

local instance : Hashable Goal := ⟨fun g => mixHash (hash g.role) (argsHash g.args)⟩

abbrev Cap := Goal × Nat
abbrev Table := Std.HashMap Goal Nat

/-- Keys do not contain the requested output. A collision must agree
on the declaration identity, regardless of the fields in its layout. -/
def merge : List Cap → Option Table
  | [] => some ∅
  | (g,k) :: tail => do
    let t ← merge tail
    if t[g]?.getD k = k then some (t.insert g k) else none

theorem merge_exact {xs : List Cap} {t : Table} (h : merge xs = some t) (g : Goal) (k : Nat) :
    t[g]? = some k ↔ (g,k) ∈ xs := by
  induction xs generalizing t with
  | nil => simp [merge] at h; subst t; simp
  | cons x xs ih =>
    obtain ⟨a,b⟩ := x
    rw [merge] at h
    obtain ⟨m, built, last⟩ := Option.bind_eq_some_iff.mp h
    split at last
    · rename_i agree
      cases Option.some.inj last
      rw [Std.HashMap.getElem?_insert, List.mem_cons, ← ih built]
      by_cases eq : a = g
      · subst a
        cases found : m[g]? <;> simp [found] at agree ⊢
        all_goals grind
      · simp [eq, Ne.symm eq]
    · contradiction

theorem merge_complete (xs : List Cap) (f : Goal → Term)
    (sat : ∀ g k, (g,k) ∈ xs → f g = .app k []) : ∃ t, merge xs = some t := by
  induction xs with
  | nil => exact ⟨∅, rfl⟩
  | cons x xs ih =>
    obtain ⟨g,k⟩ := x
    obtain ⟨t,h⟩ := ih (fun a b m => sat a b (.tail _ m))
    have same : t[g]?.getD k = k := by
      cases old : t[g]? with
      | none => rfl
      | some j =>
        have e := (sat g j (.tail _ ((merge_exact h g j).mp old))).symm.trans (sat g k (.head _))
        exact (Term.app.inj e).1
    exact ⟨t.insert g k, by simp [merge, h, same]⟩

def project (roots : List Goal) (xs : List Cap) : Option Table :=
  let keys := Std.HashSet.ofList roots
  if xs.all (fun x => keys.contains x.1) then merge xs else none

def accepts (t : Table) (answer : Goal → Term) : Bool :=
  t.toList.all (fun x => decide (answer x.1 = .app x.2 []))

theorem project_exact (roots : List Goal) (xs : List Cap) (answer : Goal → Term) :
    (∃ t, project roots xs = some t ∧ accepts t answer = true) ↔
      ∀ g k, (g,k) ∈ xs → g ∈ roots ∧ answer g = .app k [] := by
  have active : (xs.all fun x => (Std.HashSet.ofList roots).contains x.1) = true ↔
      ∀ g k, (g,k) ∈ xs → g ∈ roots := by
    simp [List.all_eq_true]
  simp only [project, accepts, List.all_eq_true, Prod.forall,
    Std.HashMap.mem_toList_iff_getElem?_eq_some, decide_eq_true_eq]
  constructor
  · rintro ⟨t,h,good⟩ g k m
    split at h
    · rename_i ha
      exact ⟨active.mp ha g k m, good g k ((merge_exact h g k).mpr m)⟩
    · contradiction
  · intro ok
    obtain ⟨t,h⟩ := merge_complete xs answer (fun g k m => (ok g k m).2)
    exact ⟨t, by simp [h]; exact fun g k m => (ok g k m).1,
      fun g k found => (ok g k ((merge_exact h g k).mp found)).2⟩

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (vars : BindingClauses.Binders)
    (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (ds : List BindingClauses.Demand) (src : Source n Key Atom)

/-- Projection precedes substitution. At use sites distinct symbolic
inputs can select the same dictionary. All their caps still apply. -/
theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (xs : List Cap) (valid : ValidDecls δ)
    (ok : BindingClauses.elaborate δ vars p Γ ctx ds src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧ RecursiveExecution.LinkedDecls δ.core ∧
    ((∃ t, project out.requires xs = some t ∧
        accepts t (fun g => σ.output (g.subst σ.nominal)) = true) ↔
      ∀ g k, (g,k) ∈ xs →
        (g ∈ src.requires ∨ ∃ d ∈ ds, BindingClauses.requirement δ vars d = some g) ∧
        AssocDerives (scope δ σ) δ.core.roles.roles (g.subst σ.nominal)
          (δ.core.roles.result g.role) (.app k [])) := by
  obtain ⟨safe, linked, roots, resolved, _⟩ :=
    BindingClauses.sound δ vars p Γ ctx ds src out σ c env depth valid ok typed inputs
  refine ⟨safe, linked, ?_⟩
  rw [project_exact]
  apply forall_congr'; intro g
  apply forall_congr'; intro k
  apply forall_congr'; intro _
  rw [← roots]
  apply and_congr_right
  intro mem
  let q := g.subst σ.nominal
  obtain ⟨r, answer, unique, _⟩ := resolved q (.root g mem)
  constructor
  · intro e
    have closed := (RoleConstraints.resolve_exact _ (decreasing δ σ) q).mpr r
    obtain ⟨i, _, member, sel, exact, _⟩ :=
      Outputs.exact_selection _ _ _ (scope_valid δ σ valid) q closed
    apply (exact _ _).mp
    rw [← Roles.assoc_independent_of_constraints _ _ _ _ _ closed i member sel]
    exact answer.trans (congrArg some e)
  · exact fun h => (unique _ h).symm

end Yulang.UnifiedInference.QualifiedExecution.NominalRequirements
