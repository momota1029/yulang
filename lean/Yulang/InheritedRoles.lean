import Fresh.UnionReach
import Yulang.BindingClauses

/-! Same-input role prerequisites (§6.3). A role edge does not
invoke a method or identify its outputs with the child's outputs.
Cycles add finitely many dictionary slots before inference. -/
namespace Yulang.UnifiedInference.QualifiedExecution.InheritedRoles

open Fresh.Components (Graph Path)
open Fresh.Interval.UnionFlow (reach path)
open Roles (Goal)
open DictionaryParameters
open FieldInference (Layout)
open BindingClauses (shift additional union_exact)

variable {n : Nat} {Key Atom α : Type}

def parents (edges : Graph) (gs : List Goal) : List Goal :=
  gs.flatMap fun g => (reach edges [g.role]).map fun r => ⟨r, g.args⟩

def requirements (edges : Graph) (gs : List Goal) :=
  gs ++ additional gs (parents edges gs)

theorem exact (edges : Graph) (gs : List Goal) (q : Goal) :
    q ∈ requirements edges gs ↔ ∃ g ∈ gs, Path edges g.role q.role ∧ q.args = g.args := by
  rw [requirements, union_exact]
  constructor
  · rintro (h|h)
    · exact ⟨q, h, .refl, rfl⟩
    obtain ⟨g, member, h⟩ := List.mem_flatMap.mp h
    obtain ⟨r, reach, rfl⟩ := List.mem_map.mp h
    exact ⟨g, member, by simpa [path] using reach, rfl⟩
  · rintro ⟨g, member, route, same⟩
    right
    exact List.mem_flatMap.mpr ⟨g, member, List.mem_map.mpr
      ⟨q.role, by simpa [path] using route, by simp [← same]⟩⟩

variable [DecidableEq Key] (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (edges : Graph) (src : Source n Key Atom)

def elaborate : Option (Artifact δ Γ α) :=
  let extras := additional src.requires (parents edges src.requires)
  match shift extras.length src.requires.length src.body with
  | none => none
  | some body => infer δ p Γ ctx ⟨src.requires ++ extras, body⟩

theorem sound (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : OperationalTyping.Env (PartialEvaluation.Result n Key Atom) (FieldInference.shapes Γ))
    (depth : Nat) (valid : ValidDecls δ)
    (ok : elaborate δ p Γ ctx edges src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧ RecursiveExecution.LinkedDecls δ.core ∧
    (∀ q, q ∈ out.requires ↔ ∃ g ∈ src.requires, Path edges g.role q.role ∧ q.args = g.args) ∧
    (∀ q, Reachable δ σ out.requires q → Resolved δ σ q) ∧
    (∀ g ∈ src.requires, ∀ r, Path edges g.role r →
      Resolved δ σ ((⟨r,g.args⟩ : Goal).subst σ.nominal)) := by
  simp only [elaborate] at ok
  split at ok
  · contradiction
  rename_i body _
  have checked := ok
  let qs := requirements edges src.requires
  obtain ⟨safe, resolved, linked⟩ := QualifiedExecution.sound δ p Γ ctx ⟨qs,body⟩ out σ c env
    depth valid checked typed inputs
  have same : out.requires = qs := by
    unfold infer at checked
    obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp checked
    obtain ⟨_, _, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    rfl
  refine ⟨safe, linked, same.symm ▸ exact edges src.requires, same.symm ▸ resolved, ?_⟩
  intro g member r route
  exact resolved _ (.root _ ((exact edges src.requires _).mpr ⟨g, member, route, rfl⟩))

end Yulang.UnifiedInference.QualifiedExecution.InheritedRoles
