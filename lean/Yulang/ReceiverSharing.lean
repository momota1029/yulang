import Yulang.ClosedReceivers

/-! Within one selection wave, a nullary constructor identifies its
whole receiver. Keep the occurrence for any other receiver. This key
never identifies the code or the value supplied to a method. -/
namespace Yulang.UnifiedInference.QualifiedExecution.Receivers.Sharing
open Roles (Goal Term)
open DictionaryParameters

def receiver (t : Table) (slot : Nat) : Nat ⊕ Nat :=
  match t[slot]? with
  | some ⟨.app h [], _⟩ => .inl h
  | _ => .inr slot

def key (t : Table) (d : Demand) :=
  (receiver t d.receiver, d.role, d.args)

private theorem same_cell (t : Table) (i j : Nat) (h : receiver t i = receiver t j) :
    (t[i]?).map Cell.term = (t[j]?).map Cell.term := by
  unfold receiver at h
  split at h <;> split at h <;> simp_all

theorem exact (t : Table) (a b : Demand) (h : key t a = key t b) :
    requirement t a = requirement t b := by
  simp only [key, Prod.mk.injEq] at h
  have same := same_cell t _ _ h.1
  unfold requirement
  cases x : t[a.receiver]? <;> cases y : t[b.receiver]? <;>
    simp_all [Option.bind]

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (σ τ : Assignment n Key α) (c c' : InfiniteOperationalCorrespondence.CoreComp n Key)

/-- A hit between reachable requests in the same scope preserves both
associated outputs. The receiver table need not be injective. -/
theorem coherent_hit (valid : ValidDecls δ) (scope_eq : scope δ σ = scope δ τ)
    (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (typed' : Instance δ (scheme δ Γ out) τ c')
    (t : Table) (a b : Demand) (same : key t a = key t b)
    (g g' : Goal) (first : requirement t a = some g) (second : requirement t b = some g')
    (left : Reachable δ σ src.requires g) (right : Reachable δ τ src.requires g') :
    σ.output g = τ.output g' ∧ σ.row g = τ.row g' := by
  have eq := exact t a b same
  rw [first, second] at eq
  cases Option.some.inj eq
  exact coherent δ p Γ ctx src out σ c p Γ ctx src out τ c' valid scope_eq
    ok typed ok typed' g left right

end Yulang.UnifiedInference.QualifiedExecution.Receivers.Sharing
