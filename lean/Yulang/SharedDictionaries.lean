import Yulang.QualifiedExecution

/-! In a fixed assignment and catalog, requesting several dictionaries at
once preserves the complete entry for each reachable goal, including
failures. Only evidence is shared. Callers keep their own uses of it. -/
namespace Yulang.UnifiedInference.DictionaryParameters

open Roles (Goal Subst argsSize)
open FieldInference (Layout shapes)
open OperationalTyping (Env)
open PartialEvaluation (Result)

variable {n : Nat} {Key Atom α : Type}
variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

theorem supply_congr {Γ : List Layout} (left right : Cache δ) (θ : Subst)
    (env : Env (Result n Key Atom) (shapes Γ)) (qs : List Goal)
    (agree : ∀ q ∈ qs, left (q.subst θ) = right (q.subst θ)) :
    supply δ left θ env qs = supply δ right θ env qs := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    rw [supply, supply, agree q (.head _), ih (fun x hx => agree x (.tail _ hx))]

variable [DecidableEq Key] (cat : Catalog δ α) (k : Nat)

theorem evaluate_congr (left right : Cache δ) (g : Goal)
    (agree : ∀ c ∈ children δ σ g, left c = right c) :
    evaluate δ σ cat k left g = evaluate δ σ cat k right g := by
  unfold evaluate
  split
  · rename_i i hit
    split
    · rfl
    rename_i out _
    have eq := supply_congr (Γ := out.layouts) δ left right (premises i g) out.env i.constraints
      (fun q h => agree _ (by
        unfold children
        rw [hit]
        exact List.mem_map_of_mem h))
    rw [eq]
  · rfl

/-- An entry in any ordered, closed schedule satisfies the same equation.
Every child lies strictly earlier in the evaluation order, even for a
repeated requirement or two paths to the same subgoal. -/
theorem build_unfold (gs : List Goal)
    (ordered : gs.Pairwise (fun a b => before a b = true))
    (closed : Closed δ σ gs) (g : Goal) (mem : g ∈ gs) :
    build δ σ cat k gs g = evaluate δ σ cat k (build δ σ cat k gs) g := by
  induction gs with
  | nil => contradiction
  | cons h rest ih =>
    obtain ⟨largest, sorted⟩ := List.pairwise_cons.mp ordered
    have earlier (q) (m : q ∈ h :: rest) (le : argsSize q.args ≤ argsSize h.args)
        (c) (child : c ∈ children δ σ q) : c ∈ rest ∧ h ≠ c := by
      have lt := Nat.lt_of_lt_of_le (smaller δ σ q c child) le
      have ne : h ≠ c := by intro eq; subst c; exact Nat.lt_irrefl _ lt
      exact ⟨(List.mem_cons.mp (closed q m c child)).resolve_left (Ne.symm ne), ne⟩
    have le : argsSize g.args ≤ argsSize h.args := by
      rcases List.mem_cons.mp mem with rfl | m
      · exact Nat.le_refl _
      · exact of_decide_eq_true (largest _ m)
    have same := evaluate_congr δ σ cat k (build δ σ cat k rest)
      (build δ σ cat k (h :: rest)) g (fun c hc => by
        simp only [build, dite_eq_right (earlier g mem le c hc).2])
    rw [← same]
    by_cases eq : h = g
    · subst g
      simp [build]
    · simpa only [build, dite_eq_right eq] using ih sorted
        (fun q m c hc => (earlier q (.tail _ m) (of_decide_eq_true (largest q m)) c hc).1)
        ((List.mem_cons.mp mem).resolve_left (Ne.symm eq))

theorem instantiate_unfold (roots : List Goal) (g : Goal) (reach : Reachable δ σ roots g) :
    instantiate δ σ roots cat k g = evaluate δ σ cat k (instantiate δ σ roots cat k) g := by
  have order := List.pairwise_mergeSort (le := before)
    (by simp only [before, decide_eq_true_eq]; intro a b c h e; exact Nat.le_trans e h)
    (by simp only [before, Bool.or_eq_true, decide_eq_true_eq]; intro a b; exact Nat.le_total _ _)
    (closure δ σ roots)
  apply build_unfold δ σ cat k _ order
  · intro q m c child
    exact List.mem_mergeSort.mpr (closure_closed δ σ roots q (List.mem_mergeSort.mp m) c child)
  · exact List.mem_mergeSort.mpr ((closure_exact δ σ roots g).mpr reach)

theorem shared_entry (xs ys : List Goal) (g : Goal)
    (x : Reachable δ σ xs g) (y : Reachable δ σ ys g) :
    instantiate δ σ xs cat k g = instantiate δ σ ys cat k g := by
  rw [instantiate_unfold δ σ cat k xs g x, instantiate_unfold δ σ cat k ys g y]
  apply evaluate_congr
  intro c hc
  exact shared_entry xs ys c (.child x hc) (.child y hc)
termination_by argsSize g.args
decreasing_by exact smaller δ σ g c hc

end Yulang.UnifiedInference.DictionaryParameters

namespace Yulang.UnifiedInference.QualifiedExecution

open DictionaryParameters
open FieldInference (Layout shapes)
open OperationalTyping (Env)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)
open Roles (Goal)

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]
variable (δ : Decls n Key Atom) (Γ : List Layout) (out : Artifact δ Γ α)
  (σ : Assignment n Key α) (env : Env (Result n Key Atom) (shapes Γ))

/-- Additional roots share a single closure. The client still receives
its arguments in the original order, including repeated positions. -/
def runShared (other : List Goal) (k : Nat) :
    Option (Result n Key Atom out.client.layout.shape) := do
  let table := instantiate δ σ (other ++ out.requires) out.methods k
  let args ← supply δ table σ.nominal env out.requires
  return RecursiveExecution.run k args out.client.code

theorem runShared_eq (other : List Goal) (k : Nat) :
    runShared δ Γ out σ env other k = run δ Γ out σ env k := by
  simp only [runShared, run]
  rw [supply_congr δ (instantiate δ σ (other ++ out.requires) out.methods k)
    (instantiate δ σ out.requires out.methods k) σ.nominal env out.requires
    (fun q m => shared_entry δ σ out.methods k _ _ _ (.root q (List.mem_append_right _ m))
      (.root q m))]

theorem shared_sound (p : OperationPackets.Protocol Key Atom α)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom)
    (c : CoreComp n Key) (depth : Nat) (other : List Goal)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    (∀ k, ∃ x, runShared δ Γ out σ env other k = some x ∧
      RecursiveExecution.Prefix (p.eval σ.outer) c depth x) ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    RecursiveExecution.LinkedDecls δ.core := by
  simp only [runShared_eq]
  exact sound δ p Γ ctx src out σ c env depth valid ok typed inputs

end Yulang.UnifiedInference.QualifiedExecution
