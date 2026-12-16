import Yulang.RecursiveExecution

/-! A cache scoped to one resolved context. A spine indexes a program in
that context, not an environment of run-time values. Only the scheme is
memoized. No argument, continuation, or instantiation is an entry. -/
namespace Yulang.UnifiedInference.PrefixCache

open RecursiveExecution (Program Ctx Artifact Decls LinkedDecls)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationalTyping (Env)
open FieldInference (Layout shapes)
open OperationPackets (Protocol)

abbrev Spine := List Nat

universe u
variable {S : Type u}

-- The denotation of a finite table. A missing result is never installed.
def step (solve table : Spine → Option S) (k : Spine) : Spine → Option S :=
  match table k with
  | some _ => table
  | none => match solve k with
    | none => table
    | some s => fun j => if j = k then some s else table j

def query (solve : Spine → Option S) (history : List Spine) (k : Spine) : Option S :=
  ((history.foldl (step solve) (fun _ => none)) k).orElse fun _ => solve k

private theorem invariant (solve : Spine → Option S) (history : List Spine)
    (table : Spine → Option S) (ok : ∀ k s, table k = some s → solve k = some s) :
    ∀ k s, history.foldl (step solve) table k = some s → solve k = some s := by
  induction history generalizing table with
  | nil => exact ok
  | cons key rest ih =>
    apply ih
    intro k s
    cases hit : table key with
    | some v => simpa [step, hit] using ok k s
    | none =>
      cases found : solve key with
      | none => simpa [step, hit, found] using ok k s
      | some v =>
        by_cases eq : k = key
        · subst k
          simp [step, hit, found]
        · simpa [step, hit, found, eq] using ok k s

theorem query_exact (solve : Spine → Option S) (history : List Spine) (k : Spine) :
    query solve history k = solve k := by
  unfold query
  cases h : history.foldl (step solve) (fun _ => none) k with
  | none => rfl
  | some s => exact (invariant solve history _ (by simp) k s h).symm

variable {n : Nat} {Key Atom α : Type} [DecidableEq Key]

/-- The same checked signature can be used with independent assignments,
environments and observation depths at every hit. The decoding of a spine
is fixed throughout the history. -/
theorem sound (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key α)
    (decode : Spine → Program n Key Atom) (history : List Spine) (k : Spine)
    (scheme : RecursiveEffects.Scheme Key (Fin n) α)
    (decls : CompanionInference.ValidDecls δ)
    (ok : query (fun j => (RecursiveExecution.infer δ p Γ ctx (decode j)).map (·.scheme))
      history k = some scheme) :
    ∃ out : Artifact n Key Atom Γ α, RecursiveExecution.infer δ p Γ ctx (decode k) = some out ∧
      out.scheme = scheme ∧ ∀ (ρ : α → CoreComp n Key) (c : CoreComp n Key)
      (env : Env (PartialEvaluation.Result n Key Atom) (shapes Γ)) (depth : Nat),
      Instance scheme ρ c → RecursiveExecution.EnvRel (p.eval ρ) ctx ρ env →
      RecursiveExecution.SafePrefix (p.eval ρ) c depth
        (fun t => RecursiveExecution.run t env out.code) ∧ LinkedDecls δ := by
  rw [query_exact] at ok
  obtain ⟨out, inferred, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨out, inferred, rfl, fun ρ c env depth =>
    RecursiveExecution.sound δ p Γ ctx (decode k) out ρ c env depth decls inferred⟩

end Yulang.UnifiedInference.PrefixCache
