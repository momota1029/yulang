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

/-! A bucket can contain unrelated declarations. An interface is a partial,
lossless encoding of an input scheme. Unencodable inputs retain their
original identities. Only the ordered type arguments are redirected. -/
section
variable {K : Type} [DecidableEq K]
variable (encode : S → Option K) (inputs : Nat → S) (bucket : K → List Nat)

def representative (i : Nat) : Nat :=
  match encode (inputs i) with
  | none => i
  | some key =>
    ((bucket key).find? fun j => decide (encode (inputs j) = some key)).getD i

variable (restore : K → S) (lossless : ∀ s k, encode s = some k → restore k = s)

include lossless in
theorem representative_exact (i : Nat) :
    inputs (representative encode inputs bucket i) = inputs i := by
  unfold representative
  cases hi : encode (inputs i) with
  | none => rfl
  | some k =>
    dsimp only
    cases hj : (bucket k).find? (fun j => decide (encode (inputs j) = some k)) with
    | none => rfl
    | some j =>
      have found := List.find?_some hj
      simp only [decide_eq_true_eq] at found
      exact (lossless _ k found).symm.trans (lossless _ k hi)

include lossless in
theorem intern_exact {R : Type u} (solve : List S → Option R)
    (history : List Spine) (args : Spine) :
    query (fun js => solve (js.map inputs)) history
      (args.map (representative encode inputs bucket)) = solve (args.map inputs) := by
  rw [query_exact]
  simp [List.map_map, Function.comp_def, representative_exact encode inputs bucket restore lossless]

end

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

/-- A resolved expression indexes its arguments by position. Look up its
signature on representatives, then run the original code with the original
argument schemes. Each use can supply its own environment of values. -/
theorem intern_sound {K : Type} [DecidableEq K]
    (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout)
    (src : Program n Key Atom)
    (encode : RecursiveEffects.Scheme Key (Fin n) α → Option K)
    (restore : K → RecursiveEffects.Scheme Key (Fin n) α)
    (lossless : ∀ s k, encode s = some k → restore k = s)
    (inputs : Nat → RecursiveEffects.Scheme Key (Fin n) α) (bucket : K → List Nat)
    (history : List Spine) (args : Spine)
    (scheme : RecursiveEffects.Scheme Key (Fin n) α)
    (decls : CompanionInference.ValidDecls δ)
    (ok : query (fun js =>
      (RecursiveExecution.infer δ p Γ (js.map inputs) src).map (·.scheme))
      history (args.map (representative encode inputs bucket)) = some scheme) :
    ∃ out : Artifact n Key Atom Γ α,
      RecursiveExecution.infer δ p Γ (args.map inputs) src = some out ∧
      out.scheme = scheme ∧ ∀ (ρ : α → CoreComp n Key) (c : CoreComp n Key)
      (env : Env (PartialEvaluation.Result n Key Atom) (shapes Γ)) (depth : Nat),
      Instance scheme ρ c → RecursiveExecution.EnvRel (p.eval ρ) (args.map inputs) ρ env →
      RecursiveExecution.SafePrefix (p.eval ρ) c depth
        (fun t => RecursiveExecution.run t env out.code) ∧ LinkedDecls δ := by
  have eq := intern_exact encode inputs bucket restore lossless
    (fun ctx => (RecursiveExecution.infer δ p Γ ctx src).map (·.scheme)) history args
  rw [eq] at ok
  obtain ⟨out, inferred, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨out, inferred, rfl, fun ρ c env depth =>
    RecursiveExecution.sound δ p Γ (args.map inputs) src out ρ c env depth decls inferred⟩

end Yulang.UnifiedInference.PrefixCache
