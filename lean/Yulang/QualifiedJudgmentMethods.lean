import Yulang.QualifiedJudgmentLayouts
import Yulang.DictionaryLink

/-! Typing a selected implementation. Each invocation substitutes its own
matched nominal arguments. The dictionaries of its children precede the
lexical helpers, and no client binding is copied into this context. -/
namespace Yulang.UnifiedInference.QualifiedJudgment

open DictionaryParameters
open Roles (Goal Impl Subst Matches candidates)
open RecursiveExecution (Ctx pureType)
open OperationPackets (Interface Protocol Related)
open InfiniteOperationalCorrespondence (CoreBinding)

variable {n : Nat} {Key Atom α : Type}

abbrev Bindings (n : Nat) (Key : Type) := List (CoreBinding n Key)
abbrev Captures (n : Nat) (Key : Type) := Subst → Bindings n Key

variable (δ : Decls n Key Atom) (σ : Assignment n Key α)

def arguments (θ : Subst) (qs : List Goal) (tail : Bindings n Key) : Bindings n Key :=
  qs.map (fun q => .mono (pureType (methodType δ σ (q.subst θ)))) ++ tail

/-- The selected method must inhabit the declared pure method type.
This covers single methods and assembled records of methods. -/
def Body (api : Interface n Key Atom) (s : Support n Key Atom) (helpers : Captures n Key)
    (i : Impl) (g : Goal) : Prop :=
  let θ := premises i g
  ∃ src, bodyOf δ i = some src ∧
    RecursiveJudgment.Typing (s.convert i.constraints.length) 0 δ.core api
      (extend δ i.constraints s.layouts) (arguments δ σ θ i.constraints (helpers θ))
      src (layoutOf δ i.role) (pureType (methodType δ σ g))

/-- Resolve each reachable goal, including associated output and row.
All visible matching declarations have a derivation at this goal. -/
def Methods (api : Interface n Key Atom) (s : Support n Key Atom) (helpers : Captures n Key)
    (roots : List Goal) : Prop :=
  ∀ g, Reachable δ σ roots g → Resolved δ σ g ∧
    ∀ i ∈ (scope δ σ).cores, Matches i g → Body δ σ api s helpers i g

variable {δ σ} {p : Protocol Key Atom α} {frame : MethodFrame n p}
variable {bs : Bindings n Key} {ctx : Ctx n Key (Nat ⊕ α)}
variable {helpers : Captures n Key} {cat : Catalog δ α}

/-- Static agreement for the slots behind a list of where parameters. -/
def Agrees (δ : Decls n Key Atom) (σ : Assignment n Key α) (p : Protocol Key Atom α)
    (θ : Subst) (ctx : Ctx n Key (Nat ⊕ α)) (bs : Bindings n Key) :=
  Related (p.eval σ.outer) (assign δ σ θ ∘ Sum.inr) ctx bs

theorem context_agrees {θ : Subst} (related : Agrees δ σ p θ ctx bs) (qs : List Goal) :
    Related ((liftProtocol p).eval (assign δ σ θ)) (assign δ σ θ)
      (context qs ctx) (arguments δ σ θ qs bs) := by
  rw [protocol_eq]
  induction qs with
  | nil => exact related.rename Sum.inr _ rfl
  | cons q qs ih => exact ih.mono (.pure (.var (.inl q)))

/-- Every method frame already supplies agreement for arbitrary substitutions.
The static judgments only use the resulting bindings. -/
theorem captures_exist (δ : Decls n Key Atom) (σ : Assignment n Key α) (frame : MethodFrame n p) :
    ∃ helpers : Captures n Key, ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ) := by
  have each (θ : Subst) : ∃ bs, Agrees δ σ p θ frame.ctx bs := by
    obtain ⟨bs, related, _⟩ := frame.valid σ.outer (assign δ σ θ ∘ Sum.inr) rfl
    exact ⟨bs, related⟩
  exact Classical.axiomOfChoice each

variable [DecidableEq Key]

theorem body_iff (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ))
    (i : Impl) (mem : i ∈ δ.library.cores) (g : Goal) :
    (∃ formula, schemas δ cat i = some formula ∧
      Instance formula (assign δ σ (premises i g)) (pureType (methodType δ σ g))) ↔
    Body δ σ (p.eval σ.outer) (support frame) helpers i g := by
  obtain ⟨src, out, found, body, checked, layout⟩ := preparedUsing δ p frame ok i mem
  have rule := RecursiveJudgment.inferUsing_exact checked
    (context_agrees (agree (premises i g)) i.constraints) (pureType (methodType δ σ g))
  rw [protocol_eq, layout] at rule
  simpa [Body, schemas, support, found, body] using rule

/-- Recover the selected declaration, its associated value and the
formula instance from a derivation at the resolved goal. -/
theorem clause_of_body (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ))
    {g : Goal} (resolved : Resolved δ σ g)
    (typed : ∀ i ∈ (scope δ σ).cores, Matches i g →
      Body δ σ (p.eval σ.outer) (support frame) helpers i g) :
    Clause δ σ (schemas δ cat) g := by
  obtain ⟨solved, assoc, _, i, selected, row⟩ := resolved
  have member : i ∈ candidates (scope δ σ).cores g := selected ▸ List.mem_singleton_self i
  obtain ⟨visible, hit⟩ := Roles.mem_candidates.mp member
  have formula := (body_iff ok agree i (available δ σ visible) g).mpr (typed i visible hit)
  obtain ⟨decl, mem, rfl⟩ := List.mem_map.mp visible
  have checked := (RoleConstraints.resolve_exact _ (decreasing δ σ) _).mpr solved
  rw [Roles.assoc_independent_of_constraints _ _ _ _ _ checked decl mem selected] at assoc
  refine ⟨decl, mem, hit, ?_, assoc, row, formula⟩
  intro j visible hit
  have found := Roles.mem_candidates.mpr ⟨visible, hit⟩
  rw [selected] at found
  exact List.mem_singleton.mp found

theorem methods_iff {roots : List Goal} (valid : ValidDecls δ)
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (agree : ∀ θ, Agrees δ σ p θ frame.ctx (helpers θ)) :
    (∀ g, Reachable δ σ roots g → Clause δ σ (schemas δ cat) g) ↔
      Methods δ σ (p.eval σ.outer) (support frame) helpers roots := by
  constructor
  · intro clauses g reach
    have resolved := (linkedUsing δ σ p frame ok valid clauses 0 g reach).2
    obtain ⟨decl, _, _, unique, _, _, typed⟩ := clauses g reach
    refine ⟨resolved, ?_⟩
    intro i mem hit
    cases unique i mem hit
    exact (body_iff ok agree decl.impl (available δ σ mem) g).mp typed
  · intro methods g reach
    exact clause_of_body ok agree (methods g reach).1 (methods g reach).2

end Yulang.UnifiedInference.QualifiedJudgment
