import Yulang.ProductOperations
import Yulang.SharedDictionaries
import Yulang.UnfoldingOrder

/-! Increasing the unfolding bound for the whole linked program extends
the request tree, including every possible continuation. Successful
linking at either bound implies successful linking at the other.
Failure of linking stays distinct from a cut in the computation.

An external function may inspect its argument for a cut. Its type alone
does not rule this out, so open clients require related environments.
For closed clients all environments, including the method adapters,
are related by construction. -/
namespace Yulang.UnifiedInference

open OperationalTyping (Env)
open FieldInference (Layout shapes)
open PartialEvaluation (Result done)
open RecursiveExecution (Extends ExtVal ExtEnv Ctx)
open OperationPackets (Protocol)
open Roles (Goal)

variable {n : Nat} {Key Atom Leaf α : Type} {Γ : List Layout} {k m : Nat}

private theorem bind_related {A B : Type} {P : A → A → Prop} {Q : B → B → Prop}
    {x y : Option A} (h : Option.Rel P x y) (f g : A → Option B)
    (step : ∀ a b, P a b → Option.Rel Q (f a) (g b)) :
    Option.Rel Q (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some valid => exact step _ _ valid

namespace DictionaryParameters

variable {δ : Decls n Key Atom} {σ : Assignment n Key α}
  {p : Protocol Key Atom α} {frame : MethodFrame n p} {cat : Catalog δ α}

/-- No equality or agreement is assumed between separately supplied
closures. Compare their uses, including higher-order arguments. -/
def ExtCache (first second : Cache δ) : Prop :=
  ∀ g, Option.Rel (Extends (ExtVal (layoutOf δ g.role).shape)) (first g) (second g)

theorem supply_mono {first second : Cache δ} {left right : Env (Result n Key Atom) (shapes Γ)}
    (table : ExtCache first second) (args : ExtEnv left right)
    (θ : Roles.Subst) (qs : List Goal) :
    Option.Rel ExtEnv (supply δ first θ left qs) (supply δ second θ right qs) := by
  induction qs with
  | nil => exact .some args
  | cons q rest ih =>
    rw [supply, supply]
    exact bind_related (table (q.subst θ)) _ _ fun _ _ head =>
      bind_related ih _ _ fun _ _ tail => .some (tail.cons head)

private theorem ext_cast {a b : Layout} (eq : a = b)
    {u v : Result n Key Atom a.shape} (h : Extends (ExtVal a.shape) u v) :
    Extends (ExtVal b.shape)
      (cast (congrArg (fun l : Layout => Result n Key Atom l.shape) eq) u)
      (cast (congrArg (fun l : Layout => Result n Key Atom l.shape) eq) v) := by
  cases eq
  exact h

variable [DecidableEq Key]

private theorem map_related {A B : Type} {P : A → A → Prop} {Q : B → B → Prop}
    {x y : Option A} (h : Option.Rel P x y) (f g : A → B)
    (step : ∀ a b, P a b → Q (f a) (g b)) :
    Option.Rel Q (x.map f) (y.map g) := by
  cases h with
  | none => exact .none
  | some valid => exact .some (step _ _ valid)

private theorem evaluate_mono {first second : Cache δ}
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (aux : ExtEnv frame.env frame.env) (le : k ≤ m) (table : ExtCache first second)
    (g : Goal) : Option.Rel (Extends (ExtVal (layoutOf δ g.role).shape))
      (evaluate δ σ cat k first g) (evaluate δ σ cat m second g) := by
  unfold evaluate
  cases found : Roles.candidates (scope δ σ).cores g with
  | nil => exact .none
  | cons i tail =>
    cases tail with
    | cons => exact .none
    | nil =>
      have mem : i ∈ (scope δ σ).cores :=
        ((Roles.mem_candidates (g := g)).mp (by rw [found]; exact .head _)).1
      obtain ⟨_, body, entry, _, _, _⟩ := preparedUsing δ p frame ok i (available δ σ mem)
      simp only [entry]
      split
      · rename_i eq
        exact map_related (supply_mono table aux (premises i g) i.constraints) _ _
          (fun _ _ h => ext_cast eq (RecursiveExecution.run_mono body.code le h))
      · exact .none

private theorem build_mono
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (aux : ExtEnv frame.env frame.env) (le : k ≤ m) (gs : List Goal) :
    ExtCache (build δ σ cat k gs) (build δ σ cat m gs) := by
  induction gs with
  | nil => exact fun _ => .none
  | cons g tail ih =>
    intro q
    by_cases eq : g = q
    · subst q
      simp only [build, ↓reduceDIte]
      exact evaluate_mono ok aux le ih g
    · simp only [build, dite_eq_right eq]
      exact ih q

/-- Includes all lookups, whether reachable from the roots or not. -/
theorem instantiate_mono
    (ok : prepareUsing δ p frame δ.library.cores = some cat)
    (aux : ExtEnv frame.env frame.env) (le : k ≤ m) (roots : List Goal) :
    ExtCache (instantiate δ σ roots cat k) (instantiate δ σ roots cat m) :=
  build_mono ok aux le _

end DictionaryParameters

namespace QualifiedExecution

open DictionaryParameters

section Run

variable {δ : Decls n Key Atom} {σ : Assignment n Key α}
  {p : Protocol Key Atom α} {frame : MethodFrame n p}
  {ctx : Ctx n Key (Nat ⊕ α)} {src : Source n Key Atom}
  {stage : RecursiveExecution.Stage n Key Atom} {out : Artifact δ Γ α}
  {left right : Env (Result n Key Atom) (shapes Γ)} [DecidableEq Key]

/-- No typing assumptions on the assignment are needed for monotonicity.
The staged compiler installs only the specified support environment. -/
theorem run_monoWith (ok : inferWith δ p Γ ctx src frame stage = some out)
    (aux : ExtEnv frame.env frame.env) (le : k ≤ m) (ext : ExtEnv left right) :
    Option.Rel (Extends (ExtVal out.client.layout.shape))
      (run δ Γ out σ left k) (run δ Γ out σ right m) := by
  unfold inferWith at ok
  obtain ⟨_,prepared,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client,_,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  have table := instantiate_mono (σ := σ) prepared aux le src.requires
  exact bind_related (supply_mono table ext σ.nominal src.requires) _ _
    (fun _ _ h => .some (RecursiveExecution.run_mono client.code le h))

theorem run_mono (ok : infer δ p Γ ctx src = some out) (le : k ≤ m) (ext : ExtEnv left right) :
    Option.Rel (Extends (ExtVal out.client.layout.shape))
      (run δ Γ out σ left k) (run δ Γ out σ right m) :=
  run_monoWith (frame := bare) (stage := RecursiveExecution.unchanged) ok
    (fun i => nomatch i) le ext

theorem closed_mono {program : Artifact δ [] α}
    (ok : infer δ p [] ctx src = some program) (le : k ≤ m) :
    Option.Rel (Extends (ExtVal program.client.layout.shape))
      (run δ [] program σ Env.nil k) (run δ [] program σ Env.nil m) :=
  run_mono ok le (fun i => nomatch i)

/-- The extra roots can change from one unfolding to the next. -/
theorem runShared_monoWith (ok : inferWith δ p Γ ctx src frame stage = some out)
    (aux : ExtEnv frame.env frame.env) (le : k ≤ m) (ext : ExtEnv left right)
    (first second : List Goal) :
    Option.Rel (Extends (ExtVal out.client.layout.shape))
      (runShared δ Γ out σ left first k) (runShared δ Γ out σ right second m) := by
  rw [runShared_eq, runShared_eq]
  exact run_monoWith ok aux le ext

end Run

namespace ProductPackets

/-- On arbitrary first-order products the logical extension relation
on evaluated values coincides with literal equality. -/
theorem extValue_iff (f : Format α) (x y : Value n Key Leaf f) :
    ExtVal (layout f).shape x y ↔ x = y := by
  induction f with
  | atom => rfl
  | pair a b ih jh =>
    change (ExtVal (layout a).shape x.1 y.1 ∧ ExtVal (layout b).shape x.2 y.2) ↔ x = y
    rw [ih, jh]
    exact ⟨fun h => Prod.ext h.1 h.2, by intro eq; cases eq; exact ⟨rfl,rfl⟩⟩

theorem adapter_mono (a : Adapter α) :
    Extends (ExtVal (n := n) (Key := Key) (Atom := Data Leaf) a.layoutOf.shape) a.code a.code := by
  cases a with
  | send f =>
    apply Extends.value
    intro x y h
    apply h.bind
    intro u v eq
    cases (extValue_iff f u v).mp eq
    exact .value rfl
  | receive f =>
    apply Extends.value
    intro x y h
    apply h.bind
    intro u v eq
    change u = v at eq
    subst v
    cases unpack (n := n) (Key := Key) f u with
    | none => exact .cut
    | some val => exact .value ((extValue_iff f val val).mpr rfl)

theorem install_mono {left right : Env (Result n Key (Data Leaf)) (shapes Γ)}
    (as : List (Adapter α)) (ext : ExtEnv left right) :
    ExtEnv (install left as) (install right as) := by
  induction as with
  | nil => exact ext
  | cons a rest ih => exact ih.cons (adapter_mono a)

variable [DecidableEq Key]
  {sig : Signature Key α} {keys : List Key} {tag : Leaf → Inference.Base}
  {δ : Decls n Key (Data Leaf)} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {σ : Assignment n Key α} {left right : Env (Result n Key (Data Leaf)) (shapes Γ)}

theorem methodFrame_mono (sig : Signature Key α) (keys : List Key) (tag : Leaf → Inference.Base) :
    ExtEnv (methodFrame (n := n) sig keys tag).env (methodFrame sig keys tag).env :=
  install_mono (Γ := []) _ (fun i => nomatch i)

theorem execute_mono (ok : compile sig keys tag δ Γ ctx src = some out) (le : k ≤ m)
    (ext : ExtEnv left right) :
    Option.Rel (Extends (ExtVal out.client.layout.shape))
      (execute sig keys δ Γ out σ left k) (execute sig keys δ Γ out σ right m) :=
  run_monoWith (stage := conversion sig keys src.requires.length)
    (frame := methodFrame sig keys tag) ok (methodFrame_mono sig keys tag)
    le (install_mono (slots sig keys) ext)

theorem closed_mono {program : Artifact δ (layouts sig keys []) α}
    (ok : compile sig keys tag δ [] ctx src = some program) (le : k ≤ m) :
    Option.Rel (Extends (ExtVal program.client.layout.shape))
      (execute sig keys δ [] program σ Env.nil k) (execute sig keys δ [] program σ Env.nil m) :=
  execute_mono ok le (fun i => nomatch i)

end ProductPackets
end QualifiedExecution
end Yulang.UnifiedInference
