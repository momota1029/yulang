import Yulang.QualifiedExecution

/-! §6. Prepare a fixed declaration prefix before any clients. Reuse
the compiled entries, never the caller's visible dictionaries, answers,
row assignment, or execution environment. -/
namespace Yulang.UnifiedInference.QualifiedExecution.PreparedDeclarations

open DictionaryParameters
open FieldInference (Layout shapes)
open OperationalTyping (Env)
open RecursiveExecution (Ctx)
open OperationPackets (Protocol)
open PartialEvaluation (Result)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}
    (δ : Decls n Key Atom) (p : Protocol Key Atom α) [DecidableEq Key]

def combine (first rest : Catalog δ α) : Catalog δ α :=
  fun i => first i <|> rest i

/-- Equalities include rejection of malformed declarations in either
part and lookup of duplicate keys in declaration order. -/
theorem prepareUsing_append (frame : MethodFrame n p) (xs ys : List Roles.Impl) :
    prepareUsing δ p frame (xs ++ ys) = (do
      let a ← prepareUsing δ p frame xs
      let b ← prepareUsing δ p frame ys
      return combine δ a b) := by
  induction xs with
  | nil => rw [List.nil_append, prepareUsing]; cases prepareUsing δ p frame ys <;> rfl
  | cons i xs ih =>
    rw [List.cons_append, prepareUsing, prepareUsing, ih]
    cases compileUsing δ p frame i <;> cases prepareUsing δ p frame xs <;> cases prepareUsing δ p frame ys <;>
      simp [combine]
    funext j
    unfold combine
    by_cases h : i = j <;> simp [h]

theorem prepare_append (xs ys : List Roles.Impl) :
    prepare δ p (xs ++ ys) = (do
      let a ← prepare δ p xs
      let b ← prepare δ p ys
      return combine δ a b) :=
  prepareUsing_append δ p bare xs ys

/-- The result is a compiler for arbitrary clients. Both a successful
preparation and a declaration error are independent of the client. -/
def session (cut : Nat) :=
  let first := prepare δ p (δ.library.cores.take cut)
  fun (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α)) (src : Source n Key Atom) => do
    let a ← first
    let b ← prepare δ p (δ.library.cores.drop cut)
    let client ← RecursiveExecution.infer δ.core (liftProtocol p)
      (extend δ src.requires Γ) (context src.requires ctx) src.body
    return (⟨src.requires, combine δ a b, client⟩ : Artifact δ Γ α)

theorem exact (cut : Nat) : session δ p cut = fun Γ ctx src => infer δ p Γ ctx src := by
  funext Γ ctx src
  unfold session infer inferUsing inferWith prepare
  have eq := prepareUsing_append δ p bare (δ.library.cores.take cut) (δ.library.cores.drop cut)
  rw [List.take_append_drop] at eq
  rw [eq]
  simp only [bind_assoc, pure_bind, RecursiveExecution.infer]

theorem sound (cut : Nat) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (c : CoreComp n Key) (env : Env (Result n Key Atom) (shapes Γ)) (depth : Nat)
    (valid : ValidDecls δ) (ok : session δ p cut Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c) (inputs : EnvRel δ p Γ ctx σ env) :
    SafePrefix δ p Γ out σ c env depth ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    RecursiveExecution.LinkedDecls δ.core := by
  rw [exact] at ok
  exact QualifiedExecution.sound δ p Γ ctx src out σ c env depth valid ok typed inputs

end Yulang.UnifiedInference.QualifiedExecution.PreparedDeclarations
