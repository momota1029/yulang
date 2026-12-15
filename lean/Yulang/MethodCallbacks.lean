import Yulang.MethodArguments

/-! A linked unary method consumes a closure. The receiver and callback
are both produced by a qualified source program. Only a call inside the
method crosses the boundary of the callback. -/
namespace Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks

open DictionaryParameters
open PartialEvaluation (Result Good Val done thenDo)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (emptyRow joinRow)
open OperationalTyping (Shape Boundary Env)
open RecursiveRows (SetRow algebra)
open RecursiveExecution (pureType Prefix)

variable {n : Nat} {Key Atom α : Type} {a b z x y : Shape}

private theorem cast_good {σ : OperationPackets.Interface n Key Atom} {c : CoreComp n Key}
    {t : Result n Key Atom a} (h : a = b) (ok : Good σ c t) :
    Good σ c (s := b) (h ▸ t) := by
  cases h
  exact ok

private theorem of_prefix {σ : OperationPackets.Interface n Key Atom}
    {c : CoreComp n Key} {t : Result n Key Atom a}
    (safe : ∀ depth, Prefix σ c depth t) : Good σ c t := by
  induction t with
  | pure o => cases o <;> exact safe 1
  | request mark payload k ih =>
    exact ⟨(safe 1).1, (safe 1).2.1, fun v hv =>
      ih v (fun d => (safe (d+1)).2.2 v hv)⟩

variable [DecidableEq Key]

def apply (bd : Boundary n Key)
    (method : Result n Key Atom (.arrow a (.arrow (.arrow x y) z)))
    (args : Result n Key Atom (.pair a (.arrow x y))) : Result n Key Atom z :=
  thenDo args fun v =>
    thenDo (thenDo method fun f => f (done v.1)) fun partialFn =>
      partialFn (done (fun arg => (v.2 arg).mapRequests bd.transform))

theorem sound (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (g : Roles.Goal) (r : Roles.Term) (u v : CoreType n Key)
    (immediate latent : SetRow n Key) (bd : Boundary n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ
      (.pair (δ.meaning r) (.arrow u emptyRow v latent), immediate))
    (inputs : EnvRel δ p Γ ctx σ env)
    (reach : Reachable δ σ src.requires g) (receiver : g.args = [r])
    (argument : δ.arguments g.role =
      [.arrow u emptyRow v (RowInference.Boundary.row (algebra n Key) bd latent)])
    (layout : (layoutOf δ g.role).shape = .arrow a (.arrow (.arrow x y) z))
    (pair : out.client.layout.shape = .pair a (.arrow x y)) (depth k : Nat) :
    ∃ f t, instantiate δ σ out.requires out.methods k g = some f ∧
      run δ Γ out σ env k = some t ∧
      Prefix (p.eval σ.outer) (δ.meaning (σ.output g), joinRow immediate (σ.row g)) depth
        (apply bd (layout ▸ f) (pair ▸ t) : Result n Key Atom z) := by
  let c : CoreComp n Key := (.pair (δ.meaning r) (.arrow u emptyRow v latent), immediate)
  have safe := fun d => (QualifiedExecution.sound δ p Γ ctx src out σ c env d valid ok typed inputs).1 k
  obtain ⟨t, found, _⟩ := safe 0
  have h : Good (p.eval σ.outer) c t := by
    apply of_prefix
    intro d
    obtain ⟨t', eq, good⟩ := safe d
    rw [found] at eq
    cases Option.some.inj eq
    exact good
  obtain ⟨f, linked, call⟩ := MethodArguments.linked_application δ p Γ ctx src out σ c valid ok
    typed g reach r _ receiver argument a (.arrow x y) z layout k
  refine ⟨f,t,linked,found,RecursiveExecution.prefix_of_valid _ _ _ ?_⟩
  have casted : Good (p.eval σ.outer) c (s := .pair a (.arrow x y)) (pair ▸ t) :=
    cast_good pair h
  apply PartialEvaluation.Meets.bind casted
  intro args checked
  apply (call (done args.1) checked.1).2
  intro arg harg
  exact (checked.2 arg harg).shift bd

end Yulang.UnifiedInference.QualifiedExecution.MethodCallbacks
