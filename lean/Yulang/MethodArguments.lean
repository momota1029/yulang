import Yulang.QualifiedExecution

/-! A receiver determines the dictionary. Applying its member to a
strict value, including a closure, uses the same linked entry even
when two calls supply different arguments. -/
namespace Yulang.UnifiedInference.QualifiedExecution.MethodArguments

open DictionaryParameters
open RecursiveExecution (pureType)
open PartialEvaluation (Result Good thenDo Meets)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open InfiniteRowHygiene (emptyRow)
open OperationalTyping (Shape)
open OperationPackets (Interface)

variable {n : Nat} {Key Atom α : Type}

private theorem cast_good {a b : Shape} {c : CoreComp n Key}
    {σ : Interface n Key Atom} {f : Result n Key Atom a}
    (h : a = b) (hf : Good σ c f) : Good σ c (s := b) (h ▸ f) := by
  cases h
  exact hf

private theorem apply_pure {a b : Shape} {t : CoreType n Key} {c : CoreComp n Key}
    {σ : Interface n Key Atom} {f : Result n Key Atom (.arrow a b)} {x : Result n Key Atom a}
    (hf : Good σ (pureType (.arrow t emptyRow c.1 c.2)) f)
    (hx : Good σ (pureType t) x) :
    Good σ c (s := b) (thenDo f (fun fn => fn x)) := by
  obtain ⟨o, eq⟩ := Meets.pure hf
  subst f
  cases o with
  | none => trivial
  | some fn => exact hf x hx

private theorem linked_pair [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (σ : Assignment n Key α) (c : CoreComp n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (g : Roles.Goal) (reach : Reachable δ σ src.requires g)
    (r : Roles.Term) (t : CoreType n Key)
    (shape : methodType δ σ g = .arrow (δ.meaning r) emptyRow
      (.arrow t emptyRow (δ.meaning (σ.output g)) (σ.row g)) emptyRow)
    (a b z : Shape) (layout : (layoutOf δ g.role).shape = .arrow a (.arrow b z)) (k : Nat) :
    ∃ f, instantiate δ σ out.requires out.methods k g = some f ∧
      ∀ (x : Result n Key Atom a), Good (p.eval σ.outer) (pureType (δ.meaning r)) x →
        let partialCall := thenDo (layout ▸ f : Result n Key Atom (.arrow a (.arrow b z)))
          (fun fn => fn x)
        Good (p.eval σ.outer) (pureType (.arrow t emptyRow (δ.meaning (σ.output g)) (σ.row g)))
          (s := .arrow b z) partialCall ∧
        ∀ (y : Result n Key Atom b), Good (p.eval σ.outer) (pureType t) y →
          Good (p.eval σ.outer) (δ.meaning (σ.output g), σ.row g)
            (s := z) (thenDo partialCall (fun fn => fn y)) := by
  unfold infer at ok
  obtain ⟨cat, prepared, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, _, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  obtain ⟨f, found, good⟩ := (linked δ σ p prepared valid typed.1 k g reach).1
  refine ⟨f, found, ?_⟩
  intro x hx
  have casted : Good (p.eval σ.outer) (pureType (methodType δ σ g))
      (s := .arrow a (.arrow b z)) (layout ▸ f) := cast_good layout good
  rw [shape] at casted
  have h := apply_pure (c := pureType (.arrow t emptyRow (δ.meaning (σ.output g)) (σ.row g)))
    casted hx
  exact ⟨h, fun _ hy => apply_pure (c := (δ.meaning (σ.output g), σ.row g)) h hy⟩

/-- No evaluation or typing of the implementation is assumed. Each
reachable dictionary is linked by the §6 premises once per unfolding.
The receiver application is pure. Only the final application may emit
the selected row. The ordinary input type may itself be an arrow. -/
theorem linked_application [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (σ : Assignment n Key α) (c : CoreComp n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (g : Roles.Goal) (reach : Reachable δ σ src.requires g)
    (r : Roles.Term) (t : CoreType n Key)
    (receiver : g.args = [r]) (argument : δ.arguments g.role = [t])
    (a b z : Shape) (layout : (layoutOf δ g.role).shape = .arrow a (.arrow b z)) (k : Nat) :
    ∃ f, instantiate δ σ out.requires out.methods k g = some f ∧
      ∀ (x : Result n Key Atom a), Good (p.eval σ.outer) (pureType (δ.meaning r)) x →
        let partialCall := thenDo (layout ▸ f : Result n Key Atom (.arrow a (.arrow b z)))
          (fun fn => fn x)
        Good (p.eval σ.outer) (pureType (.arrow t emptyRow (δ.meaning (σ.output g)) (σ.row g)))
          (s := .arrow b z) partialCall ∧
        ∀ (y : Result n Key Atom b), Good (p.eval σ.outer) (pureType t) y →
          Good (p.eval σ.outer) (δ.meaning (σ.output g), σ.row g)
            (s := z) (thenDo partialCall (fun fn => fn y)) := by
  apply linked_pair δ p Γ ctx src out σ c valid ok typed g reach r t _ a b z layout k
  simp only [methodType, single_of_arrow δ _ _ _ layout, arrowType, receiver, argument]
  rfl

/-- The command is checked against the selected answer, without
introducing any extra dictionary inputs. The argument includes the
representation when the implementation inspects the command. -/
theorem linked_command [DecidableEq Key]
    (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (σ : Assignment n Key α) (c : CoreComp n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ c)
    (g : Roles.Goal) (reach : Reachable δ σ src.requires g)
    (r key : Roles.Term) (w : Command)
    (receiver : g.args = [r, key]) (wrapper : δ.command g.role = some w)
    (argument : δ.arguments g.role = [])
    (a b z : Shape) (layout : (layoutOf δ g.role).shape = .arrow a (.arrow b z)) (k : Nat) :
    let t := δ.meaning (w.pack key (σ.output g))
    ∃ f, instantiate δ σ out.requires out.methods k g = some f ∧
      ∀ (x : Result n Key Atom a), Good (p.eval σ.outer) (pureType (δ.meaning r)) x →
        let partialCall := thenDo (layout ▸ f : Result n Key Atom (.arrow a (.arrow b z)))
          (fun fn => fn x)
        Good (p.eval σ.outer) (pureType (.arrow t emptyRow (δ.meaning (σ.output g)) (σ.row g)))
          (s := .arrow b z) partialCall ∧
        ∀ (y : Result n Key Atom b), Good (p.eval σ.outer) (pureType t) y →
          Good (p.eval σ.outer) (δ.meaning (σ.output g), σ.row g)
            (s := z) (thenDo partialCall (fun fn => fn y)) := by
  apply linked_pair δ p Γ ctx src out σ c valid ok typed g reach r
    (δ.meaning (w.pack key (σ.output g))) _ a b z layout k
  simp only [methodType, single_of_arrow δ _ _ _ layout, arrowType, receiver, wrapper, argument]
  rfl

end Yulang.UnifiedInference.QualifiedExecution.MethodArguments
