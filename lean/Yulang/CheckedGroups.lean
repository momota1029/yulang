import Yulang.QualifiedExecution

/-! §6. A successful preparation contains elaboration derivations for
every binding, including groups and dictionary bodies never called by
the client. In particular every application has an arrow on its left
(FieldInference.Emits.application), even without any product types. -/
namespace Yulang.UnifiedInference.QualifiedExecution.CheckedGroups

open DictionaryParameters
open FieldInference (Layout Term Program shapes)
open CompanionInference (Placed roles distinct)
open RecursiveExecution (Ctx)
open OperationPackets (Protocol)

variable {n : Nat} {Key Atom α : Type}

def Checked (d : RecursiveExecution.Decls n Key Atom) (Γ : List Layout)
    (src : Program n Key Atom) (l : Layout) : Prop :=
  distinct d ∧ ∃ resolved block,
    Placed d src [] d.members resolved ∧
    FieldInference.Compiles (MethodInference.declarations (roles d)) Γ resolved l block

inductive Groups (d : RecursiveExecution.Decls n Key Atom) :
    List Layout → RecursiveExecution.Program n Key Atom → Layout → Prop where
  | finish : Checked d Γ body l → Groups d Γ (.finish body) l
  | group : RecursiveExecution.functions rhs = true →
      Checked d (l :: Γ) (.last rhs) l → Groups d (l :: Γ) tail z →
      Groups d Γ (.group l rhs tail) z

variable [DecidableEq Key]

private theorem part {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : Program n Key Atom} {out : FieldInference.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.part d p src Γ ctx = some out) :
    Checked d Γ src out.layout := by
  unfold RecursiveExecution.part RecursiveExecution.partUsing at ok
  split at ok
  · rename_i dis
    obtain ⟨resolved, placed, ok⟩ := Option.bind_eq_some_iff.mp ok
    simp only [RecursiveExecution.unchanged, Option.bind_some] at ok
    obtain ⟨block, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact ⟨dis, resolved, block.block, (CompanionInference.place_exact _ _ _ _ _).mp placed,
      block.derives⟩
  · contradiction

private theorem groupsAt (depth : Nat) {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : RecursiveExecution.Program n Key Atom} {out : RecursiveExecution.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.inferUsing RecursiveExecution.unchanged depth d p Γ ctx src = some out) :
    Groups d Γ src out.layout := by
  induction src generalizing Γ α depth with
  | finish body =>
    rw [RecursiveExecution.inferUsing] at ok
    obtain ⟨block, checked, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact .finish (part checked)
  | group l rhs tail ih =>
    rw [RecursiveExecution.inferUsing] at ok
    obtain ⟨_, fn, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨group, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i same
      obtain ⟨more, next, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      have ready := part checked
      rw [same] at ready
      exact .group (by split at fn <;> trivial) ready (ih _ next)
    · contradiction

theorem groups {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : RecursiveExecution.Program n Key Atom} {out : RecursiveExecution.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.infer d p Γ ctx src = some out) :
    Groups d Γ src out.layout :=
  groupsAt 0 ok

theorem all_checked (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (ok : infer δ p Γ ctx src = some out) :
    Groups δ.core (extend δ src.requires Γ) src.body out.client.layout ∧
    ∀ i ∈ δ.library.cores, ∃ body, bodyOf δ i = some body ∧
      Groups δ.core (extend δ i.constraints []) body (layoutOf δ i.role) := by
  unfold infer at ok
  obtain ⟨cat, saved, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, checked, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  refine ⟨groups checked, ?_⟩
  intro i hi
  obtain ⟨body, _, _, found, inferred, shape⟩ := prepared δ p saved i hi
  exact ⟨body, found, shape ▸ groups inferred⟩

end Yulang.UnifiedInference.QualifiedExecution.CheckedGroups
