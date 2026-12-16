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

def Converted (stage : RecursiveExecution.Stage n Key Atom) (depth : Nat)
    (d : RecursiveExecution.Decls n Key Atom) (Γ : List Layout)
    (src : Program n Key Atom) (l : Layout) : Prop :=
  distinct d ∧ ∃ resolved converted block,
    Placed d src [] d.members resolved ∧ stage depth resolved = some converted ∧
    FieldInference.Compiles (MethodInference.declarations (roles d)) Γ converted l block

inductive GroupsUsing (stage : RecursiveExecution.Stage n Key Atom) (d : RecursiveExecution.Decls n Key Atom) :
    Nat → List Layout → RecursiveExecution.Program n Key Atom → Layout → Prop where
  | finish : Converted stage depth d Γ body l → GroupsUsing stage d depth Γ (.finish body) l
  | group : RecursiveExecution.functions rhs = true →
      Converted stage (depth+1) d (l :: Γ) (.last rhs) l →
      GroupsUsing stage d (depth+1) (l :: Γ) tail z →
      GroupsUsing stage d depth Γ (.group l rhs tail) z

variable [DecidableEq Key]

private theorem part {stage : RecursiveExecution.Stage n Key Atom} {depth : Nat}
    {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : Program n Key Atom} {out : FieldInference.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.partUsing stage depth d p src Γ ctx = some out) :
    Converted stage depth d Γ src out.layout := by
  unfold RecursiveExecution.partUsing at ok
  split at ok
  · rename_i dis
    obtain ⟨resolved, placed, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨converted, lowered, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨block, _, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    exact ⟨dis, resolved, converted, block.block, (CompanionInference.place_exact _ _ _ _ _).mp placed,
      lowered, block.derives⟩
  · contradiction

theorem groupsUsing (stage : RecursiveExecution.Stage n Key Atom) (depth : Nat) {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : RecursiveExecution.Program n Key Atom} {out : RecursiveExecution.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.inferUsing stage depth d p Γ ctx src = some out) :
    GroupsUsing stage d depth Γ src out.layout := by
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

/-- Check the client and every impl independently of visibility or use.
Recursive binders and dictionary parameters contribute separate offsets. -/
theorem all_checkedWith (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (frame : MethodFrame n p) (stage : RecursiveExecution.Stage n Key Atom)
    (ok : inferWith δ p Γ ctx src frame stage = some out) :
    GroupsUsing stage δ.core 0 (extend δ src.requires Γ) src.body out.client.layout ∧
    ∀ i ∈ δ.library.cores, ∃ body, bodyOf δ i = some body ∧
      GroupsUsing (frame.convert i.constraints.length) δ.core 0
        (extend δ i.constraints frame.layouts) body (layoutOf δ i.role) := by
  unfold inferWith at ok
  obtain ⟨cat, saved, ok⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨client, checked, eq⟩ := Option.bind_eq_some_iff.mp ok
  cases Option.some.inj eq
  refine ⟨groupsUsing _ _ checked, ?_⟩
  intro i hi
  obtain ⟨body, _, _, found, inferred, shape⟩ := preparedUsing δ p frame saved i hi
  exact ⟨body, found, shape ▸ groupsUsing _ _ inferred⟩

omit [DecidableEq Key] in
private theorem plain {depth : Nat} {d : RecursiveExecution.Decls n Key Atom}
    {Γ : List Layout} {src : Program n Key Atom} {l : Layout}
    (ok : Converted RecursiveExecution.unchanged depth d Γ src l) :
    Checked d Γ src l := by
  obtain ⟨distinct, resolved, converted, block, placed, eq, checked⟩ := ok
  cases Option.some.inj eq
  exact ⟨distinct, resolved, block, placed, checked⟩

omit [DecidableEq Key] in
private theorem plainGroups {depth : Nat} {d : RecursiveExecution.Decls n Key Atom}
    {Γ : List Layout} {src : RecursiveExecution.Program n Key Atom} {l : Layout}
    (ok : GroupsUsing RecursiveExecution.unchanged d depth Γ src l) :
    Groups d Γ src l := by
  induction ok with
  | finish h => exact .finish (plain h)
  | group f h _ ih => exact .group f (plain h) ih

theorem groups {d : RecursiveExecution.Decls n Key Atom}
    {p : Protocol Key Atom α} {Γ : List Layout} {ctx : Ctx n Key α}
    {src : RecursiveExecution.Program n Key Atom} {out : RecursiveExecution.Artifact n Key Atom Γ α}
    (ok : RecursiveExecution.infer d p Γ ctx src = some out) :
    Groups d Γ src out.layout :=
  plainGroups (groupsUsing _ 0 ok)

theorem all_checked (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α)
    (ok : infer δ p Γ ctx src = some out) :
    Groups δ.core (extend δ src.requires Γ) src.body out.client.layout ∧
    ∀ i ∈ δ.library.cores, ∃ body, bodyOf δ i = some body ∧
      Groups δ.core (extend δ i.constraints []) body (layoutOf δ i.role) := by
  obtain ⟨client, methods⟩ := all_checkedWith δ p Γ ctx src out bare RecursiveExecution.unchanged ok
  refine ⟨plainGroups client, ?_⟩
  intro i hi
  obtain ⟨body, found, checked⟩ := methods i hi
  exact ⟨body, found, plainGroups checked⟩

end Yulang.UnifiedInference.QualifiedExecution.CheckedGroups
