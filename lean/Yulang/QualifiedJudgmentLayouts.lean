import Yulang.RecursiveJudgment
import Yulang.DictionaryParameters

/-! Every library entry is elaborated before the caller is known.
Only the selected entries have to be typable at the caller's goals.
Here we characterize the first obligation independently of any scheme. -/
namespace Yulang.UnifiedInference.QualifiedJudgment

open RecursiveExecution (Ctx Stage Program inferUsing partUsing inside tie expose)
open RecursiveJudgment (UniqueNames RecursiveValue)
open FieldInference (Layout)
open OperationPackets (Protocol)

variable {n : Nat} {Key Atom α : Type}

def BlockLayout (stage : Stage n Key Atom) (depth : Nat)
    (δ : RecursiveExecution.Decls n Key Atom) (Γ : List Layout)
    (body : FieldInference.Program n Key Atom) (l : Layout) : Prop :=
  UniqueNames δ ∧ ∃ placed converted block,
    CompanionInference.Placed δ body [] δ.members placed ∧
    stage depth placed = some converted ∧
    FieldInference.Compiles (MethodInference.declarations (CompanionInference.roles δ))
      Γ converted l block

/-- Recursive groups introduce their declared layouts in both scopes. -/
inductive Elaborates (stage : Stage n Key Atom) : Nat → RecursiveExecution.Decls n Key Atom →
    List Layout → Program n Key Atom → Layout → Prop where
  | finish {depth δ Γ body l} : BlockLayout stage depth δ Γ body l →
      Elaborates stage depth δ Γ (.finish body) l
  | group {depth δ Γ l rhs tail result} :
      RecursiveValue rhs →
      BlockLayout stage (depth+1) δ (l :: Γ) (.last rhs) l →
      Elaborates stage (depth+1) δ (l :: Γ) tail result →
      Elaborates stage depth δ Γ (.group l rhs tail) result

section Layouts
variable {stage : Stage n Key Atom} {depth : Nat} {δ : RecursiveExecution.Decls n Key Atom}
variable {Γ : List Layout} [DecidableEq Key]

theorem blockLayout_iff (p : Protocol Key Atom α) (ctx : Ctx n Key α)
    (body : FieldInference.Program n Key Atom) (l : Layout) :
    (∃ out, partUsing stage depth δ p body Γ ctx = some out ∧ out.layout = l) ↔
      BlockLayout stage depth δ Γ body l := by
  constructor
  · rintro ⟨out, ok, rfl⟩
    unfold partUsing at ok
    split at ok
    · rename_i distinct
      obtain ⟨placed, h, next⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨converted, he, next⟩ := Option.bind_eq_some_iff.mp next
      obtain ⟨block, _, eq⟩ := Option.bind_eq_some_iff.mp next
      cases Option.some.inj eq
      exact ⟨RecursiveJudgment.distinct_iff.mp distinct, placed, converted, block.block,
        (CompanionInference.place_exact _ _ _ _ _).mp h, he, block.derives⟩
    · contradiction
  · rintro ⟨distinct, placed, converted, block, h, he, derivation⟩
    have placedOk := (CompanionInference.place_exact _ _ _ _ _).mpr h
    simp [partUsing, RecursiveJudgment.distinct_iff.mpr distinct, placedOk, he, derivation.complete]

theorem elaborates_iff (p : Protocol Key Atom α) (ctx : Ctx n Key α)
    (src : Program n Key Atom) (layout : Layout) :
    (∃ out, inferUsing stage depth δ p Γ ctx src = some out ∧ out.layout = layout) ↔
      Elaborates stage depth δ Γ src layout := by
  induction src generalizing Γ depth ctx with
  | finish body =>
    constructor
    · rintro ⟨out, ok, same⟩
      rw [inferUsing] at ok
      obtain ⟨part, built, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      exact .finish ((blockLayout_iff p ctx body layout).mp ⟨part, built, same⟩)
    · rintro ⟨derivation⟩
      obtain ⟨part, built, same⟩ := (blockLayout_iff p ctx body layout).mpr derivation
      simp [inferUsing, built, same]
  | group l rhs tail ih =>
    constructor
    · rintro ⟨out, ok, result⟩
      rw [inferUsing] at ok
      obtain ⟨_, guard, ok⟩ := Option.bind_eq_some_iff.mp ok
      have fn : RecursiveExecution.functions rhs = true := by
        split at guard <;> first | assumption | contradiction
      obtain ⟨group, built, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · rename_i same
        obtain ⟨more, rest, eq⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj eq
        exact .group (RecursiveJudgment.functions_iff.mp fn)
          ((blockLayout_iff _ _ _ _).mp ⟨group, built, same⟩)
          ((ih _).mp ⟨more, rest, result⟩)
      · contradiction
    · rintro (_ | ⟨fn, body, more⟩)
      obtain ⟨group, built, same⟩ :=
        (blockLayout_iff (p.rename some) (inside ctx) _ _).mpr body
      obtain ⟨out, rest, result⟩ := (ih (expose (tie group.scheme) :: ctx)).mpr more
      simp [inferUsing, RecursiveJudgment.functions_iff.mpr fn, built, same, rest, result]

end Layouts

open DictionaryParameters

/-- Method conversion and helper layouts are fixed before instantiation. -/
structure Support (n : Nat) (Key Atom : Type) where
  layouts : List Layout
  convert : Nat → Stage n Key Atom

variable {p : Protocol Key Atom α} {δ : Decls n Key Atom} {frame : MethodFrame n p}

def support (frame : MethodFrame n p) : Support n Key Atom :=
  ⟨frame.layouts, frame.convert⟩

def Library (δ : Decls n Key Atom) (s : Support n Key Atom) : Prop :=
  ∀ i ∈ δ.library.cores, ∃ src, bodyOf δ i = some src ∧
    Elaborates (s.convert i.constraints.length) 0 δ.core
      (extend δ i.constraints s.layouts) src (layoutOf δ i.role)

variable [DecidableEq Key]

private theorem prepare_all {is : List Roles.Impl}
    (each : ∀ i ∈ is, ∃ entry, compileUsing δ p frame i = some entry) :
    ∃ cat, prepareUsing δ p frame is = some cat := by
  induction is with
  | nil => exact ⟨_, rfl⟩
  | cons i is ih =>
    obtain ⟨entry, head⟩ := each i (.head _)
    obtain ⟨rest, tail⟩ := ih fun j hj => each j (.tail _ hj)
    simp [prepareUsing, head, tail]

theorem prepare_iff :
    (∃ cat, prepareUsing δ p frame δ.library.cores = some cat) ↔ Library δ (support frame) := by
  constructor
  · rintro ⟨cat, ready⟩ i mem
    obtain ⟨src, out, _, body, checked, layout⟩ := preparedUsing δ p frame ready i mem
    exact ⟨src, body, (elaborates_iff _ _ _ _).mp ⟨out, checked, layout⟩⟩
  · intro library
    apply prepare_all
    intro i mem
    obtain ⟨src, body, elaborated⟩ := library i mem
    simp only [support] at elaborated
    obtain ⟨out, checked, layout⟩ := (elaborates_iff (liftProtocol p)
      (context i.constraints frame.ctx) src _).mpr elaborated
    simp [compileUsing, body, checked, layout]

end Yulang.UnifiedInference.QualifiedJudgment
