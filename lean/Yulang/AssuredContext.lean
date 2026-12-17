import Yulang.WindowArrowImageClosed

/-!
# Joining checked code images to arbitrary external inputs

The public environment contains only slots supplied by the caller.
The compiler prefixes the local function table. Its runtime types are
proved from constraints on the actual function bodies. Nothing about the
behavior of those bodies occurs in `EnvRel`. No values or signatures of
individual expressions are supplied to the compiler.
-/
namespace Yulang.UnifiedInference.Certified

open ArrowPackets ArrowPackets.Windows ArrowPackets.Windows.Image
open DictionaryParameters (Decls Assignment ValidDecls)
open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreType CoreComp)
open QualifiedJudgment (Agrees Bindings)
open QualifiedExecution (Scheme)
open Session (Client Call)

variable {n : Nat} {Key α : Type}

structure Declarations (n : Nat) (Key α : Type) where
  dictionaries : Decls n Key Word
  protocol : Protocol Key Word α
  lib : Library n Key
  signatures : Signatures α

abbrev Context (n : Nat) (Key α : Type) := List (Capture.Slot n Key α)

structure Expr (n : Nat) (Key : Type) where
  indices : List Nat
  helpers : Helpers.Programs n Key Word
  methods : Link.Bodies n Key Word
  requires : List Roles.Goal
  body : Program n Key Word

abbrev Env (n : Nat) (Key : Type) := Link.Jobs n Key Word

variable (Δ : Declarations n Key α) (Γ : Context n Key α) (e : Expr n Key)
    (σ : Assignment n Key α)

def image : Closed.UnitCode n Key α :=
  ⟨Δ.lib,Δ.signatures,e.indices,e.helpers,e.methods,e.requires,e.body⟩

def source : Assurance.Source n Key Word α :=
  let base := Closed.source (image Δ e)
  {base with outer := base.outer ++ Γ}

def static (bs : Bindings n Key) : Bindings n Key :=
  bindings Δ.signatures σ.outer (slots Δ.lib) ++ bs

def extend (env : Env n Key) := references (slots Δ.lib) ++ env

def Related (bs : Bindings n Key) :=
  Agrees Δ.dictionaries σ Δ.protocol σ.nominal (Capture.context Γ) bs

def Bodies :=
  Checked Δ.signatures σ.outer Δ.lib (Δ.protocol.eval σ.outer)

variable {Δ Γ σ} {bs : Bindings n Key}

theorem lift_related (ok : Related Δ Γ σ bs) :
    Agrees Δ.dictionaries σ Δ.protocol σ.nominal (Assurance.query (source Δ Γ e)).ctx
      (static Δ σ bs) := by
  have head := Closed.agreed (image Δ e) Δ.dictionaries Δ.protocol σ
  let base := (Assurance.query (Closed.source (image Δ e))).ctx
  let first := bindings Δ.signatures σ.outer (slots Δ.lib)
  have length : base.length = first.length := by
    simp [base,first,Assurance.query,Closed.source,Capture.context,bindings,declarations,image]
  have split : (Assurance.query (source Δ Γ e)).ctx = base ++ Capture.context Γ := by
    simp [Assurance.query,source,base,Capture.context]
  rw [split]
  change Agrees _ _ _ _ (base ++ _) (first ++ bs)
  intro i c
  unfold RecursiveEffects.SchemeLookup RecursiveEffects.BindingLookup
  by_cases h : i < base.length
  · rw [List.getElem?_append_left h,List.getElem?_append_left (length ▸ h)]
    exact head i c
  · have h' := Nat.le_of_not_gt h
    rw [List.getElem?_append_right h',List.getElem?_append_right (length ▸ h'),← length]
    exact ok _ _

variable [DecidableEq Key]

def EnvRel (Δ : Declarations n Key α) (Γ : Context n Key α)
    (σ : Assignment n Key α) (env : Env n Key) :=
  Link.Outer Δ.dictionaries σ (machine Δ.lib) Δ.protocol σ.nominal (Capture.context Γ) env

variable {env : Env n Key}

theorem lift_inputs (checked : Bodies Δ σ)
    (input : Link.Inputs (machine Δ.lib) (Δ.protocol.eval σ.outer) bs env) :
    Link.Inputs (machine Δ.lib) (Δ.protocol.eval σ.outer) (static Δ σ bs) (extend Δ env) := by
  intro k
  let ids := slots Δ.lib
  suffices add : ∀ is : List Nat, (∀ i ∈ is, i ∈ ids) →
      Supplies (machine Δ.lib) (Δ.protocol.eval σ.outer) k
        (bindings Δ.signatures σ.outer is ++ bs) (references is ++ env) from
    add ids (fun _ mem => mem)
  intro is all
  induction is with
  | nil => exact input k
  | cons i is ih =>
    exact (ih fun _ mem => all _ (.tail _ mem)).add
      (Checked.member checked k i (all i (.head _)))

theorem lift_env (checked : Bodies Δ σ) (given : EnvRel Δ Γ σ env) :
    Link.Outer Δ.dictionaries σ (machine Δ.lib) Δ.protocol σ.nominal
      (Assurance.query (source Δ Γ e)).ctx (extend Δ env) := by
  obtain ⟨_,ok,ins⟩ := given
  exact ⟨_,lift_related e ok,lift_inputs checked ins⟩

theorem empty (Δ : Declarations n Key α) (σ : Assignment n Key α) : EnvRel Δ [] σ [] := by
  refine ⟨[],?_,?_⟩
  · intro i c
    simp [RecursiveEffects.SchemeLookup,RecursiveEffects.BindingLookup,Capture.context]
  · intro k i b hit
    simp at hit

end Yulang.UnifiedInference.Certified
