import Yulang.AssuredCode

/-!
# Specification and optimized inference for the same resolved language

The specification is `Typing`. It uses no generated constraint, algorithm
result or execution hypothesis. `exact` identifies *all* instances of a
successful output with that judgment. `equivalent` also compares compiler
failure, even when there are no instances. It needs no well-formedness
or environmental hypotheses.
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

variable (Δ : Declarations n Key α) (Γ : Context n Key α) (e : Expr n Key)
    (σ : Assignment n Key α)
    (left right : List (Client n Key Word α))


structure Output (n : Nat) (Key α : Type) where
  scheme : Scheme n Key α
  code : Code n Key

variable [DecidableEq Key]

def Typing (bs : Bindings n Key) (c : CoreComp n Key) :=
  Bodies Δ σ ∧ Assurance.Typing Δ.dictionaries (machine Δ.lib) (source Δ Γ e)
    σ (Δ.protocol.eval σ.outer) (static Δ σ bs) c

def Instance (s : Scheme n Key α) (c : CoreComp n Key) :=
  QualifiedExecution.Instance Δ.dictionaries s σ c

def referenceInfer :=
  (Assurance.reference Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e)).map
    (Closed.includeBodies (image Δ e) Δ.protocol)

def infer (cut : Nat) : Option (Output n Key α) :=
  let inferred := Assurance.compile Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e)
    cut left right
  inferred.map fun s => ⟨Closed.includeBodies (image Δ e) Δ.protocol s,emit Δ e left right⟩

def Accepts (out : Option (Output n Key α)) (c : CoreComp n Key) :=
  ∃ result, out = some result ∧ Instance Δ σ result.scheme c

def Describes (out : Option (Scheme n Key α)) (c : CoreComp n Key) :=
  ∃ result, out = some result ∧ Instance Δ σ result c

theorem planned {cut : Nat} {I : Output n Key α}
    (ok : infer Δ Γ e left right cut = some I) : I.code = emit Δ e left right := by
  obtain ⟨s,_,rfl⟩ := Option.map_eq_some_iff.mp ok
  rfl

theorem reference_cases (c : CoreComp n Key) :
    Describes Δ σ (referenceInfer Δ Γ e) c ↔
      Bodies Δ σ ∧ Assurance.Admits Δ.dictionaries σ
        (Assurance.reference Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e)) c := by
  unfold referenceInfer
  cases Assurance.reference Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e) <;>
    simp [Describes,Instance,Assurance.Admits,Closed.instance_iff,Bodies,image]

theorem infer_cases (cut : Nat) (c : CoreComp n Key) :
    Accepts Δ σ (infer Δ Γ e left right cut) c ↔
      Bodies Δ σ ∧ Assurance.Admits Δ.dictionaries σ
        (Assurance.compile Δ.dictionaries (machine Δ.lib) Δ.protocol
          (source Δ Γ e) cut left right) c := by
  unfold infer
  cases Assurance.compile Δ.dictionaries (machine Δ.lib) Δ.protocol
      (source Δ Γ e) cut left right <;>
    simp [Accepts,Instance,Assurance.Admits,Closed.instance_iff,Bodies,image]

variable {Δ Γ e σ} {bs : Bindings n Key} {c : CoreComp n Key}

theorem reference_iff (e : Expr n Key) (valid : ValidDecls Δ.dictionaries)
    (related : Related Δ Γ σ bs) :
    Describes Δ σ (referenceInfer Δ Γ e) c ↔ Typing Δ Γ e σ bs c := by
  rw [reference_cases,Typing]
  have eq := Assurance.equivalent Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e)
    0 [] []
  rw [← eq.2 σ c,Assurance.compile_iff 0 [] [] valid (lift_related e related)]

theorem equivalent (Δ : Declarations n Key α) (Γ : Context n Key α)
    (e : Expr n Key) (cut : Nat) :
    (infer Δ Γ e left right cut = none ↔ referenceInfer Δ Γ e = none) ∧
    ∀ τ d, Accepts Δ τ (infer Δ Γ e left right cut) d ↔
      Describes Δ τ (referenceInfer Δ Γ e) d := by
  have eq := Assurance.equivalent Δ.dictionaries (machine Δ.lib) Δ.protocol (source Δ Γ e)
    cut left right
  constructor
  · simpa [infer,referenceInfer] using eq.1
  · intro τ d
    rw [infer_cases,reference_cases,eq.2]

theorem exact {cut : Nat} {I : Output n Key α}
    (valid : ValidDecls Δ.dictionaries)
    (ok : infer Δ Γ e left right cut = some I)
    (related : Related Δ Γ σ bs) :
    Instance Δ σ I.scheme c ↔ Typing Δ Γ e σ bs c := by
  rw [← reference_iff _ valid related,← (equivalent left right Δ Γ e cut).2,ok]
  simp [Accepts]

end Yulang.UnifiedInference.Certified
