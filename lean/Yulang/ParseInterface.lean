import Yulang.RecursiveExecution

/-! §9. Read partial family arguments against the handler's instantiation.
The same snapshot type occurs on the two sides of the interface. -/
namespace Yulang.UnifiedInference.ParseInterface

open Inference (TyTerm)
open OperationPackets (Packet Protocol Fits)
open InfiniteOperationalCorrespondence (CoreComp)
open OperationalTyping (Env)
open FieldInference (Layout shapes)
open RecursiveExecution (Program Ctx Artifact Decls LinkedDecls)

inductive Op where
  | item | fail | eof | pos | cut | snapshot | restore | advance
  | source | line | column | expected
  deriving DecidableEq

inductive Slot where
  | item | error | pos | snap
  deriving DecidableEq

instance (p : Slot → Prop) [DecidablePred p] : Decidable (∀ i, p i) :=
  decidable_of_iff (p .item ∧ p .error ∧ p .pos ∧ p .snap)
    ⟨fun ⟨a, b, c, d⟩ i => by cases i <;> assumption,
     fun f => ⟨f _, f _, f _, f _⟩⟩

variable {n : Nat} {Atom α T : Type}

abbrev Args (T : Type) := Slot → T

def resolve [DecidableEq T] (supplied : Args (Option T)) (handler : Args T) :
    Option (Args T) :=
  if ∀ i, (supplied i).getD (handler i) = handler i then some handler else none

theorem resolve_exact [DecidableEq T] (s : Args (Option T)) (h a : Args T) :
    resolve s h = some a ↔ h = a ∧ ∀ i t, s i = some t → t = a i := by
  unfold resolve
  split
  · rename_i ok
    simp only [Option.some.injEq]
    exact ⟨fun e => ⟨e, by
      subst a
      intro i t at_i
      simpa [at_i] using ok i⟩, And.left⟩
  · rename_i bad
    refine ⟨by simp, fun ⟨eq, ok⟩ => ?_⟩
    subst a
    apply False.elim
    apply bad
    intro i
    cases e : s i with
    | none => rfl
    | some t => exact ok i t e

theorem omitted [DecidableEq T] (h : Args T) : resolve (fun _ => none) h = some h :=
  (resolve_exact _ _ _).mpr ⟨rfl, by simp⟩

def protocol (describe : Atom → Packet) (a : Args (TyTerm α)) : Protocol Op Atom α :=
  ⟨describe, fun
    | .fail => a .error
    | .restore => a .snap
    | .advance => .base .int
    | .expected => .base .str
    | _ => .base .unit,
  fun
    | .item => a .item
    | .fail | .expected => .bottom
    | .eof => .base .bool
    | .pos => a .pos
    | .snapshot => a .snap
    | .source => .base .str
    | .line | .column => .base .int
    | .cut | .restore | .advance => .base .unit⟩

variable (describe : Atom → Packet) (a : Args (TyTerm α)) (ρ : α → CoreComp n Op)

theorem round_trip (v : Atom) :
    Fits (((protocol describe a).eval ρ).output .snapshot) (describe v) ↔
      Fits (((protocol describe a).eval ρ).input .restore) (describe v) := Iff.rfl

theorem abortive (v : Atom) :
    ¬ Fits (((protocol describe a).eval ρ).output .fail) (describe v) := by
  intro h
  change Fits (.bottom : InfiniteOperationalCorrespondence.CoreType n Op) _ at h
  cases h

/-- Use resolved arguments for inference and the actual handler for
observations. The slot representation can be any decidable syntax. -/
theorem sound [DecidableEq T] (read : T → TyTerm α) (s : Args (Option T))
    (h actual : Args T) (δ : Decls n Op Atom) (Γ : List Layout) (ctx : Ctx n Op α)
    (src : Program n Op Atom) (out : Artifact n Op Atom Γ α)
    (c : CoreComp n Op) (env : Env (PartialEvaluation.Result n Op Atom) (shapes Γ)) (depth : Nat)
    (decls : CompanionInference.ValidDecls δ)
    (selected : resolve s h = some actual)
    (ok : RecursiveExecution.infer δ (protocol describe (read ∘ actual)) Γ ctx src = some out)
    (typed : Instance out.scheme ρ c)
    (inputs : RecursiveExecution.EnvRel ((protocol describe (read ∘ h)).eval ρ) ctx ρ env) :
    RecursiveExecution.SafePrefix ((protocol describe (read ∘ h)).eval ρ) c depth
      (fun k => RecursiveExecution.run k env out.code) ∧ LinkedDecls δ := by
  obtain ⟨rfl, _⟩ := (resolve_exact _ _ _).mp selected
  exact RecursiveExecution.sound δ _ Γ ctx src out ρ c env depth decls ok typed inputs

end Yulang.UnifiedInference.ParseInterface
