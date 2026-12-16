import Yulang.RecursiveExecution

/-! Share inferred schemes between resolved programs while each program
keeps its own code. Keys compare descriptions of literals, not their values.
No hashing assumptions or decidable equality on higher-order syntax. -/
namespace Yulang.UnifiedInference.PacketCache

open Directed OperationalTyping
open OperationPackets (Packet Protocol erase)
open RecursiveExecution (Program Artifact Decls Ctx)
open FieldInference (Layout shapes)
open RecursiveEffects (SchemeEnv Signatures)
open InfiniteOperationalCorrespondence (CoreComp)

variable {n : Nat} {Key Atom α : Type}

inductive Signature (n : Nat) (Key : Type) where
  | last (term : RecursiveEffects.Expr Key Key (Fin n))
  | bind (stages : Stages) (rhs : RecursiveEffects.Expr Key Key (Fin n))
      (body : Signature n Key)

def signature (describe : Atom → Packet) {Γ : List Shape} {s : Shape} :
    Block n Key Atom Γ s → Signature n Key
  | .last term => .last (erase describe term)
  | .bind stages rhs body => .bind stages (erase describe rhs) (signature describe body)

theorem constraints_eq (describe : Atom → Packet) {Γ Δ : List Shape} {s t : Shape}
    (x : Block n Key Atom Γ s) (y : Block n Key Atom Δ t)
    (same : signature describe x = signature describe y)
    (sigs : Signatures Key Key α) (ctx : SchemeEnv Key (Fin n) α) (out : Inference.CompTerm α) :
    OperationPackets.constraints describe sigs ctx x out =
      OperationPackets.constraints describe sigs ctx y out := by
  induction x generalizing Δ α with
  | last =>
    cases y <;> simp only [signature, Signature.last.injEq, reduceCtorEq] at same
    simp only [OperationPackets.constraints, same]
  | bind stages rhs body ih =>
    cases y with
    | last => contradiction
    | bind stages' rhs' body' =>
      simp only [signature, Signature.bind.injEq] at same
      obtain ⟨rfl, head, tail⟩ := same
      simp only [OperationPackets.constraints, head, ih body' tail]

variable [DecidableEq Key]

abbrev Entry (n : Nat) (Key : Type) := Option (Layout × Signature n Key)

/-- Name resolution and layout checks precede lookup, including for
bindings that will not be forced. The body key retains the value restriction. -/
def entry (δ : Decls n Key Atom) (describe : Atom → Packet) (Γ : List Layout)
    (src : FieldInference.Program n Key Atom) : Entry n Key :=
  if CompanionInference.distinct δ then
    (CompanionInference.place δ src [] δ.members).bind fun placed =>
      (FieldInference.lower (MethodInference.declarations (CompanionInference.roles δ)) Γ placed).bind
        fun block => some (block.layout, signature describe block.block)
  else none

private theorem part_hit (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key α) (depth : Nat)
    (x y : FieldInference.Program n Key Atom)
    (same : entry δ p.describe Γ x = entry δ p.describe Γ y)
    {l : Layout} {e : Expr n Key Atom (shapes Γ) l.shape} {scheme : RecursiveEffects.Scheme Key (Fin n) α}
    (ok : RecursiveExecution.partUsing RecursiveExecution.unchanged depth δ p x Γ ctx =
      some ⟨l, e, scheme⟩) :
    ∃ e', RecursiveExecution.partUsing RecursiveExecution.unchanged depth δ p y Γ ctx =
      some ⟨l, e', scheme⟩ := by
  unfold RecursiveExecution.partUsing RecursiveExecution.unchanged at *
  unfold entry at same
  split at ok <;> rename_i distinct
  · simp only [distinct, ↓reduceIte, Option.bind] at same ok ⊢
    split at ok <;> simp_all only [reduceCtorEq]
    split at ok <;> simp_all only [reduceCtorEq]
    rename_i left _ _
    split at same <;> simp_all only [reduceCtorEq]
    split at same <;> simp_all only [reduceCtorEq]
    simp only [Option.some.injEq, Prod.mk.injEq] at same ok
    obtain ⟨layout, eq⟩ := same
    cases ok
    rename_i right _
    cases left
    cases right
    cases layout
    unfold OperationPackets.compile
    rw [constraints_eq _ _ _ eq]
    exact ⟨_, rfl⟩
  · contradiction

inductive Plan (n : Nat) (Key : Type) where
  | finish (entry : Entry n Key)
  | group (layout : Layout) (functions : Bool) (entry : Entry n Key) (tail : Plan n Key)

def plan (δ : Decls n Key Atom) (describe : Atom → Packet) (Γ : List Layout) :
    Program n Key Atom → Plan n Key
  | .finish body => .finish (entry δ describe Γ body)
  | .group l rhs tail =>
    .group l (RecursiveExecution.functions rhs) (entry δ describe (l :: Γ) (.last rhs))
      (plan δ describe (l :: Γ) tail)

open RecursiveExecution (inferUsing unchanged)

/-- A hit transfers the layout and scheme. The code is extracted from the
new program even when the matched literals occur inside a recursive group. -/
theorem hit (δ : Decls n Key Atom) (p : Protocol Key Atom α) (Γ : List Layout)
    (ctx : Ctx n Key α) (depth : Nat) (x y : Program n Key Atom)
    (same : plan δ p.describe Γ x = plan δ p.describe Γ y)
    {out : Artifact n Key Atom Γ α}
    (ok : inferUsing unchanged depth δ p Γ ctx x = some out) :
    ∃ fresh, inferUsing unchanged depth δ p Γ ctx y = some fresh ∧
      fresh.layout = out.layout ∧ fresh.scheme = out.scheme := by
  induction x generalizing depth Γ ctx y with
  | finish body =>
    cases y with
    | group => contradiction
    | finish target =>
      simp only [plan, Plan.finish.injEq] at same
      rw [inferUsing] at ok ⊢
      obtain ⟨⟨l,e,s⟩, source, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      obtain ⟨e', ready⟩ := part_hit δ p Γ ctx depth body target same source
      rw [ready]
      exact ⟨_, rfl, rfl, rfl⟩
  | group l rhs tail ih =>
    cases y with
    | finish => contradiction
    | group r rhs' tail' =>
      simp only [plan, Plan.group.injEq] at same
      obtain ⟨rfl, check, key, rest⟩ := same
      rw [inferUsing] at ok ⊢
      obtain ⟨_, allowed, ok⟩ := Option.bind_eq_some_iff.mp ok
      obtain ⟨⟨actual, expr, scheme⟩, checked, ok⟩ := Option.bind_eq_some_iff.mp ok
      split at ok
      · rename_i same
        change actual = l at same
        subst actual
        obtain ⟨more, compiled, eq⟩ := Option.bind_eq_some_iff.mp ok
        cases Option.some.inj eq
        obtain ⟨_, ready⟩ := part_hit δ (p.rename some) (l :: Γ)
          (RecursiveExecution.inside ctx) (depth+1) _ (.last rhs') key checked
        obtain ⟨fresh, freshOk, layout, result⟩ := ih _ _ _ tail' rest compiled
        rw [← check, allowed]
        simp [ready, freshOk, result, layout]
      · contradiction

/-- The cached scheme types the target's own code. The declaration
environment, initial bindings, assignment and observation depth are arbitrary. -/
theorem sound (δ : Decls n Key Atom) (p : Protocol Key Atom α)
    (Γ : List Layout) (ctx : Ctx n Key α) (x y : Program n Key Atom)
    (same : plan δ p.describe Γ x = plan δ p.describe Γ y)
    (out : Artifact n Key Atom Γ α)
    (valid : CompanionInference.ValidDecls δ)
    (ok : RecursiveExecution.infer δ p Γ ctx x = some out) :
    ∃ fresh, RecursiveExecution.infer δ p Γ ctx y = some fresh ∧
      fresh.layout = out.layout ∧ fresh.scheme = out.scheme ∧
      ∀ (ρ : α → CoreComp n Key) (c : CoreComp n Key)
        (env : Env (PartialEvaluation.Result n Key Atom) (shapes Γ)) (depth : Nat),
        Instance out.scheme ρ c → RecursiveExecution.EnvRel (p.eval ρ) ctx ρ env →
        RecursiveExecution.SafePrefix (p.eval ρ) c depth
          (fun k => RecursiveExecution.run k env fresh.code) ∧ RecursiveExecution.LinkedDecls δ := by
  obtain ⟨fresh, checked, layout, scheme⟩ := hit δ p Γ ctx 0 x y same ok
  refine ⟨fresh, checked, layout, scheme, ?_⟩
  intro ρ c env depth typed inputs
  rw [← scheme] at typed
  exact RecursiveExecution.sound δ p Γ ctx y fresh ρ c env depth valid checked typed inputs

end Yulang.UnifiedInference.PacketCache
