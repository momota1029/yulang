import Yulang.I146CommonFamilyAssemblyTestsC698

/-! Invariants for the new structural port emitter. They relate actual
syntax and code, without assuming a selected public answer. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Expr Binding SemanticSignature)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.IR (RowIR render render_exact)
open Yulang.I143.C679.LetEta (pure comp_refl)
open Yulang.I143.C687.Subsumption (typing)
open Yulang.I145.C696.Readback (typeSlots)

def Node.eval (q : Node n) (s : Nat) (p : Port n → Computation) : Computation :=
  (q.value.eval Common.model (Shared.decode s p),q.effects.eval s p)

def Checks (s : Nat) (p : Port n → Computation) (st : Build n) : Prop :=
  ∀ c ∈ st.calls, Common.Subtype (p .argument).1
    (Comp.arrow Common.model (c.input.eval Common.model (Shared.decode s p)) (p (.site c.site)))

def Ctx (p : Port n → Computation) (deps : List (Option (Node n))) (Γ : List (Binding s)) : Prop :=
  ∀ (j : Nat) a, deps[j]? = some (some a) → Γ[j]? = some (.mono (a.eval s p))

theorem ctx_cons {p : Port n → Computation} {deps : List (Option (Node n))} {Γ : List (Binding s)}
    {x : Node n} (ok : Ctx p deps Γ) :
    Ctx p (some x :: deps) (.mono (x.eval s p) :: Γ) := by
  intro k a h
  cases k with
  | zero =>
    obtain rfl := Option.some.inj (Option.some.inj h)
    rfl
  | succ k => exact ok k a h

theorem ctx_skip {p : Port n → Computation} {deps : List (Option (Node n))} {Γ : List (Binding s)}
    {b : Binding s} (ok : Ctx p deps Γ) :
    Ctx p (none :: deps) (b :: Γ) := by
  intro k a h
  cases k with
  | zero => cases h
  | succ k => exact ok k a h

def Contains (a b : Build n) : Prop := ∀ c ∈ a.calls, c ∈ b.calls

theorem keeps_refl (a : Build n) : Contains a a := fun _ h => h

theorem keeps_trans {a b c : Build n} (ab : Contains a b) (bc : Contains b c) : Contains a c :=
  fun call h => bc call (ab call h)

theorem checks_restrict {s : Nat} {p : Port n → Computation} {a b : Build n}
    (extension : Contains a b) (able : Checks s p b) : Checks s p a :=
  fun c h => able c (extension c h)

theorem symbol_call_sound {s : Nat} {S : List SemanticSignature} {Γ : List (Binding s)}
    {p : Port n → Computation} {f x : Expr s}
    {F X Q : Node n} {before after : Build n}
    (ran : bindCall F X before = some (Q,after)) :
    Contains before after ∧
      (Checks s p after → Typing S Γ f (F.eval s p) → Typing S Γ x (X.eval s p) →
        Typing S Γ (.app f x) (Q.eval s p)) := by
  unfold bindCall at ran
  split at ran
  · rename_i view
    cases rendered : render X.effects with
    | none => simp [rendered] at ran
    | some payload =>
      simp only [bind,Option.bind_some,rendered] at ran
      split at ran
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        refine ⟨fun c h => List.mem_append_left _ h,?_⟩
        intro permits hf hx
        let c : Call n := ⟨⟨X.value,payload⟩,before.next⟩
        have hit : c ∈ before.calls ++ [c] := List.mem_append_right _ List.mem_cons_self
        have bound := permits c hit
        have payloadEval : c.input.eval Common.model (Shared.decode s p) = X.eval s p :=
          Prod.ext rfl (render_exact s p X.effects payload rendered)
        rw [payloadEval] at bound
        have expected : Comp.le Common.model (F.eval s p)
            (Comp.arrow Common.model (X.eval s p) (p (.site before.next)),(F.eval s p).2) := by
          refine ⟨?_,Common.rowLe_refl _⟩
          change Common.Subtype (F.value.eval Common.model (Shared.decode s p)) _
          rw [view]
          exact bound
        exact .app (typing hf expected) hx (comp_refl _)
      · cases ran
  · cases ran

theorem record_floor {n} (p : Port n → Computation) (s : Nat) (t : Value n)
    (check : literalRecord t = true) :
    Common.Subtype (t.eval Common.model (Shared.decode s p)) .emptyRecord := by
  cases t <;> simp [literalRecord] at check
  case exactEmpty => exact Common.exactEmpty_below_width
  case record key value rest =>
    exact (CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl

theorem field_iff {n} (p : Port n → Computation) (s key : Nat) (t v : Value n)
    (getter : findField key t = some v) (wanted : Common.Ty) :
    Common.Subtype (t.eval Common.model (Shared.decode s p)) (Common.required key wanted) ↔
      Common.Subtype (v.eval Common.model (Shared.decode s p)) wanted := by
  induction t generalizing v with
  | record tag val rest _ ih =>
    by_cases same : key = tag
    · subst tag
      simp [findField] at getter
      subst v
      exact Common.common_singleton_requirement_iff _ _ _ _
    · simp [findField,same] at getter
      refine (Iff.trans ?_ (ih v getter))
      exact forall_congr' (fun depth =>
        CommonFiniteOptionalInspection.record_other_required_at_iff depth tag key
          (val.eval Common.model (Shared.decode s p)) (rest.eval Common.model (Shared.decode s p)) wanted same)
  | _ => cases getter

theorem field_projection {n} (p : Port n → Computation) (s key : Nat) (t v : Value n)
    (getter : findField key t = some v) :
    Common.Subtype (t.eval Common.model (Shared.decode s p))
      (Common.required key (v.eval Common.model (Shared.decode s p))) :=
  (field_iff p s key t v getter _).mpr (Common.subtype_refl _)

end Yulang.I146.C698.Shared.Assembly
