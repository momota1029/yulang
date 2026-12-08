import Yulang.I145ExactLambdaC698

/-! The actual binder allocation changes one semantic slot, not the
family centres, operation arities, or surrounding captures. -/
namespace Yulang.I145.C698.Relation

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (SemanticSignature)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Surface (Existing)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I145.C698.Alloc (WC Below)

def updateSlot (slots : Nat → Computation) (k : Nat) (a : Computation) : Nat → Computation :=
  fun j => if j = k then a else slots j

theorem decoded_slot_update (v : Fin n → Common.Ty) (slots : Nat → Computation)
    (k : Nat) (a : Computation) :
    decode v (updateSlot slots k a) = changed (decode v slots) (localName k) a := by
  funext j
  cases j with
  | operation d => rfl
  | parameter j =>
    cases j with
    | center i => rfl
    | localSlot i =>
      by_cases same : i = k
      · subst i
        simp [decode,Yulang.I145.C697.Named.decode,updateSlot,localName,changed]
      · simp [decode,Yulang.I145.C697.Named.decode,updateSlot,localName,changed,same]

theorem mono_environment (S : List SemanticSignature) (γ : Name n → Computation) (cs : List (Code n)) :
    EnvExact S γ (synthEnv cs) (semEnv γ cs) := by
  induction cs with
  | nil => exact env_empty _ _
  | cons x xs ih => exact env_cons (mono_slot _ _ _) ih

theorem captures_unchanged (γ : Name n → Computation) (a : Computation) (first : Nat)
    (c : Code n) (safe : WC first c) :
    c.eval Common.model (changed γ (localName first) a) = c.eval Common.model γ := by
  apply Prod.ext
  · exact unchangedTy γ _ a c.ty (fun h => (Nat.lt_irrefl first) (safe.1 _ h))
  · exact unchangedRow γ _ a c.row (fun h => (Nat.lt_irrefl first) (safe.2 _ h))

theorem monomorphic_capture_context (S : List SemanticSignature) (γ : Name n → Computation)
    (cs : List (Code n)) (first : Nat) (below : ∀ c ∈ cs, WC first c) (a : Computation) :
    EnvExact S (changed γ (localName first) a) (synthEnv cs) (semEnv γ cs) := by
  have same : semEnv (changed γ (localName first) a) cs = semEnv γ cs := by
    unfold semEnv
    apply List.map_congr_left
    intro c mem
    rw [captures_unchanged γ a first c (below c mem)]
  rw [← same]
  exact mono_environment _ _ _

theorem actual_lambda_parts (table : Table n) (env : List (Saved n)) (body : Resolved s)
    (first last : Nat) (given : Step n)
    (ran : visit table env (.lam body) first = some (given,last)) :
    ∃ inner, visit table (.mono (.var (localName first)) :: env) body (first+1) = some (inner,last) ∧
      makeLambda (localName first) inner = some given := by
  simp only [visit,bind,Option.pure_def,Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at ran
  obtain ⟨x,_,hit,_,made,rfl,rfl⟩ := ran
  exact ⟨x,hit,made⟩

theorem actual_lambda_has_frame (k : Name n) (a b : Step n)
    (ran : makeLambda k a = some b) : ∃ f, b.frame = some f := by
  cases h : a.needs.foldlM (collect k) {} with
  | none => simp [makeLambda,h] at ran
  | some p =>
    simp [makeLambda,h] at ran
    subst b
    exact ⟨_,rfl⟩

theorem lexically_opened_body {table : Table n} {v : Fin n → Common.Ty} {slots : Nat → Computation}
    {Γ : List (CommonEffectRecursiveSource.Binding 1)} {env : List (Saved n)} {body : Resolved 1}
    {first last : Nat} {q : Step n} (grammar : DataPlus body)
    (safe : ∀ a, EnvExact (semantics (fromFamily table) v) (changed (decode v slots) (localName first) a) env Γ)
    (ran : visit table (.mono (.var (localName first)) :: env) body (first+1) = some (q,last)) :
    last = first+1 ∧
    ∀ a, ExactAt (semantics (fromFamily table) v) (.mono a :: Γ) body.embed
      (changed (decode v slots) (localName first) a) q := by
  have each a : q.frame = none ∧ last = first+1 ∧
      ExactAt (semantics (fromFamily table) v) (.mono a :: Γ) body.embed
        (changed (decode v slots) (localName first) a) q := by
    rw [← decoded_slot_update]
    apply lexical_visit_exact table v (updateSlot slots first a) body grammar _ _ ?_ _ _ _ ran
    rw [decoded_slot_update]
    have added := mono_slot (s := 1) (semantics (fromFamily table) v)
      (changed (decode v slots) (localName first) a) (.var (localName first))
    have atKey : (CompTerm.var (localName first)).eval Common.model
        (changed (decode v slots) (localName first) a) = a := by
      change changed (decode v slots) (localName first) a (localName first) = a
      exact changed_at _ _ _
    rw [atKey] at added
    exact env_cons added (safe a)
  exact ⟨(each (.bottom,Common.rowEmpty)).2.1,fun a => (each a).2.2⟩

theorem lexical_lambda_frame (table : Table n) (v : Fin n → Common.Ty) (slots : Nat → Computation)
    (cs : List (Code n)) (first last : Nat) (under : ∀ c ∈ cs, WC first c)
    (body : Resolved 1) (grammar : DataPlus body) (q : Step n)
    (ran : visit table (synthEnv cs) (.lam body) first = some (q,last)) :
    last = first+1 ∧ ∃ f, q.frame = some f ∧
      FrameAt (semantics (fromFamily table) v) (semEnv (decode v slots) cs)
        (.lam body.embed) (decode v slots) q f := by
  obtain ⟨inner,hit,made⟩ := actual_lambda_parts table _ _ _ _ _ ran
  obtain ⟨f,has⟩ := actual_lambda_has_frame _ _ _ made
  obtain ⟨next,bodyModel⟩ := lexically_opened_body grammar
      (monomorphic_capture_context _ _ cs first under) hit
  exact ⟨next,f,has,frame_at bodyModel made has⟩

theorem lexical_lambda_public_code (table : Table n) (v : Fin n → Common.Ty) (slots : Nat → Computation)
    (cs : List (Code n)) (first last : Nat) (under : ∀ c ∈ cs, WC first c)
    (body : Resolved 1) (grammar : DataPlus body) (q inner : Step n)
    (hit : visit table (.mono (.var (localName first)) :: synthEnv cs) body (first+1) = some (inner,last))
    (made : makeLambda (localName first) inner = some q) (vis : Existing inner.code.ty) (out : Computation) :
    CommonEffectRecursiveSource.Typing (semantics (fromFamily table) v) (semEnv (decode v slots) cs)
      (.lam body.embed) out ↔ AllNeeds (decode v slots) q.needs ∧
      ∃ a, Comp.le Common.model (q.code.eval Common.model (changed (decode v slots) (localName first) a)) out :=
  ordinary_quantified_lambda_at
    (lexically_opened_body grammar (monomorphic_capture_context _ _ cs first under) hit).2 made vis out

end Yulang.I145.C698.Relation
