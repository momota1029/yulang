import Yulang.DemandPoly
import Yulang.DemandClauses
import Yulang.DemandCompact
import Yulang.DemandLazyShapes
import Yulang.DemandArrows
import Yulang.DemandRecord

/-!
# Compiling a result demand to a factored residual

Only unresolved computations use need. Finite structural decompositions
use delayed forks. Known locals are propagated through scopes, while
bindings with independent instances never supply a monomorphic guess.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp)
open StructuralDecisions (checkSigned checkSigned_exact signedRowCheck signedRowCheck_exact)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M
local notation "T" => Ty d K

def Plan.anyType (f : T → Plan C) : Plan C := .need fun a => f a.1

omit [DecidableEq K] in
theorem Plan.anyType_iff {E : Env C} (f : T → Plan C) :
    Holds E (anyType f) ↔ ∃ t, Holds E (f t) := by
  rw [anyType, need_iff]
  exact ⟨fun ⟨a, h⟩ => ⟨a.1, h⟩, fun ⟨t, h⟩ => ⟨(t, []), h⟩⟩

def compile (s : Op → Signature M K) (policy : Policy) :
    Expr Op K (Fin d) → Locals C → C → Plan C
  | .var n, _, c => .require n c
  | .lit b, _, c => .guard (checkComp (Comp.pure M ((M).base b)) c)
  | .lam e, ctx, c =>
    let body := fun a b => Plan.under a (compile s policy e (some a :: ctx) b)
    chooseArrow c.1 fun
      | some (a, b) => body a b
      | none => .need fun i => body (.bottom, []) (.top, i.2)
  | .app f x, ctx, c =>
    let arg := compile s policy x ctx
    let use := fun a => Plan.joint (compile s policy f ctx (Comp.arrow M a c, c.2)) (arg a)
    match pivot s ctx f x with
    | some a => use a
    | none =>
      match f with
      | .lam e => (compile s policy e (none :: ctx) c).factor.applyTo arg
      | _ => .need use
  | .letE v e, ctx, c =>
    let rhs := compile s policy v ctx
    match principal s v with
    | some a =>
      let value := Comp.pure M a.1
      .joint (.guard (signedRowCheck a.2 c.2))
        (.joint (rhs a) (.under value (compile s policy e (some value :: ctx) c)))
    | none => .atBinding policy v c.2 rhs (compile s policy e (none :: ctx) c).factor
  | .branch g y n, ctx, c =>
    .joint (compile s policy g ctx (.base .bool, c.2))
      (.joint (compile s policy y ctx c) (compile s policy n ctx c))
  | .pair x y, ctx, c => choosePair c.1 fun p =>
      .joint (compile s policy x ctx (p.1, c.2)) (compile s policy y ctx (p.2, c.2))
  | .fst x, ctx, c => compile s policy x ctx (.pair c.1 .top, c.2)
  | .snd x, ctx, c => compile s policy x ctx (.pair .top c.1, c.2)
  | .emptyRecord, _, c => .guard (checkComp (Comp.pure M (M).emptyRecord) c)
  | .record l x y, ctx, c =>
    let use := fun a b => Plan.joint
      (compile s policy x ctx (a, c.2)) (compile s policy y ctx (b, c.2))
    match recordBound l c.1 with
    | some p => use p.1 p.2
    | none => .anyType fun a => .anyType fun b =>
      .joint (.guard (checkSigned b .emptyRecord && checkSigned (.record l a b) c.1)) (use a b)
  | .recordDefault _ _ _, _, _ => .no
  | .field l x, ctx, c => compile s policy x ctx (.record l c.1 .emptyRecord, c.2)
  | .variant l x, ctx, c => chooseTag l c.1 fun a => compile s policy x ctx (a, c.2)
  | .request op x, ctx, c =>
    .joint (compile s policy x ctx ((s op).input, c.2))
      (.joint (.guard (checkSigned (s op).output c.1))
        (.guard (signedRowCheck ((A).join ((A).head (s op).key)
          (RowInference.keysRow A (s op).extra)) c.2)))
  | .boundary b x, ctx, c => compile s policy x ctx (c.1, (inverse b).row A c.2)
  | .handler op x y n, ctx, c =>
    let payload := Comp.pure M (s op).input
    let arm := fun localResume =>
      Plan.under payload (compile s policy n (some payload :: localResume :: ctx) c)
    match principal s x with
    | some a =>
      let returned := Comp.pure M a.1
      let resume := Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) a)
      .joint (compile s policy x ctx a)
        (.joint (.under returned (compile s policy y (some returned :: ctx) c))
          (.joint (.under resume (arm (some resume)))
            (.guard (signedRowCheck ((A).residual [(s op).key] a.2) c.2))))
    | none =>
      .atHandler (s op) c.2 (compile s policy x ctx)
        (compile s policy y (none :: ctx) c).factor (arm none).factor

theorem compile_exact (s : Op → Signature M K) (policy : Policy)
    (e : Expr Op K (Fin d)) (ctx : Locals C) (Γ : List (Binding M Op K (Fin d)))
    (h : Matches ctx Γ) (c : C) :
    Plan.Holds (BindingLookup M V s Γ) (compile s policy e ctx c) ↔ Typing M V s Γ e c := by
  cases e with
  | var => rw [compile, Plan.require_iff, Typing.var_iff]
  | lit => rw [compile, Plan.guard_iff, checkComp_iff, Typing.lit_iff]
  | lam e =>
    simp only [compile]
    erw [chooseArrow_iff, arrowOptions_iff]
    refine exists_congr fun opt => and_congr_right fun _ => ?_
    rcases opt with _ | ⟨a, b⟩
    · simp only [Plan.need_iff, Plan.under_iff]
      have ih (r : Directed.Row d K) :=
        compile_exact s policy e _ _ (h.known (.bottom, [])) (.top, r)
      exact ⟨fun ⟨i, ok⟩ => ⟨i.2, (ih _).mp ok⟩,
        fun ⟨r, ok⟩ => ⟨(.top, r), (ih r).mpr ok⟩⟩
    · rw [Plan.under_iff]
      exact compile_exact s policy e _ _ (h.known a) b
  | app f x =>
    have ix := compile_exact s policy x ctx Γ h
    rw [compile.eq_def]
    dsimp only
    split
    · rename_i a bound
      rw [Plan.joint_iff, known_app h bound, ix, compile_exact s policy f ctx Γ h]
    · split
      · rename_i body _
        exact Plan.applyTo_iff (fun a => (Plan.factor_exact ..).trans
          (compile_exact s policy body _ _ (h.any (.mono a)) c)) ix
      · rw [Plan.need_iff, app_iff]
        exact exists_congr fun a => (Plan.joint_iff ..).trans
          (and_congr (compile_exact s policy _ ctx Γ h _) (ix a))
  | letE v e =>
    have iv := compile_exact s policy v ctx Γ h
    simp only [compile]
    split
    · rename_i a bound
      have use := let_principal (Γ := Γ) (c := c) bound
        (body := infer s e c) (fun b => infer_exact s (b :: Γ) e c)
      rw [Plan.joint_iff, Plan.joint_iff, Plan.guard_iff, Plan.under_iff, iv, use]
      rw [compile_exact s policy e _ _ (h.known _)]
      erw [signedRowCheck_exact, and_left_comm]
    · exact Plan.atBinding_iff policy iv (fun b => (Plan.factor_exact ..).trans
        (compile_exact s policy e _ _ (h.any b) c))
  | branch g y n =>
    rw [compile, Plan.joint_iff, Plan.joint_iff, branch_iff]
    exact and_congr (compile_exact s policy g ctx Γ h _) (and_congr
      (compile_exact s policy y ctx Γ h _) (compile_exact s policy n ctx Γ h _))
  | pair x y =>
    rw [compile, pairOptions_iff]
    erw [choosePair_iff]
    refine exists_congr fun p => and_congr_right fun _ => ?_
    rw [Plan.joint_iff, compile_exact s policy x ctx Γ h, compile_exact s policy y ctx Γ h]
  | fst x => rw [compile, fst_iff, compile_exact s policy x ctx Γ h]
  | snd x => rw [compile, snd_iff, compile_exact s policy x ctx Γ h]
  | emptyRecord => rw [compile, Plan.guard_iff, checkComp_iff, Typing.emptyRecord_iff]
  | record l x y =>
    have ix := compile_exact s policy x ctx Γ h
    have iy := compile_exact s policy y ctx Γ h
    simp only [compile]
    split
    · rename_i p bound
      rw [Plan.joint_iff, ix, iy, recordBound_iff bound]
    · rw [Plan.anyType_iff, record_iff]
      refine exists_congr fun a => ?_
      rw [Plan.anyType_iff]
      refine exists_congr fun b => ?_
      rw [Plan.joint_iff, Plan.joint_iff, Plan.guard_iff, Bool.and_eq_true, ix, iy]
      erw [checkSigned_exact, checkSigned_exact]
      exact ⟨fun ⟨⟨ht, hr⟩, hx, hy⟩ => ⟨hx, hy, ht, hr⟩,
        fun ⟨hx, hy, ht, hr⟩ => ⟨⟨ht, hr⟩, hx, hy⟩⟩
  | recordDefault =>
    rw [compile, Plan.no_iff]
    exact ⟨False.elim, fun h => by cases h⟩
  | field l x => rw [compile, field_iff, compile_exact s policy x ctx Γ h]
  | variant l x =>
    rw [compile, tagOptions_iff]
    erw [chooseTag_iff]
    exact exists_congr fun _ => and_congr_right fun _ => compile_exact s policy x ctx Γ h _
  | request op x =>
    rw [compile, Plan.joint_iff, Plan.joint_iff, Plan.guard_iff, Plan.guard_iff,
      request_iff, compile_exact s policy x ctx Γ h]
    exact and_congr Iff.rfl (and_congr (checkSigned_exact ..) (signedRowCheck_exact ..))
  | boundary b x => rw [compile, boundary_iff, compile_exact s policy x ctx Γ h]
  | handler op x y n =>
    have ix := compile_exact s policy x ctx Γ h
    simp only [compile]
    split
    · rename_i a bound
      rw [Plan.joint_iff, Plan.joint_iff, Plan.joint_iff, Plan.guard_iff, Plan.under_iff,
        Plan.under_iff, Plan.under_iff, ix, handler_principal bound]
      rw [compile_exact s policy y _ _ (h.known _),
        compile_exact s policy n _ _ ((h.known _).known _)]
      exact and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (signedRowCheck_exact ..)))
    · refine Plan.atHandler_iff ix (fun a =>
        (Plan.factor_exact ..).trans (compile_exact s policy y _ _ (h.any (.mono a)) c))
        (fun a => ?_)
      rw [Plan.factor_exact, Plan.under_iff]
      exact compile_exact s policy n _ _ ((h.any (.mono a)).known _) c
termination_by sizeOf e
decreasing_by all_goals subst_vars <;> simp_wf <;> omega

end Yulang.Demand
