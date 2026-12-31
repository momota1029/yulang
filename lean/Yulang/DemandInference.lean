import Yulang.DemandIntroduction

/-!
# Demand inference for the signed structural core

A program has an open residual query at each result computation. A successful
path produces its requirements on the environment, without inspecting an
environment while generating the query. A conditional least result can discharge
a let directly. Otherwise the body selects demands for the supplier.
Remaining choices are explicit, including
a single computation for an application or a handler.
-/

namespace Yulang.Demand

open RecursiveEffects SignedStructural
open Inference (Comp CompTerm)
open StructuralDecisions (checkSigned checkSigned_exact signedRowCheck signedRowCheck_exact)

variable {d : Nat} {K Op : Type} [DecidableEq K]
local notation "M" => model d K
local notation "V" => rowView d K
local notation "A" => RowInference.signedAlgebra d K
local notation "C" => Comp M

def inferWith (mode : Policy) (s : Op → Signature M K) : Expr Op K (Fin d) → C → Query C
  | .var n, c => ask n c
  | .lit b, c => test (checkComp (Comp.pure M ((M).base b)) c)
  | .lam x, c => lambda (inferWith mode s x) c.1 c.2
  | .app f x, c =>
      let use := fun a => both (inferWith mode s f (Comp.arrow M a c, c.2)) (inferWith mode s x a)
      match principal s x with
      | some a => use a
      | none => pick use
  | .letE v e, c =>
      let body := inferWith mode s e c
      match principal s v with
      | some a =>
        both (inferWith mode s v a) (both (test (signedRowCheck a.2 c.2))
          (close (Comp.pure M a.1) body))
      | none => discharge mode v.isValue c.2 (inferWith mode s v) body
  | .branch g y n, c =>
      both (inferWith mode s g (.base .bool, c.2)) (both (inferWith mode s y c) (inferWith mode s n c))
  | .pair x y, c => product (inferWith mode s x) (inferWith mode s y) c.1 c.2
  | .fst x, c => inferWith mode s x (.pair c.1 .top, c.2)
  | .snd x, c => inferWith mode s x (.pair .top c.1, c.2)
  | .emptyRecord, c => test (checkComp (Comp.pure M (M).emptyRecord) c)
  | .record l x y, c => pickTy fun a => pickTy fun b =>
      both (inferWith mode s x (a, c.2)) (both (inferWith mode s y (b, c.2))
        (both (test (checkSigned b .emptyRecord)) (test (checkSigned (.record l a b) c.1))))
  | .recordDefault _ _ _, _ => .fail
  | .field l x, c => inferWith mode s x (.record l c.1 .emptyRecord, c.2)
  | .variant l x, c => tagged l (inferWith mode s x) c.1 c.2
  | .request op x, c =>
      both (inferWith mode s x ((s op).input, c.2)) (both (test (checkSigned (s op).output c.1))
        (test (signedRowCheck ((A).join ((A).head (s op).key)
          (RowInference.keysRow A (s op).extra)) c.2)))
  | .boundary b x, c => inferWith mode s x (c.1, (inverse b).row A c.2)
  | .handler op x y n, c => pick fun i =>
      let resume := Comp.pure M (Comp.arrow M (Comp.pure M (s op).output) i)
      both (inferWith mode s x i) (both (close (Comp.pure M i.1) (inferWith mode s y c))
        (both (close resume (close (Comp.pure M (s op).input) (inferWith mode s n c)))
          (test (signedRowCheck ((A).residual [(s op).key] i.2) c.2))))

variable (s : Op → Signature (model d K) K)
  (Γ : List (Binding (model d K) Op K (Fin d))) (e : Expr Op K (Fin d))
  (c : Comp (model d K))

theorem inferWith_exact (mode : Policy) :
    Sat (BindingLookup M V s Γ) (inferWith mode s e c) ↔ Typing M V s Γ e c := by
  induction e generalizing Γ c with
  | var => rw [inferWith, sat_ask, Typing.var_iff]
  | lit => rw [inferWith, sat_test, checkComp_iff, Typing.lit_iff]
  | lam x ih =>
    rw [inferWith]
    exact sat_lambda _ _ ih
  | app f x ihf ihx =>
    simp only [inferWith]
    split
    · rename_i a h
      rw [sat_both, ihf, ihx, app_principal h]
    · simp only [sat_pick, sat_both, ihf, ihx, app_iff]
  | letE v body ihv ihb =>
    simp only [inferWith]
    split
    · rename_i a h
      rw [sat_both, ihv, sat_both, sat_test, sat_close, ihb,
        let_principal h (fun b => ihb (b :: Γ) c)]
      exact and_congr Iff.rfl (and_congr (signedRowCheck_exact ..) Iff.rfl)
    · exact sat_discharge mode (ihv Γ) (fun b => ihb (b :: Γ) c)
  | branch g y n ig iy ino =>
    simp only [inferWith, sat_both, ig, iy, ino, branch_iff]
  | pair x y ix iy =>
    rw [inferWith]
    exact sat_product _ _ (ix Γ) (iy Γ)
  | fst x ih => rw [inferWith, ih, fst_iff]
  | snd x ih => rw [inferWith, ih, snd_iff]
  | emptyRecord => rw [inferWith, sat_test, checkComp_iff, Typing.emptyRecord_iff]
  | record l x y ix iy =>
    simp only [inferWith, sat_pickTy, sat_both, ix, iy, sat_test, checkSigned_exact, record_iff]
    exact exists_congr fun _ => exists_congr fun _ => and_congr Iff.rfl
      (and_congr Iff.rfl (and_congr Iff.rfl (checkSigned_exact ..)))
  | recordDefault =>
    rw [inferWith]
    constructor
    · exact False.elim
    · intro h; cases h
  | field l x ih => rw [inferWith, ih, field_iff]
  | variant l x ih =>
    rw [inferWith]
    exact sat_tagged _ _ l (ih Γ)
  | request op x ih =>
    rw [inferWith, sat_both, ih, sat_both, sat_test, sat_test, request_iff]
    exact and_congr Iff.rfl (and_congr (checkSigned_exact ..) (signedRowCheck_exact ..))
  | boundary b x ih => rw [inferWith, ih, boundary_iff]
  | handler op x y n ix iy ino =>
    simp only [inferWith, sat_pick, sat_both, sat_close, ix, iy, ino, sat_test, handler_iff]
    exact exists_congr fun _ => and_congr Iff.rfl (and_congr Iff.rfl
      (and_congr Iff.rfl (signedRowCheck_exact ..)))

/-- Full pruning is the reference policy for the minimum-size theorems. -/
abbrev infer := inferWith .full s e c

theorem infer_exact :
    Sat (BindingLookup M V s Γ) (infer s e c) ↔ Typing M V s Γ e c :=
  inferWith_exact s Γ e c .full

theorem policy_independent (mode : Policy) :
    Sat (BindingLookup M V s Γ) (inferWith mode s e c) ↔
      Sat (BindingLookup M V s Γ) (infer s e c) :=
  (inferWith_exact s Γ e c mode).trans (infer_exact s Γ e c).symm

/-- The old formula and the open query give the same answers under every
assignment representing the given signature and environment. -/
theorem generate_iff_infer {α : Type} (sig : Signatures Op K α) (ctx : SchemeEnv K (Fin d) α)
    (ρ : α → C) (out : CompTerm α) (henv : EnvRel M V s ρ ctx Γ) (hsig : SigRel M ρ sig s) :
    (generate sig ctx e out).Holds M V ρ ↔
      Sat (BindingLookup M V s Γ) (infer s e (out.eval M ρ)) :=
  (generate_models_iff_typing M V s e sig ctx Γ ρ out henv hsig).trans (infer_exact ..).symm

/-- A checker with no lookup oracle for a closed term. -/
def check (tape : List (Comp (model d K) ⊕ Bool)) : Bool :=
  match (infer s e c).run tape with
  | some [] => true
  | _ => false

theorem check_exact :
    (∃ tape, check s e c tape = true) ↔ Typing M V s [] e c := by
  rw [← infer_exact, Sat, Search.accept_iff_run]
  constructor
  · rintro ⟨t, h⟩
    unfold check at h
    split at h
    · exact ⟨t, [], by assumption, by simp [Covers]⟩
    · contradiction
  · rintro ⟨t, _ | ⟨z, zs⟩, h, henv⟩
    · exact ⟨t, by simp [check, h]⟩
    · have impossible := henv z (by simp)
      simp [BindingLookup] at impossible

end Yulang.Demand
