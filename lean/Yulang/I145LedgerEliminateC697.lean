import Yulang.I145LedgerPartitionC697

/-! Exact elimination for the genuine lambda ledger. No covariance
assumption on the body: arbitrary contravariant occurrences are safe
under mutual inclusion, and forced purity observes equality of rows. -/
namespace Yulang.I145.C697.Emitter

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Clamp (Le VE code_equiv le_equiv upper_left)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff)
open Yulang.I145.C697.Surface (Existing)

def LambdaModel (γ : Name n → Computation) (k : Name n) (body : Code n) (a : Computation) :
    Computation :=
  fnValue a (body.eval Common.model (changed γ k a)) Common.rowEmpty

theorem lambda_model_equiv (γ : Name n → Computation) (k : Name n) (body : Code n)
    (vis : Existing body.ty) (a b : Computation) (val : VE a.1 b.1) (row : a.2 = b.2) :
    Le (LambdaModel γ k body a) (LambdaModel γ k body b) ∧
      Le (LambdaModel γ k body b) (LambdaModel γ k body a) := by
  have agreeRows j : (changed γ k a j).2 = (changed γ k b j).2 := by
    by_cases eq : j = k
    · subst j
      simpa only [changed_at] using row
    · rw [changed_else _ _ _ _ eq,changed_else _ _ _ _ eq]
  have agreeVals j : VE (changed γ k a j).1 (changed γ k b j).1 := by
    by_cases eq : j = k
    · subst j
      simpa only [changed_at] using val
    · rw [changed_else _ _ _ _ eq,changed_else _ _ _ _ eq]
      exact ⟨Common.subtype_refl _,Common.subtype_refl _⟩
  have eq := code_equiv _ _ agreeRows agreeVals body vis
  refine ⟨(arrow_le _ _ _ _ _ _).mpr ⟨⟨val.2,?_⟩,eq.1,Common.rowLe_refl _⟩,
    (arrow_le _ _ _ _ _ _).mpr ⟨⟨val.1,?_⟩,eq.2,Common.rowLe_refl _⟩⟩
  · exact fun j h => row.symm ▸ h
  · exact fun j h => row ▸ h

theorem fold_meet (bounds : List (Ty n)) (start : Ty n) (γ : Name n → Computation)
    (v : Common.Ty) :
    Common.Subtype v ((bounds.foldl meet start).eval Common.model γ) ↔
      Common.Subtype v (start.eval Common.model γ) ∧
      (∀ t ∈ bounds, Common.Subtype v (t.eval Common.model γ)) := by
  induction bounds generalizing start with
  | nil =>
    exact ⟨fun h => ⟨h,fun _ no => by cases no⟩,And.left⟩
  | cons a as ih =>
    rw [List.foldl_cons,ih]
    have e := eval_meet start a γ
    have point :
        Common.Subtype v ((meet start a).eval Common.model γ) ↔
          Common.Subtype v (start.eval Common.model γ) ∧ Common.Subtype v (a.eval Common.model γ) :=
      (⟨fun h => Common.subtype_trans h e.1,fun h => Common.subtype_trans h e.2⟩ : _ ↔
        Common.Subtype v (.inter (start.eval Common.model γ) (a.eval Common.model γ))).trans
        (inter_upper_iff _ _ _)
    simp [point,and_assoc]

def domainTerm (k : Name n) (p : Bounds n) : Code n :=
  ⟨p.up.foldl meet (.var k),if p.pureArg then .empty else .var k⟩

def clampValue (γ : Name n → Computation) (k : Name n) (b : Bounds n)
    (free : Computation) : Computation :=
  (domainTerm k b).eval Common.model (changed γ k free)

theorem clampRow (γ : Name n → Computation) (k : Name n) (b : Bounds n)
    (free : Computation) :
    (clampValue γ k b free).2 = if b.pureArg then Common.rowEmpty else free.2 := by
  unfold clampValue
  cases h : b.pureArg <;> simp [domainTerm,CompTerm.eval,RowTerm.eval,h] <;> rfl

theorem survives (k : Name n) (goals : List (Need n)) (p q : Bounds n)
    (ran : goals.foldlM (collect k) p = some q)
    (init : ∀ t ∈ p.up, k ∉ Yulang.I145.C696.Readback.typeSlots t) :
    ∀ t ∈ q.up, k ∉ Yulang.I145.C696.Readback.typeSlots t := by
  induction goals generalizing p with
  | nil =>
    obtain rfl := Option.some.inj ran.symm
    exact init
  | cons g gs ih =>
    cases one : collect k p g with
    | none => simp [List.foldlM_cons,one] at ran
    | some next =>
      simp only [List.foldlM_cons,one] at ran
      apply ih next ran
      unfold collect at one
      split at one
      · obtain rfl := Option.some.inj one.symm
        exact init
      · split at one
        · obtain rfl := Option.some.inj one.symm
          exact init
        · split at one
          · rename_i _ key upper _ _
            split at one
            · rename_i accepted
              obtain rfl := Option.some.inj one.symm
              intro t ht
              have membership : t ∈ p.up ∨ t = upper := by simpa using ht
              rcases membership with old | rfl
              · exact init t old
              · simpa using accepted.2
            · cases one
          · split at one
            · obtain rfl := Option.some.inj one.symm
              exact init
            · cases one
          · cases one

theorem clamp_bounds (γ : Name n → Computation) (k : Name n) (b : Bounds n)
    (cov : ∀ t ∈ b.up, k ∉ Yulang.I145.C696.Readback.typeSlots t)
    (free : Computation) :
    (∀ t ∈ b.up, Common.Subtype (clampValue γ k b free).1 (t.eval Common.model γ)) ∧
    (b.pureArg = true → Common.rowLe (clampValue γ k b free).2 Common.rowEmpty) := by
  have fitting := (fold_meet b.up (.var k) (changed γ k free) _).mp
    (Common.subtype_refl _ : Common.Subtype (clampValue γ k b free).1 (clampValue γ k b free).1)
  refine ⟨fun t mem => ?_,fun h => ?_⟩
  · have fromChanged := fitting.2 t mem
    rwa [unchangedTy γ k free t (cov t mem)] at fromChanged
  · rw [clampRow, h]
    exact Common.rowLe_refl _

theorem clamp_fixed_point (γ : Name n → Computation) (k : Name n) (b : Bounds n)
    (cov : ∀ t ∈ b.up, k ∉ Yulang.I145.C696.Readback.typeSlots t)
    (free : Computation) (fit : BoundMeaning γ free b) :
    VE (clampValue γ k b free).1 free.1 ∧ (clampValue γ k b free).2 = free.2 := by
  have same : (TyTerm.var k).eval Common.model (changed γ k free) = free.1 := by
    change (changed γ k free k).1 = free.1
    simp
  have back : Common.Subtype free.1 (clampValue γ k b free).1 :=
    (fold_meet b.up (.var k) (changed γ k free) free.1).mpr
      ⟨same ▸ Common.subtype_refl _,fun t mem => (unchangedTy γ k free t (cov t mem)).symm ▸ fit.1 t mem⟩
  have forth := (fold_meet b.up (.var k) (changed γ k free) _).mp
    (Common.subtype_refl _ : Common.Subtype (clampValue γ k b free).1 (clampValue γ k b free).1)
  refine ⟨⟨same ▸ forth.1,back⟩,?_⟩
  rw [clampRow]
  cases h : b.pureArg
  · rfl
  · exact Common.rowLe_antisymm (Common.rowEmpty_le _) (fit.2.1 h)

theorem lambda_readback (γ : Name n → Computation) (k : Name n) (b : Bounds n)
    (body : Code n) (free : Computation) :
    (CompTerm.pure (.arrow (domainTerm k b).ty (domainTerm k b).row
      (body.subst (select k (domainTerm k b))).ty (body.subst (select k (domainTerm k b))).row)).eval
      Common.model (changed γ k free) =
    LambdaModel γ k body (clampValue γ k b free) := by
  have eq : (body.subst (select k (domainTerm k b))).eval Common.model (changed γ k free) =
      body.eval Common.model (changed γ k (clampValue γ k b free)) := by
    rw [CompTerm.eval_subst]
    congr 1
    funext j
    by_cases h : j = k
    · subst j
      simp [select,clampValue]
    · simp [select,changed,h]
  change fnValue (clampValue γ k b free)
    ((body.subst (select k (domainTerm k b))).eval Common.model (changed γ k free)) _ = _
  rw [eq]
  rfl

theorem actual_lambda_eliminates_local (k : Name n) (before after : Step n)
    (ran : makeLambda k before = some after) (vis : Existing before.code.ty)
    (γ : Name n → Computation) (out : Computation) :
    (∃ a, AllNeeds (changed γ k a) before.needs ∧ Le (LambdaModel γ k before.code a) out) ↔
    (AllNeeds γ after.needs ∧ ∃ free,
      Le (after.code.eval Common.model (changed γ k free)) out) := by
  cases check : before.needs.foldlM (collect k) {} with
  | none => simp [makeLambda,check] at ran
  | some b =>
    have cov := survives k before.needs {} b check (fun _ no => by cases no)
    simp only [makeLambda,check] at ran
    have eq :
        (some ⟨CompTerm.pure (.arrow (domainTerm k b).ty (domainTerm k b).row
          (before.code.subst (select k (domainTerm k b))).ty
          (before.code.subst (select k (domainTerm k b))).row),b.pass,
          some ⟨k,b.up,b.pureArg,before.code⟩⟩ : Option (Step n)) = some after := ran
    obtain rfl := Option.some.inj eq.symm
    constructor
    · rintro ⟨a,all,le⟩
      have fit := (collected_exact k γ a before.needs b check).mpr all
      refine ⟨fit.2.2,a,?_⟩
      rw [lambda_readback]
      have fix := clamp_fixed_point γ k b cov a fit
      exact le_trans _ _ _ (lambda_model_equiv γ k before.code vis _ _ fix.1 fix.2).1 le
    · rintro ⟨pass,a,le⟩
      rw [lambda_readback] at le
      have fit := clamp_bounds γ k b cov a
      exact ⟨clampValue γ k b a,(collected_exact k γ _ before.needs b check).mp
        ⟨fit.1,fit.2,pass⟩,le⟩

end Yulang.I145.C697.Emitter
