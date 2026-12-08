import Yulang.I145BatchPublicCodeC697

/-! Exact local contract of the executable specialization rule. It works
for higher nested types when the independent polarity test is satisfied.
No call-site data or declarations are hard-coded in the proof. -/
namespace Yulang.I145.C697.Emitter.FrameSemantics

open Core.PresenceGeneration
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Arrow
open Yulang.I145.C697.Clamp (Le)
open Yulang.I145.C697.Parametric (widening compatible_ty compatible_rows positive_row valuesPositive)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Common (rowEmpty rowLe rowLe_refl)

def fits (frame : Frame n) (γ : Name n → Computation) (o : Computation) : Prop :=
  (∀ u ∈ frame.valBounds, Common.Subtype o.1 (u.eval Common.model γ)) ∧
  (frame.pureArg = true → rowLe o.2 rowEmpty)

def localCode (frame : Frame n) (γ : Name n → Computation) (o : Computation) : Computation :=
  frame.body.eval Common.model (changed γ frame.argName o)

def frameInput (frame : Frame n) (γ : Name n → Computation) (a : Computation) : Computation :=
  fnValue a (localCode frame γ a) rowEmpty

theorem fits_down {frame : Frame n} {γ : Name n → Computation} {a b : Computation}
    (le : Le a b) (check : fits frame γ b) : fits frame γ a :=
  ⟨fun u h => Common.subtype_trans le.1 (check.1 u h),
    fun h => Common.rowLe_trans le.2 (check.2 h)⟩

theorem local_code_covariant (frame : Frame n) (γ : Name n → Computation)
    (h : valuesPositive (fun k => decide (k = frame.argName)) .pos frame.body.ty = true)
    (a b : Computation) (expands : Le a b) :
    Le (localCode frame γ a) (localCode frame γ b) := by
  have w : widening (fun k => decide (k = frame.argName))
      (changed γ frame.argName a) (changed γ frame.argName b) := by
    refine ⟨?_,?_⟩
    · intro j
      by_cases jK : j = frame.argName
      · subst j
        simpa only [changed_at] using expands
      · rw [changed_else _ _ _ _ jK,changed_else _ _ _ _ jK]
        exact comp_refl _
    · intro j diff
      have jK : j ≠ frame.argName := by simpa using diff
      rw [changed_else _ _ _ _ jK,changed_else _ _ _ _ jK]
  exact ⟨compatible_ty _ .pos _ _ _ w h,compatible_rows _ .pos _ _ _ w (positive_row _ _)⟩

theorem positional_specialize (frame : Frame n) (γ : Name n → Computation)
    (x : Code n) :
    (frame.body.subst (select frame.argName x)).eval Common.model γ =
      localCode frame γ (x.eval Common.model γ) := by
  rw [CompTerm.eval_subst]
  unfold localCode
  congr 1
  funext j
  by_cases k : j = frame.argName <;> simp [select,changed,k]

theorem positional_call_exact (frame : Frame n) (γ : Name n → Computation)
    (h : valuesPositive (fun k => decide (k = frame.argName)) .pos frame.body.ty = true)
    (r : Common.Row) (x out : Computation) :
    (∃ a, fits frame γ a ∧ readApp (fnValue a (localCode frame γ a) r) x out) ↔
    fits frame γ x ∧ Le (evalRows r (localCode frame γ x)) out := by
  constructor
  · rintro ⟨a,guard,typed⟩
    obtain ⟨rel,up⟩ := (fixed_function a (localCode frame γ a) x out r).mp typed
    exact ⟨fits_down rel guard,le_trans _ _ _ (rows_mono (rowLe_refl _)
      (local_code_covariant frame γ h x a rel)) up⟩
  · rintro ⟨okay,up⟩
    exact ⟨x,okay,(fixed_function _ _ _ _ _).mpr ⟨comp_refl _,up⟩⟩

theorem fits_emitted (frame : Frame n) (x : Code n) (γ : Name n → Computation) :
    AllNeeds γ (frame.valBounds.map (Need.val x.ty) ++
      (if frame.pureArg then [Need.eff x.row .empty] else [])) ↔
    fits frame γ (x.eval Common.model γ) := by
  cases h : frame.pureArg
  · simp [AllNeeds,fits,h,Need.Holds,CompTerm.eval]
  · simp only [h,↓reduceIte,AllNeeds,List.forall_mem_append,List.forall_mem_map,List.forall_mem_singleton,
      fits,true_implies,Need.Holds,CompTerm.eval]
    rfl

theorem actual_applyFrame_exact (frame : Frame n) (f x outStep : Step n)
    (ran : applyFrame frame f x = some outStep) (γ : Name n → Computation) (out : Computation) :
    (AllNeeds γ f.needs ∧ AllNeeds γ x.needs ∧
      ∃ a, fits frame γ a ∧
        readApp (fnValue a (localCode frame γ a) (f.code.row.eval Common.model γ))
          (x.code.eval Common.model γ) out) ↔
    (AllNeeds γ outStep.needs ∧ Le (outStep.code.eval Common.model γ) out) := by
  simp only [applyFrame] at ran
  split at ran
  · rename_i verified
    obtain rfl := Option.some.inj ran.symm
    have cov := (Bool.and_eq_true_iff.mp verified).1
    have applyModel := positional_call_exact frame γ cov (f.code.row.eval Common.model γ)
      (x.code.eval Common.model γ) out
    have ready := fits_emitted frame x.code γ
    have splitNeeds :
        AllNeeds γ (f.needs ++ x.needs ++ frame.valBounds.map (Need.val x.code.ty) ++
          if frame.pureArg then [Need.eff x.code.row .empty] else []) ↔
        AllNeeds γ f.needs ∧ AllNeeds γ x.needs ∧ fits frame γ (x.code.eval Common.model γ) := by
      rw [← ready]
      simp only [AllNeeds,List.forall_mem_append,and_assoc]
    have eq : (⟨(frame.body.subst (select frame.argName x.code)).ty,
        join f.code.row (frame.body.subst (select frame.argName x.code)).row⟩ : Code n).eval Common.model γ =
        evalRows (f.code.row.eval Common.model γ) (localCode frame γ (x.code.eval Common.model γ)) := by
      change (_, (join _ _).eval Common.model γ) = _
      rw [eval_join]
      exact congrArg (evalRows (f.code.row.eval Common.model γ)) (positional_specialize _ _ _)
    have e : Le (evalRows (f.code.row.eval Common.model γ)
        (localCode frame γ (x.code.eval Common.model γ))) out ↔
        Le ((⟨(frame.body.subst (select frame.argName x.code)).ty,
          join f.code.row (frame.body.subst (select frame.argName x.code)).row⟩ : Code n).eval
            Common.model γ) out := by
      rw [eq]
    exact (and_congr Iff.rfl (and_congr Iff.rfl applyModel)).trans
      ((by simp only [and_assoc] : _ ↔
        (AllNeeds γ f.needs ∧ AllNeeds γ x.needs ∧ fits frame γ (x.code.eval Common.model γ)) ∧
            Le (evalRows (f.code.row.eval Common.model γ)
              (localCode frame γ (x.code.eval Common.model γ))) out).trans
        (and_congr splitNeeds.symm e))
  · cases ran

end Yulang.I145.C697.Emitter.FrameSemantics
