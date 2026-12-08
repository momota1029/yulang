import Yulang.I146AutoCallbackModelsC698
import Yulang.I145DataPublicC698

/-! The fixed-arity compiler results are embedded into the new internal
atoms without altering semantics. Only the shared-tail branch has a
handler-visible head; ordinary operation production never changes arity. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter (Table AllNeeds)
open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead Rigid visibleName obvious)
open Yulang.I145.C697.Heads (Names Pending)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C698.Relation (fixedCap Lower)
open Yulang.I146.C698.Shared

abbrev LegacyDecode := @Yulang.I145.C697.Named.decode

def Centers (v : Fin n → Common.Ty) (env : Port n → Computation) : Prop :=
  ∀ c, env (.center c) = (v c,Common.rowEmpty)

def freshSlots (v : Fin n → Common.Ty) (locals : Fin cut → Computation) :
    Port n → Computation
  | .center c => (v c,Common.rowEmpty)
  | .site j => if h : j < cut then locals ⟨j,h⟩ else (.bottom,Common.rowEmpty)
  | _ => (.bottom,Common.rowEmpty)

theorem fresh_centers (v : Fin n → Common.Ty) (locals : Fin cut → Computation) :
    Centers v (freshSlots v locals) := fun _ => rfl

theorem ordinary_name_interp (arity cut : Nat) (v : Fin n → Common.Ty) (env : Port n → Computation)
    (agrees : Centers v env) (atom : Names (Rigid n) cut) (visible : visibleName atom = true) :
    decode arity env (liftName atom) =
      LegacyDecode (α := Rigid n ⊕ Fin cut) arity (Sum.elim (fixedCap v) (fun i => env (.site i.val))) atom := by
  cases atom with
  | operation k => rfl
  | parameter p =>
    cases p with
    | inr i => rfl
    | inl c =>
      cases c with
      | center i => exact agrees i
      | stray k => cases visible

theorem lift_ordinary_code (arity : Nat) (v : Fin n → Common.Ty) (env : Port n → Computation)
    (same : Centers v env) (c : CompTerm (Names (Rigid n) cut))
    (valid : ∀ w ∈ codeSlots c, visibleName w = true) :
    (c.rename liftName).eval Common.model (decode arity env) =
      c.eval Common.model (LegacyDecode arity (Sum.elim (fixedCap v) (fun i => env (.site i.val)))) := by
  rw [CompTerm.eval_rename]
  exact code_eval_agrees c _ _ (fun w h => ordinary_name_interp arity cut v env same w (valid w h))

theorem simple_draft_fields (z : RawRead n) (d : Draft n) (passed : simpleDraft z = some d) :
    d.allowed = [] ∧ d.code = z.after.body.rename liftName ∧
      (z.after.needs.all obvious = true) ∧ (∀ w ∈ codeSlots z.after.body, visibleName w = true) := by
  unfold simpleDraft at passed
  split at passed
  · rename_i joined
    obtain rfl := Option.some.inj passed.symm
    have all := Bool.and_eq_true_iff.mp joined
    exact ⟨rfl,rfl,all.1,fun w h => List.all_eq_true.mp all.2 w h⟩
  · cases passed

theorem ordinary_draft_models (z : RawRead n) (d : Draft n) (rd : Readback (Port n))
    (passed : simpleDraft z = some d) (accepted : checked d.allowed d.code = some rd)
    (arity : Nat) (v : Fin n → Common.Ty) (out : Computation) :
    (∃ locals : Fin z.limit → Computation,
       z.after.Up (LegacyDecode arity (Sum.elim (fixedCap v) locals)) out) ↔
      ∃ env : Port n → Computation, Centers v env ∧ rd.Up arity env out := by
  have spec := (checked_contract d.allowed d.code rd accepted).2.2
  obtain ⟨_,codeEq,needs,visible⟩ := simple_draft_fields z d passed
  constructor
  · rintro ⟨locals,_,le⟩
    let env := freshSlots v locals
    have same : (fun i : Fin z.limit => env (.site i.val)) = locals := by
      funext i
      simp [env,freshSlots,i.isLt]
    refine ⟨env,fresh_centers v locals,(spec _ _ _).mpr ?_⟩
    rw [codeEq,lift_ordinary_code arity v env (fresh_centers v locals) _ visible,same]
    exact le
  · rintro ⟨env,center,h⟩
    have semantic := (spec _ _ _).mp h
    rw [codeEq,lift_ordinary_code arity v env center _ visible] at semantic
    refine ⟨fun i => env (.site i.val),fun q m => ?_,semantic⟩
    exact Yulang.I145.C697.Emitter.FiniteAdapter.obvious_valid _ q (List.all_eq_true.mp needs q m)

theorem real_ordinary_ledger (table : Table n) (ast : Resolved s)
    (z : RawRead n) (live : Yulang.I145.C697.Emitter.FiniteAdapter.run table ast = some z)
    (d : Draft n) (pass : simpleDraft z = some d) (rd : Readback (Port n))
    (accept : checked d.allowed d.code = some rd) (v : Fin n → Common.Ty) (out : Computation) :
    presentation table ast = some rd ∧
      ((∃ locals : Fin z.limit → Computation,
        Lower (Yulang.I145.C697.Emitter.FiniteAdapter.semantics s z.limit (fixedCap v) locals) z.before out) ↔
        ∃ env : Port n → Computation, Centers v env ∧ rd.Up s env out) := by
  refine ⟨?_,?_⟩
  · simp [presentation,selectedDraft,ordinaryDraft,live,pass,accept]
  · exact (Yulang.I145.C697.Emitter.FiniteAdapter.run_retains_visited_models table ast z live (fixedCap v) out).trans
      (ordinary_draft_models z d rd pass accept s v out)

end Yulang.I146.C698.Shared.Assembly
