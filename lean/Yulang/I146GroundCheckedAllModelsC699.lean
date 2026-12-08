import Yulang.I146GroundAllSuccessfulModelsC699

/-! Every accepted scalar-ground code returned by the common internal
checker has precisely the source's upper models. This assertion is
about successful ground drafts; it does not hide a success premise in
the eventual source-only fragment declaration. -/
namespace Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open Yulang.I142.C677 (Input External Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C698.Shared.Assembly.Ground (Code external)
open Yulang.I146.C699.Local (correlatedDisplay correlatedDraft)

theorem authored_context_exact (i : Input s) (γ : Port n → Computation) :
    arity s γ (i.context.map external) = Yulang.I142.C677.declaredContext i := by
  unfold arity Yulang.I142.C677.declaredContext
  rw [List.map_map]
  apply List.map_congr_left
  intro term mem
  apply congrArg CommonEffectRecursiveSource.Binding.mono
  change valCode s γ (external term) = term.eval s
  apply Prod.ext
  · change (term.value.rename Empty.elim).eval Common.model (decode s γ) = term.value.eval Common.model Empty.elim
    rw [TyTerm.eval_rename]
    congr 1
    funext no
    exact no.elim
  · exact raw_rows_eval s γ term.immediate

theorem initial_ground_name_bound (i : Input s) : Env 0 (i.context.map (external (n := n))) := by
  intro term m
  obtain ⟨given,_,rfl⟩ := List.mem_map.mp m
  exact external_bound _ given

theorem authored_ground_draft_exact (i : Input s) (d : Draft n)
    (ran : Yulang.I146.C698.Shared.Assembly.Ground.draft i = some d)
    (γ : Port n → Computation) (out : Computation) :
    Declarative i out ↔ Comp.le Common.model (valCode s γ d.code) out := by
  unfold Yulang.I146.C698.Shared.Assembly.Ground.draft at ran
  simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
  obtain ⟨term,last,walk,selected⟩ := ran
  split at selected
  · cases selected
  · obtain rfl := Option.some.inj selected.symm
    have min := successful_ground_walk_all_models i.declarations i.body _ 0 last term
      (initial_ground_name_bound i) walk γ out
    rwa [authored_context_exact] at min

theorem checked_ground_arm_exact (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (ran : Yulang.I146.C698.Shared.Assembly.Ground.draft i = some d)
    (checkedD : checked d.allowed d.code = some rd) :
    correlatedDisplay (Program.ground (n := n) i) = some rd ∧
    ∀ γ out, Declarative i out ↔ rd.Up s γ out := by
  refine ⟨?_,?_⟩
  · simp [correlatedDisplay,correlatedDraft,ran,checkedD]
  · intro γ out
    exact (authored_ground_draft_exact i d ran γ out).trans
      (((checked_contract d.allowed d.code rd checkedD).2.2 s γ out).symm)

theorem checked_ground_arm_principal (i : Input s) (d : Draft n) (rd : Readback (Port n))
    (ran : Yulang.I146.C698.Shared.Assembly.Ground.draft i = some d)
    (checkedD : checked d.allowed d.code = some rd) :
    ∀ out, Declarative i out ↔ ∃ γ, rd.Up s γ out := by
  intro out
  have sem := (checked_ground_arm_exact i d rd ran checkedD).2
  exact ⟨fun t => ⟨fun _ => (.bottom,Common.rowEmpty),(sem _ _).mp t⟩,
    fun ⟨γ,t⟩ => (sem γ _).mpr t⟩

end Yulang.I146.C699.Local.GroundScope
