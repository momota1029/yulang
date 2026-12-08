import Yulang.I146LocalCallBinderC698

/-! Finite captured-call elimination. Every generated call contributes
its actual required arrow, not a guessed callee type. Where the outgoing
code only retains the captured computation's immediate row, all local
call witnesses can share that row and keep their independent results. -/
namespace Yulang.I146.C698.Shared.Assembly

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open Yulang.I145.C697.Arrow (fnValue arrow_le)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)
open Yulang.CommonEffectTypeNormalisation (inter_upper_iff subtype_top)

def CallArrows (uses : List (Computation × Computation)) : List Common.Ty :=
  uses.map (fun call => Comp.arrow Common.model call.1 call.2)

def conjunction : List Common.Ty → Common.Ty
  | [] => .top
  | a::tail => .inter a (conjunction tail)

theorem conjunction_is_lower_for_all (t : Common.Ty) (ls : List Common.Ty) :
    Common.Subtype t (conjunction ls) ↔ ∀ a ∈ ls, Common.Subtype t a := by
  induction ls with
  | nil =>
    exact ⟨fun _ _ no => (by cases no),fun _ => subtype_top t⟩
  | cons a tail ih =>
    change Common.Subtype t (.inter a (conjunction tail)) ↔ _
    rw [inter_upper_iff,ih]
    exact ⟨fun ⟨l,r⟩ _ mem => (List.mem_cons.mp mem).elim (fun e => e.symm ▸ l) (fun h => r _ h),
      fun check => ⟨check _ List.mem_cons_self, fun z m => check z (List.mem_cons_of_mem _ m)⟩⟩

theorem finite_local_call_saturation {W : Type} (needs : W → List (Computation × Computation))
    (body : W → Common.Row → Computation) (out : Computation) :
    (∃ (w : W) (callee : Computation), (∀ arrow ∈ CallArrows (needs w), Common.Subtype callee.1 arrow) ∧
      Comp.le Common.model (fnValue callee (body w callee.2) Common.rowEmpty) out) ↔
    ∃ (w : W) (r : Common.Row), Comp.le Common.model
      (fnValue (conjunction (CallArrows (needs w)),r) (body w r) Common.rowEmpty) out := by
  constructor
  · rintro ⟨w,x,checks,typed⟩
    let minimalDomain : Computation := (conjunction (CallArrows (needs w)),x.2)
    have bound : Comp.le Common.model x minimalDomain :=
      ⟨(conjunction_is_lower_for_all _ _).mpr checks,Common.rowLe_refl _⟩
    have below : Comp.le Common.model (fnValue minimalDomain (body w x.2) Common.rowEmpty)
        (fnValue x (body w x.2) Common.rowEmpty) :=
      (arrow_le _ _ _ _ _ _).mpr ⟨bound,comp_refl _,Common.rowLe_refl _⟩
    exact ⟨w,x.2,le_trans _ _ _ below typed⟩
  · rintro ⟨w,r,closed⟩
    let canonical : Computation := (conjunction (CallArrows (needs w)),r)
    exact ⟨w,canonical,(conjunction_is_lower_for_all _ _).mp (Common.subtype_refl _),closed⟩

end Yulang.I146.C698.Shared.Assembly
