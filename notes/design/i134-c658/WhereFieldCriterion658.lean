import OpaqueElection657

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653

namespace C658Where

/-- Exact for one field capture in the present direct-cycle detector:
a cyclic payload only matters when an authored where argument is
literally that first-position binder. Nested and other inspections
are not classified by this criterion. -/
theorem direct_field_demands_cyclic_payload_iff658 (h : HeadRead) (ws : List WhereAt)
    (field binder : String) (k : Nat) (head : h.head.first = .record field (.var binder)) :
    seenWhereCycle h (.record field (.cycle k)) ws = true ↔
      ∃ w ∈ ws, Pat.var binder ∈ w.clause.args := by
  have fit : firstMatch (.record field (.cycle k)) h = true := by
    simp [firstMatch,head,visit,Test.under]
  have cap : capForWhere h (.record field (.cycle k)) =
    [⟨binder,0,⟨h.headerSite.lo,h.headerSite.hi⟩,[0],.cycle k⟩] := by
    simp [capForWhere,head,captured]
  have arg (p : Pat) :
      (match p with
       | .var n => (capForWhere h (.record field (.cycle k))).any (fun c => c.name == n && hasDirectCycle c.shape)
       | _ => false) = true ↔ p = .var binder := by
    cases p with
    | var name => simpa [cap,hasDirectCycle] using (eq_comm : binder = name ↔ name = binder)
    | nominal name => simp
    | list inner => simp
    | record name inner => simp
  simp only [seenWhereCycle,fit,Bool.true_and,List.any_eq_true]
  exact ⟨fun ⟨w,m,p,pm,eq⟩ => ⟨w,m,(arg p).mp eq ▸ pm⟩,
    fun ⟨w,m,pm⟩ => ⟨w,m,.var binder,pm,(arg (.var binder)).mpr rfl⟩⟩

theorem direct_field_nominal_payload_does_not_cycle658 (h : HeadRead) (ws : List WhereAt)
    (field binder value : String) (head : h.head.first = .record field (.var binder)) :
    seenWhereCycle h (.record field (.nominal value)) ws = false := by
  have cap : capForWhere h (.record field (.nominal value)) =
    [⟨binder,0,⟨h.headerSite.lo,h.headerSite.hi⟩,[0],.nominal value⟩] := by
    simp [capForWhere,head,captured]
  have arg (p : Pat) :
      (match p with
       | .var n => (capForWhere h (.record field (.nominal value))).any (fun c => c.name == n && hasDirectCycle c.shape)
       | _ => false) = false := by
    cases p <;> simp [cap,hasDirectCycle]
  unfold seenWhereCycle
  apply Bool.and_eq_false_iff.mpr
  right
  apply List.any_eq_false.mpr
  intro w _ hw
  obtain ⟨p,_,hp⟩ := List.any_eq_true.mp hw
  exact Bool.false_ne_true ((arg p).symm.trans hp)

#print axioms direct_field_demands_cyclic_payload_iff658
#print axioms direct_field_nominal_payload_does_not_cycle658
end C658Where
