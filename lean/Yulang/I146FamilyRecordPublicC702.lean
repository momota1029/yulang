import Yulang.I146FamilyRecordLedgerC702
import Yulang.I145DataPublicC698

/-! Public exactness for symbolic finite records and their field reads.
All tables and centre assignments are quantified. The public route
and its actual finite ledger are the old ones. -/
namespace Yulang.I146.C702.Records

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C689
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter (Code Name Step Need Table Saved visit decode AllNeeds)
open Yulang.I145.C697.Emitter.FiniteAdapter (classify)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C696.Readback (codeSlots cleanCode cleanCode_eval code_eval_agrees)
open Yulang.I145.C698.Relation (Data data_visit_exact Lower)
open Yulang.I146.C698.Shared.Assembly (Port Centers liftName)
open Yulang.I146.C700.Conformance (FamilyExact)
open Yulang.I146.C700.Certified (centers_restored putCenters)
open Yulang.I146.C700.ReadbackTotal (existing_rename_clean checked_total_given_surface)
open Yulang.I146.C701.FamilyData

theorem same_resolved_declared_signatures (table : Table n) (v : Fin n → Common.Ty) :
    Yulang.I144.C693.GenericFamily.semantics (Yulang.I144.C693.GenericFamily.fromFamily table) v =
      SymbolicTyping.semantics table v := by
  induction table with
  | nil => rfl
  | cons ref tail ih =>
    simp only [Yulang.I144.C693.GenericFamily.fromFamily,Yulang.I144.C693.GenericFamily.semantics,
      SymbolicTyping.semantics,List.map_cons,List.cons.injEq] at ih ⊢
    exact ⟨rfl,ih⟩

theorem cheap_named_check_is_valid (γ : Name n → Computation) {q : Need n} (good : Cheap q) :
    q.Holds γ := by
  cases good with
  | unit => exact Common.subtype_refl _
  | empty => exact Common.exactEmpty_below_width
  | record tag h t => exact (Yulang.CommonRecordTargetProfiles.subtype_emptyRecord_iff _).mpr rfl

theorem named_visited_record_has_independent_source_meaning (table : Table n) (t : Resolved 1)
    (q : Step n) (data : Data t) (visited : visit table [] t 0 = some (q,0))
    (proof : ∀ w ∈ q.needs, Cheap w) (v : Fin n → Common.Ty) (free : Nat → Computation)
    (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,t⟩) v out ↔
      Comp.le Common.model (q.code.eval Common.model (decode v free)) out := by
  have h := (data_visit_exact table v free t data [] 0 0 q visited).2.2 out
  rw [same_resolved_declared_signatures] at h
  refine h.trans ?_
  exact ⟨And.right,fun yes => ⟨fun w mem => cheap_named_check_is_valid _ (proof w mem),yes⟩⟩

theorem declared_centers_are_preserved_by_the_record_readback (q : Step n) (noLocal : CodeNoLocal q.code)
    (v : Fin n → Common.Ty) (ρ : Port n → Computation) (centers : Centers v ρ)
    (free : Nat → Computation) :
    (existingDraft q).code.eval Common.model (Yulang.I146.C698.Shared.decode 1 ρ) =
      q.code.eval Common.model (decode v free) := by
  change ((cleanCode (q.code.rename (classify 0))).rename liftName).eval Common.model (Yulang.I146.C698.Shared.decode 1 ρ) = _
  rw [CompTerm.eval_rename,cleanCode_eval,CompTerm.eval_rename]
  apply code_eval_agrees
  intro key mem
  cases key with
  | operation op => rfl
  | parameter q =>
    cases q with
    | center k => exact centers k
    | localSlot k => exact False.elim (noLocal _ mem)

theorem record_public_view_is_checked (q : Step n) (surface : Existing q.code.ty) :
    ∃ rd : Yulang.I146.C698.Shared.Readback (Port n),
      Yulang.I146.C698.Shared.checked [] (existingDraft q).code = some rd := by
  have printed : Existing (existingDraft q).code.ty := by
    have rigid := existing_rename _ (classify 0) surface
    exact existing_rename_clean _ liftName rigid
  apply checked_total_given_surface [] _ printed
  intro key hit
  change Yulang.I146.C698.Shared.Name.visible key ∈ codeSlots ((flatAfter q).body.rename liftName) at hit
  rw [rename_code_slots] at hit
  obtain ⟨old,_,eq⟩ := List.mem_map.mp hit
  exact False.elim (lifted_name_not_visible old key eq)

theorem actual_record_stage_is_exact (table : Table n) (t : Resolved 1) (q : Step n)
    (data : Data t) (visited : visit table [] t 0 = some (q,0))
    (proof : ∀ w ∈ q.needs, Cheap w) (names : CodeNoLocal q.code) (surface : Existing q.code.ty) :
    FamilyExact (⟨table,t⟩ : SymbolicEntry.Input n) := by
  obtain ⟨r,done⟩ := record_public_view_is_checked q surface
  have actual := constructed_data_uses_the_actual_existing_public_draft table t q visited proof names
  have up := (Yulang.I146.C698.Shared.checked_contract _ _ _ done).2.2
  refine ⟨r,?_,?_⟩
  · change (Yulang.I146.C698.Shared.Assembly.selectedDraft table t).bind
      (fun d => Yulang.I146.C698.Shared.checked d.allowed d.code) = some r
    simpa only [actual,bind,Option.bind_some,existingDraft] using done
  · intro v out
    let empty : Nat → Computation := fun _ => (.bottom,Common.rowEmpty)
    refine (named_visited_record_has_independent_source_meaning table t q data visited proof v empty out).trans ?_
    constructor
    · intro ok
      let ρ := putCenters v (fun _ : Port n => (.bottom,Common.rowEmpty))
      have correct : Centers v ρ := centers_restored _ _
      refine ⟨ρ,correct,(up 1 ρ out).mpr ?_⟩
      rw [declared_centers_are_preserved_by_the_record_readback q names v ρ correct empty]
      exact ok
    · rintro ⟨ρ,center,read⟩
      have yes := (up 1 ρ out).mp read
      rwa [declared_centers_are_preserved_by_the_record_readback q names v ρ center empty] at yes

theorem every_symbolic_record_spine_returns_one_actual_checked_scheme (table : Table n) (fields : Spine table) :
    FamilyExact (⟨table,source fields⟩ : SymbolicEntry.Input n) :=
  actual_record_stage_is_exact table _ _ (record_spine_has_ordinary_source_rules fields)
    (visits_exactly_the_ordinary_record_constructor fields [] 0) (closed_record_needs_are_covered fields)
    (folded_record_has_no_local_number fields) (folded_record_is_printable fields)

theorem any_existing_symbolic_field_returns_one_checked_scheme
    (table : Table n) (fields : Spine table) (key : Nat) (e : Expr table)
    (found : lookup key fields = some e) :
    FamilyExact (⟨table,fieldSource key fields⟩ : SymbolicEntry.Input n) :=
  actual_record_stage_is_exact table _ _ (.field key (record_spine_has_ordinary_source_rules fields))
    (visits_requested_field_with_the_entire_record_row fields key e found [] 0)
    (closed_record_needs_are_covered fields)
    (field_projection_has_no_local_number fields e) (data_type_existing e)

end Yulang.I146.C702.Records
