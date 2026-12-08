import Yulang.I146OpenRecordClosureReadbackC702

/-! Generic comparison for a successful repaired close with one
formal, under any independent lexical body rule and an existing body
type. In particular, no record spine or particular result is an
input to the actual visitor. Totality on arbitrary DataPlus bodies
is not claimed. -/
namespace Yulang.I146.C702.Records.Open

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C696.Readback (codeSlots code_eval_agrees)
open Yulang.I145.C698.Relation (DataPlus env_empty lexically_opened_body ordinary_quantified_lambda_at
  decoded_slot_update updateSlot)
open Yulang.I146.C698.Shared.Assembly (Port Centers Draft liftName)
open Yulang.I146.C700.Certified (putCenters centers_restored)

theorem generic_repair_readback_is_the_actual_named_close (table : Table n) (body : Resolved 1)
    (d : Draft n) (read : repairedDraft table (.lam body) = some d) :
    ∃ before after,
      visit table [.mono (.var (localName 0))] body 1 = some (before,1) ∧
      afterWidth (localName 0) before = some after ∧ after.needs = [] ∧
      (∀ k ∈ codeSlots after.code, Allowed k) ∧
      d = ⟨[],after.code.rename (liftName ∘ classify 1)⟩ := by
  simp only [repairedDraft,bind,Option.bind_eq_some_iff,Prod.exists] at read
  obtain ⟨before,next,visited,after,closed,present⟩ := read
  split at present
  · rename_i gate
    have all := Bool.and_eq_true_iff.mp gate
    have l := Bool.and_eq_true_iff.mp all.1
    obtain rfl : next = 1 := eq_of_beq l.1
    have z : after.needs = [] := List.isEmpty_iff.mp l.2
    have s (k : Name n) (hit : k ∈ codeSlots after.code) : Allowed k :=
      (scopeTest_iff_allows k).mp (List.all_eq_true.mp all.2 k hit)
    exact ⟨before,after,visited,closed,z,s,(Option.some.inj present).symm⟩
  · cases present

theorem port_realvaluation_for_any_safely_named_closure (code : Code n)
    (owns : ∀ k ∈ codeSlots code, Allowed k) (v : Fin n → Common.Ty)
    (ρ : Port n → Computation) (centers : Centers v ρ) (free : Nat → Computation) :
    (code.rename (liftName ∘ classify 1)).eval Common.model (Yulang.I146.C698.Shared.decode 1 ρ) =
      code.eval Common.model (decode v (updateSlot free 0 (ρ (.site 0)))) := by
  rw [CompTerm.eval_rename]
  apply code_eval_agrees
  intro k mem
  have nam := owns k mem
  cases k with
  | operation op => rfl
  | parameter p =>
    cases p with
    | center c => exact centers c
    | localSlot j =>
      change j = 0 at nam
      subst j
      rfl

theorem exact_on_any_successful_one_formal_repair
    (table : Table n) (body : Resolved 1) (grammar : DataPlus body)
    (inner : Step n) (visitBody : visit table [.mono (.var (localName 0))] body 1 = some (inner,1))
    (insidePrintable : Existing inner.code.ty)
    (r : Yulang.I146.C698.Shared.Readback (Port n))
    (read : repairedReadback table (.lam body) = some r) (v : Fin n → Common.Ty) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,.lam body⟩) v out ↔
      ∃ ρ, Centers v ρ ∧ r.Up 1 ρ out := by
  simp only [repairedReadback,bind,Option.bind_eq_some_iff] at read
  obtain ⟨d,dr,shown⟩ := read
  obtain ⟨first,close,actual,made,empty,boundedNames,rfl⟩ :=
    generic_repair_readback_is_the_actual_named_close table body d dr
  have same : first = inner := congrArg Prod.fst (Option.some.inj (actual.symm.trans visitBody))
  subst first
  let free : Nat → Computation := fun _ => (.bottom,Common.rowEmpty)
  have opened := (lexically_opened_body (v := v) (slots := free) (first := 0) (env := [])
    (Γ := []) grammar (fun a => env_empty _ _) visitBody).2
  have trimmed : ∀ a, Yulang.I145.C698.Relation.ExactAt
      (Yulang.I144.C693.GenericFamily.semantics (Yulang.I144.C693.GenericFamily.fromFamily table) v)
      ([.mono a] : List (Binding 1)) body.embed (changed (decode v free) (localName 0) a)
      (trimWidth inner) := fun a => discharge_preserves_independent_source_meaning _ _ _ _ _ (opened a)
  have independent := ordinary_quantified_lambda_at trimmed made insidePrintable out
  rw [same_resolved_declared_signatures] at independent
  have printed := (Yulang.I146.C698.Shared.checked_contract _ _ _ shown).2.2
  refine independent.trans ?_
  constructor
  · rintro ⟨_,a,h⟩
    let ρ := putCenters v (fun k : Port n => match k with
      | .site _ => a
      | _ => (.bottom,Common.rowEmpty))
    have centers : Centers v ρ := centers_restored _ _
    refine ⟨ρ,centers,(printed 1 ρ out).mpr ?_⟩
    rw [port_realvaluation_for_any_safely_named_closure _ boundedNames v ρ centers free,decoded_slot_update]
    exact h
  · rintro ⟨ρ,center,printedResult⟩
    have bounds := (printed 1 ρ out).mp printedResult
    rw [port_realvaluation_for_any_safely_named_closure _ boundedNames v ρ center free,decoded_slot_update] at bounds
    exact ⟨fun k mem => False.elim (List.not_mem_nil (empty ▸ mem)),ρ (.site 0),bounds⟩

end Yulang.I146.C702.Records.Open
