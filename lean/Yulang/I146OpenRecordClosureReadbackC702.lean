import Yulang.I146OpenRecordSpineC702

/-! Real one-closure readback after the safe width pre-close step.
The emitter is called on the resolved body; the receipt and a normal
public check are obtained rather than given as input. -/
namespace Yulang.I146.C702.Records.Open

open Core.PresenceGeneration (Comp CompTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (classify)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots code_eval_agrees)
open Yulang.I145.C698.Relation (EnvExact env_empty lexically_opened_body ordinary_quantified_lambda_at
  decoded_slot_update updateSlot)
open Yulang.I146.C698.Shared.Assembly (Port Centers Draft liftName)
open Yulang.I146.C700.Certified (putCenters centers_restored)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C701.FamilyData (existing_rename rename_code_slots lifted_name_not_visible)

variable {n : Nat} {table : Table n}

def scopeTest (k : Name n) : Bool :=
  match k with
  | .parameter (.localSlot j) => j == 0
  | _ => true

theorem scopeTest_iff_allows (k : Name n) : scopeTest k = true ↔ Allowed k := by
  cases k with
  | operation _ => simp [scopeTest,Allowed]
  | parameter p =>
    cases p with
    | center _ => simp [scopeTest,Allowed]
    | localSlot j => simp [scopeTest,Allowed]

def plain (xs : Fields table) : Step n := plainClosure (localName 0) (recordStep xs)

theorem closed_code_has_no_other_local_places (xs : Fields table) :
    ∀ k ∈ codeSlots (plain xs).code, Allowed k := by
  have root : ∀ k ∈ ([localName 0] : List (Name n)), Allowed k := by
    intro k m
    obtain rfl := List.mem_singleton.mp m
    rfl
  have ty := fun k m => record_body_has_only_one_formal_place xs k (List.mem_append_left _ m)
  have row := fun k m => record_body_has_only_one_formal_place xs k (List.mem_append_right _ m)
  exact all_scoped_names_concatenate
    (all_scoped_names_concatenate (all_scoped_names_concatenate (all_scoped_names_concatenate root root) ty) row)
    (fun _ m => False.elim (List.not_mem_nil m))

def repairedDraft (table : Table n) (t : Resolved 1) : Option (Draft n) := do
  let .lam body := t | none
  let (r,next) ← visit table [.mono (.var (localName 0))] body 1
  let closed ← afterWidth (localName 0) r
  if next == 1 && closed.needs.isEmpty && (codeSlots closed.code).all scopeTest then
    return ⟨[],closed.code.rename (liftName ∘ classify 1)⟩
  else none

def repairedReadback (table : Table n) (t : Resolved 1) :
    Option (Yulang.I146.C698.Shared.Readback (Port n)) := do
  let d ← repairedDraft table t
  Yulang.I146.C698.Shared.checked d.allowed d.code

def publicCode (xs : Fields table) : CompTerm (Yulang.I146.C698.Shared.Name (Port n)) :=
  (plain xs).code.rename (liftName ∘ classify 1)

theorem exact_repaired_draft_is_obtained_from_the_actual_ordinary_body (xs : Fields table) :
    repairedDraft table (.lam (recordAst xs)) = some ⟨[],publicCode xs⟩ := by
  have all : (codeSlots (plain xs).code).all scopeTest = true :=
    List.all_eq_true.mpr (fun k mem => (scopeTest_iff_allows k).mpr (closed_code_has_no_other_local_places xs k mem))
  simp only [repairedDraft,actual_formal_record_visit,repaired_body_compiles_at_one_actual_formal,
    bind,Option.bind_some,Option.pure_def]
  change (if true && true && (codeSlots (plain xs).code).all scopeTest then
      some (⟨[],publicCode xs⟩ : Draft n) else none) = _
  rw [all]
  rfl

theorem repaired_record_lambda_has_its_independent_typing_models
    (xs : Fields table) (v : Fin n → Common.Ty) (free : Nat → Computation) (out : Computation) :
    Typed (Program.family (s := 1) ⟨table,.lam (recordAst xs)⟩) v out ↔
      ∃ a, Comp.le Common.model ((plain xs).code.eval Common.model (decode v (updateSlot free 0 a))) out := by
  have opened := (lexically_opened_body (v := v) (slots := free) (first := 0) (env := [])
    (Γ := []) (ordinary_open_record_grammar xs) (fun a => env_empty _ _)
    (actual_formal_record_visit xs 1)).2
  have compact : ∀ a, Yulang.I145.C698.Relation.ExactAt
      (Yulang.I144.C693.GenericFamily.semantics (Yulang.I144.C693.GenericFamily.fromFamily table) v)
      ([.mono a] : List (Binding 1)) (recordAst xs).embed (changed (decode v free) (localName 0) a)
      (trimWidth (recordStep xs)) := by
    intro a
    exact discharge_preserves_independent_source_meaning _ _ _ _ _ (opened a)
  have compared := ordinary_quantified_lambda_at compact (repaired_body_compiles_at_one_actual_formal xs)
    (open_record_type_is_printable xs) out
  rw [same_resolved_declared_signatures] at compared
  refine compared.trans ?_
  constructor
  · rintro ⟨_,a,h⟩
    refine ⟨a,?_⟩
    rwa [decoded_slot_update]
  · rintro ⟨a,h⟩
    refine ⟨fun _ no => False.elim (List.not_mem_nil no),a,?_⟩
    rw [decoded_slot_update] at h
    exact h

theorem assigned_record_public_code_keeps_each_symbolic_origin (xs : Fields table) (v : Fin n → Common.Ty)
    (p : Port n → Computation) (fixed : Centers v p) (free : Nat → Computation) :
    (publicCode xs).eval Common.model (Yulang.I146.C698.Shared.decode 1 p) =
      (plain xs).code.eval Common.model (decode v (updateSlot free 0 (p (.site 0)))) := by
  unfold publicCode
  rw [CompTerm.eval_rename]
  apply code_eval_agrees
  intro k mem
  have S := closed_code_has_no_other_local_places xs k mem
  cases k with
  | operation key => rfl
  | parameter q =>
    cases q with
    | center i => exact fixed i
    | localSlot j =>
      change j = 0 at S
      subst j
      rfl

theorem repaired_public_value_can_be_checked (xs : Fields table) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n),
      Yulang.I146.C698.Shared.checked [] (publicCode xs) = some r := by
  have printed : Existing (plain xs).code.ty := .arrow _ _ (.var _) (open_record_type_is_printable xs)
  have shape : Existing (publicCode xs).ty := existing_rename _ _ printed
  apply checked_total_given_surface [] _ shape
  intro key m
  unfold publicCode at m
  rw [rename_code_slots] at m
  obtain ⟨prior,_,eq⟩ := List.mem_map.mp m
  exact False.elim (lifted_name_not_visible (classify 1 prior) key eq)

theorem actual_checked_lambda_can_return_any_formal_record_spine (xs : Fields table) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n), repairedReadback table (.lam (recordAst xs)) = some r ∧
      ∀ v out, Typed (Program.family (s := 1) ⟨table,.lam (recordAst xs)⟩) v out ↔
        ∃ p, Centers v p ∧ r.Up 1 p out := by
  obtain ⟨r,ok⟩ := repaired_public_value_can_be_checked xs
  have meaning := (Yulang.I146.C698.Shared.checked_contract _ _ _ ok).2.2
  refine ⟨r,by simpa only [repairedReadback,exact_repaired_draft_is_obtained_from_the_actual_ordinary_body,
    bind,Option.bind_some] using ok,?_⟩
  intro v out
  let free : Nat → Computation := fun _ => (.bottom,Common.rowEmpty)
  refine (repaired_record_lambda_has_its_independent_typing_models xs v free out).trans ?_
  constructor
  · rintro ⟨a,h⟩
    let p := putCenters v (fun k : Port n => match k with
      | .site _ => a
      | _ => (.bottom,Common.rowEmpty))
    have fixed : Centers v p := centers_restored _ _
    refine ⟨p,fixed,(meaning 1 p out).mpr ?_⟩
    rw [assigned_record_public_code_keeps_each_symbolic_origin xs v p fixed free]
    exact h
  · rintro ⟨p,fixed,got⟩
    have yes := (meaning 1 p out).mp got
    rw [assigned_record_public_code_keeps_each_symbolic_origin xs v p fixed free] at yes
    exact ⟨p (.site 0),yes⟩

end Yulang.I146.C702.Records.Open
