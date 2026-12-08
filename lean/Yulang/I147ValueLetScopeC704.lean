import Yulang.I147LexicalSourceCertificatesC704

/-! Empty-context pure value let uses the same lexical client tree
and fresh escape allocation as captured family programs, but does
not need a send or a family centre. -/
namespace Yulang.I147.C704.Source

open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Core.PresenceGeneration (Comp CompTerm)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.Interface (Typed)
open Yulang.I145.C696.Readback (codeSlots)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C698.Shared (Name checked checked_contract decode)
open Yulang.I146.C698.Shared.Assembly (Port Draft)
open Yulang.I146.C700.ReadbackTotal (checked_total_given_surface)
open Yulang.I146.C701.FamilyData (existing_rename rename_code_slots)
open Yulang.I146.C702.Records.Policy.Trees (ast source_tree_identically_interprets_the_ordinary_use_tree)
open Yulang.I146.C702.Records.UseModel (Tree Args model)
open Yulang.I146.C703
open Common (rowEmpty)
open FamilyBoundary (Raw lift envOf useTy)

def valueInput (t : Tree) : Input 1 :=
  ⟨[],[],.letE Capture.idAst (ast t)⟩

def decodeValueLet : (i : Input 1) → Option {q : Tree // i = valueInput q}
  | ⟨[],[],.letE r b⟩ => do
    let ⟨h⟩ ← identityBinder r
    let ⟨t,e⟩ ← readClient b
    return ⟨t,by rw [h,e]; rfl⟩
  | _ => none

theorem value_let_has_the_independent_client_model (t : Tree) (out : Computation) :
    Declarative (valueInput t) out ↔
      ∃ w : Args t, Comp.le Common.model (model id w) out := by
  change Typing [] [] (.letE (.lam Identity.body) (ast t).embed) out ↔ _
  rw [source_tree_identically_interprets_the_ordinary_use_tree]
  exact Yulang.I146.C702.Records.UseModel.any_ordinary_let_use_tree_has_the_exact_independent_models
    [] [] id (fun _ _ h => h) _ (Identity.identity_lambda_has_exactly_its_instantiations [] []) t out

def valueDraft (t : Tree) : Draft n :=
  ⟨[],(CompTerm.pure (useTy .id 0 t)).rename lift⟩

theorem value_let_actual_code (t : Tree) (env : Port n → Computation) :
    (valueDraft t).code.eval Common.model (decode 1 env) =
      model id (Capture.actualArguments 1 (fun j => env (.site j)) 0 t) := by
  change ((CompTerm.pure (useTy .id 0 t)).rename lift).eval Common.model (decode 1 env) = _
  rw [CompTerm.eval_rename]
  exact (FamilyBoundary.tree_model_is_pure_and_has_the_fresh_use_value (table := [])
    .id (fun _ : Fin n => .bottom) t 0 env).symm

theorem finite_pure_value_let_readback_checks (t : Tree) :
    ∃ r : Yulang.I146.C698.Shared.Readback (Port n), checked (valueDraft (n := n) t).allowed (valueDraft t).code = some r := by
  apply checked_total_given_surface _ _ (existing_rename _ lift (FamilyBoundary.use_tree_has_a_printable_type .id t 0))
  intro k used
  change Name.visible k ∈ codeSlots ((CompTerm.pure (useTy .id 0 t)).rename lift) at used
  rw [rename_code_slots] at used
  obtain ⟨a,_,eq⟩ := List.mem_map.mp used
  cases a <;> cases eq

def readyValueLet (i : Input 1) (decoded : {q : Tree // i = valueInput q}) :
    Option (Public (Program.ground (n := n) i)) := by
  obtain ⟨t,rfl⟩ := decoded
  let d : Draft n := valueDraft t
  exact match ran : checked d.allowed d.code with
  | none => none
  | some r => some ⟨r,fun _ out => by
      change Declarative (valueInput t) out ↔ ∃ env, r.Up 1 env out
      have lens := (checked_contract _ _ _ ran).2.2
      rw [value_let_has_the_independent_client_model]
      constructor
      · rintro ⟨w,below⟩
        obtain ⟨f,eq⟩ := Capture.every_ordinary_escape_instantiation_is_representable 1 (by decide) w 0
        let env : Port n → Computation := fun q => match q with
          | .site j => f j
          | _ => (.bottom,rowEmpty)
        refine ⟨env,(lens 1 env out).mpr ?_⟩
        rw [show d.code = (valueDraft t).code from rfl,value_let_actual_code]
        change Comp.le Common.model (model id (Capture.actualArguments 1 f 0 t)) out
        simpa only [eq] using below
      · rintro ⟨env,h⟩
        have spec := (lens 1 env out).mp h
        rw [show d.code = (valueDraft t).code from rfl,value_let_actual_code] at spec
        exact ⟨Capture.actualArguments 1 (fun j => env (.site j)) 0 t,spec⟩⟩

theorem the_actual_value_let_control_is_in_this_scope :
    (decodeValueLet Yulang.I145.C696.Controls.polyId).isSome = true := rfl

end Yulang.I147.C704.Source
