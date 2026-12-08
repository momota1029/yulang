import Yulang.I146FamilyDataReadbackC701
import Yulang.I145ExactDataVisitC698

/-! Existing ordinary record construction/read, uniformly over source
fields carrying symbolic family results. A field receipt is obtained
from the visit; values in the rest of the record still contribute
their immediate effects. -/
namespace Yulang.I146.C702.Records

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688
open Yulang.I143.C689
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C698.Relation (Data data_visit_exact ExactAt Lower)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I146.C701.FamilyData
open Common (subtype_refl)
open Yulang.I143.C679.LetEta (comp_refl)

abbrev Spine (table : Table n) := List (Nat × Expr table)

variable {n : Nat} {table : Table n}

def source : Spine table → Resolved 1
  | [] => .emptyRecord
  | (label,x)::rest => .record label x.ast (source rest)

def fieldStep (label : Nat) (x rest : Step n) : Step n :=
  {x.combine (.record label) rest with needs := x.needs ++ rest.needs ++ [.val rest.code.ty .emptyRecord]}

def step : Spine table → Step n
  | [] => .pure .exactEmpty
  | (tag,x)::rest => fieldStep tag x.step (step rest)

theorem visits_exactly_the_ordinary_record_constructor (ls : Spine table) (env : List (Saved n)) (k : Nat) :
    visit table env (source ls) k = some (step ls,k) := by
  induction ls with
  | nil => rfl
  | cons head tail ih =>
    rcases head with ⟨label,t⟩
    simp only [visit,source,step,visit_family_data,bind,Option.bind_some,Option.pure_def,ih,fieldStep]
    rfl

theorem prior_data_has_existing_source_rules (x : Expr table) : Data x.ast := by
  induction x with
  | lit b => exact .lit b
  | emptyRecord => exact .empty
  | request op d h => exact .request op (.lit .unit)
  | pair a b A B => exact .pair A B
  | variant tag a A => exact .variant tag A

theorem record_spine_has_ordinary_source_rules (ls : Spine table) : Data (source ls) := by
  induction ls with
  | nil => exact .empty
  | cons head tail ih => exact .record head.1 (prior_data_has_existing_source_rules head.2) ih

def fieldSource (tag : Nat) (ls : Spine table) : Resolved 1 := .field tag (source ls)

def lookup (key : Nat) : Spine table → Option (Expr table)
  | [] => none
  | (tag,e)::ls => if key = tag then some e else lookup key ls

theorem field_selection_is_the_existing_lookup (ls : Spine table) (key : Nat) :
    recordField key (step ls).code.ty = (lookup key ls).map (fun e => e.step.code.ty) := by
  induction ls with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨tag,e⟩ := head
    simp only [step,fieldStep,Step.combine,recordField,lookup]
    split
    · rename_i same
      simp [same.symm]
    · rename_i no
      have different : key ≠ tag := fun eq => no eq.symm
      simpa [different] using ih

def projected (ls : Spine table) (e : Expr table) : Step n :=
  ⟨⟨e.step.code.ty,(step ls).code.row⟩,(step ls).needs,none⟩

theorem visits_requested_field_with_the_entire_record_row (ls : Spine table) (k : Nat) (e : Expr table)
    (seen : lookup k ls = some e) (env : List (Saved n)) (start : Nat) :
    visit table env (fieldSource k ls) start = some (projected ls e,start) := by
  simp only [fieldSource,visit,visits_exactly_the_ordinary_record_constructor,bind,
    Option.bind_some,Option.pure_def,field_selection_is_the_existing_lookup,seen,projected]
  rfl

theorem folded_record_is_printable (ls : Spine table) : Existing (step ls).code.ty := by
  induction ls with
  | nil => exact .empty
  | cons h t ih => exact .record h.1 (data_type_existing h.2) ih

theorem folded_record_has_no_local_number (ls : Spine table) : CodeNoLocal (step ls).code := by
  induction ls with
  | nil => intro _ m; cases m
  | cons h t H =>
    have A := no_free_slot h.2
    exact both_names
      (both_names (fun k m => A k (List.mem_append_left _ m))
        (fun k m => H k (List.mem_append_left _ m)))
      (join_uses_only_named (fun k m => A k (List.mem_append_right _ m))
        (fun k m => H k (List.mem_append_right _ m)))

theorem field_projection_has_no_local_number (ls : Spine table) (e : Expr table) :
    CodeNoLocal (projected ls e).code :=
  both_names (fun k m => no_free_slot e k (List.mem_append_left _ m))
    (fun k m => folded_record_has_no_local_number ls k (List.mem_append_right _ m))

end Yulang.I146.C702.Records
