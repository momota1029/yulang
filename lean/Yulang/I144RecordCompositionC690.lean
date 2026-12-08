import Yulang.I144FreshRowProjectionC690
import Yulang.CommonFiniteOptionalInspection

/-! General closed-record inference/readback for the independent model.
Each field computation retains its own value and evaluation row. A
required field reads the first matching label while the row of the
whole record includes every evaluated field, including hidden ones. -/
namespace Yulang.I144.C690.RecordComposition
open Common (Ty Row rowEmpty rowJoin)
open CommonEffectRecursiveSource (Expr Typing Binding SemanticSignature)
open CommonEffectRequestGeneration (Computation)
open Core.PresenceGeneration (Comp)
open LetComposition (Minimum)
open Yulang.I143.C679.LetEta (comp_refl)

def recordTypeOf (type : A → Ty) : List (Nat × A) → Ty
  | [] => Common.exactEmpty
  | (tag,x)::rest => Common.record tag (type x) (recordTypeOf type rest)

theorem recordTypeOf_width (type : A → Ty) (fields : List (Nat × A)) :
    Common.Subtype (recordTypeOf type fields) Common.emptyRecord := by
  cases fields with
  | nil => exact Common.exactEmpty_below_width
  | cons entry rest =>
    intro depth
    apply (CommonFinite.producerLe_iff_probe _ _).mpr
    intro rank env observation accepted
    cases rank <;> cases observation <;>
      simp_all [recordTypeOf,Common.observeTy,Common.record,Common.emptyRecord,CommonSyntax.Layer.evalAt,
        CommonFinite.ProbeAt,CommonFinite.ProbeStep,CommonFinite.MaskedProbeStep]

abbrev Fields (s : Nat) := List (Nat × (Expr s × Computation))

def build : Fields s → Expr s
  | [] => .emptyRecord
  | (n,e,_)::rest => .record n e (build rest)

def effects : Fields s → Row
  | [] => rowEmpty
  | (_,_,v)::rest => rowJoin v.2 (effects rest)

def computed (fields : Fields s) : Computation :=
  (recordTypeOf (fun x => x.2.1) fields,effects fields)

def first (label : Nat) : Fields s → Option Computation
  | [] => none
  | (name,_,v)::as => if label = name then some v else first label as

theorem record_minimum (S : List SemanticSignature) (Γ : List (Binding s)) (fs : Fields s)
    (components : ∀ f ∈ fs, Minimum S Γ f.2.1 f.2.2) :
    Minimum S Γ (build fs) (computed fs) := by
  induction fs with
  | nil =>
    intro out
    constructor
    · intro h
      cases h with
      | emptyRecord only => exact only
    · exact Typing.emptyRecord
  | cons h tail ih =>
    rcases h with ⟨name,e,v⟩
    have preferred := components (name,e,v) List.mem_cons_self
    have remaining := ih (fun f mem => components f (List.mem_cons_of_mem _ mem))
    intro out
    constructor
    · intro typed
      change Typing S Γ (.record name e (build tail)) out at typed
      cases typed with
      | record left right width final =>
        have one := (preferred _).mp left
        have more := (remaining _).mp right
        refine FamilySemantics.le_trans _ _ _ ?_ final
        exact ⟨Common.common_record_mono name one.1 more.1,
          fun k x => x.elim (fun member => .inl (one.2 k member)) (fun member => .inr (more.2 k member))⟩
    · intro sub
      exact .record ((preferred _).mpr (comp_refl _)) ((remaining _).mpr (comp_refl _))
        (recordTypeOf_width _ _) sub

theorem first_required (label : Nat) (fs : Fields s) (v : Computation)
    (selected : first label fs = some v) (query : Ty) :
    Common.Subtype (computed fs).1 (Common.required label query) ↔ Common.Subtype v.1 query := by
  induction fs with
  | nil => contradiction
  | cons h tail ih =>
    rcases h with ⟨current,e,p⟩
    by_cases same : label = current
    · subst current
      have equal : p = v := by simpa [first] using selected
      subst p
      exact Common.common_singleton_requirement_iff label _ _ _
    · have selection : first label tail = some v := by simpa [first,same] using selected
      exact (show Common.Subtype (computed ((current,e,p)::tail)).1 (Common.required label query) ↔
          Common.Subtype (computed tail).1 (Common.required label query) from
        forall_congr' fun depth =>
          CommonFiniteOptionalInspection.record_other_required_at_iff depth current label _ _ query same).trans
          (ih selection)

theorem field_minimum (S : List SemanticSignature) (Γ : List (Binding s)) (label : Nat)
    (fs : Fields s) (target : Computation) (selected : first label fs = some target)
    (components : ∀ f ∈ fs, Minimum S Γ f.2.1 f.2.2) :
    Minimum S Γ (.field label (build fs)) (target.1,effects fs) := by
  intro out
  constructor
  · intro typed
    cases typed with
    | field subject below =>
      rename_i payload er
      have r := (record_minimum S Γ fs components _).mp subject
      exact FamilySemantics.le_trans _ (payload,er) _ ⟨(first_required label fs target selected payload).mp r.1,r.2⟩ below
  · intro above
    refine .field ((record_minimum S Γ fs components _).mpr ?_) above
    exact ⟨(first_required label fs target selected _).mpr (Common.subtype_refl _),Common.rowLe_refl _⟩

theorem missing_never_required (label : Nat) (fs : Fields s) (missing : first label fs = none)
    (query : Ty) : ¬ Common.Subtype (computed fs).1 (Common.required label query) := by
  induction fs with
  | nil =>
    intro h
    have no := (CommonRecordTargetProfiles.subtype_required_iff Common.exactEmpty query label).mp h
    simp [CommonPayloadProjection.ProfileBelow,CommonPayloadProjection.fieldType,
      CommonPayloadProjection.fieldProject,Common.exactEmpty] at no
  | cons h tail ih =>
    rcases h with ⟨current,e,p⟩
    by_cases same : label = current
    · simp [first,same] at missing
    · intro had
      have gone : first label tail = none := by simpa [first,same] using missing
      apply ih gone
      intro depth
      exact (CommonFiniteOptionalInspection.record_other_required_at_iff depth current label _ _ query same).mp (had depth)

theorem missing_field_untypable (S : List SemanticSignature) (Γ : List (Binding s)) (label : Nat)
    (fs : Fields s) (absent : first label fs = none)
    (components : ∀ f ∈ fs, Minimum S Γ f.2.1 f.2.2) (out : Computation) :
    ¬ Typing S Γ (.field label (build fs)) out := by
  intro typed
  cases typed with
  | field subject below =>
    rename_i payload er
    exact missing_never_required label fs absent payload ((record_minimum S Γ fs components _).mp subject).1

end Yulang.I144.C690.RecordComposition
