import Yulang.I146CapturedIdentityTypingC703
import Yulang.I146RecordEscapeTreePublicC702

/-! The ordinary typing model of a finite record spine. Field expressions
can compose pairs, variants, and genuinely captured polymorphic
identity calls. The semantic environment for a captured identifier
is specified by its actual lexical source reads. -/
namespace Yulang.I146.C703.Capture

open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C698.Relation (ExactAt Lower literal_at empty_at mono_at pair_at variant_at record_at request_at)
open Yulang.I144.C693.GenericFamily (semantics fromFamily)
open Yulang.I146.C701.FamilyData (Expr trivialUnit needs_are_only_unit data_type_existing)
open Yulang.I146.C702.Records (Cheap fieldStep)
open Yulang.I146.C703.Identity (true_polymorphic_identity_preserves_the_entire_result_set_of_its_argument)
open Yulang.I144.C690.FamilySemantics (le_trans)
open Yulang.I143.C679.LetEta (comp_refl)

variable {n : Nat} {table : Table n}

theorem closed_family_data_has_its_ordinary_model_in_an_arbitrary_context
    (d : Expr table) (v : Fin n → Common.Ty) (q : Nat → Computation)
    (Γ : List (Binding 1)) :
    ExactAt (semantics (fromFamily table) v) Γ d.ast.embed (decode v q) d.step := by
  induction d with
  | lit b => exact literal_at _ _ _ b
  | emptyRecord => exact empty_at _ _ _
  | request op declared found =>
    exact request_at op declared found (literal_at _ _ _ .unit)
  | pair l r L R => exact pair_at L R
  | variant key x X => exact variant_at key X

inductive Field (table : Table n) where
  | formal
  | data (e : Expr table)
  | via (id : Nat) (argument : Field table)
  | pair (left right : Field table)
  | variant (tag : Nat) (argument : Field table)

def Field.ast : Field table → Resolved 1
  | .formal => .var 0
  | .data e => e.ast
  | .via j a => .app (.var j) a.ast
  | .pair a b => .pair a.ast b.ast
  | .variant k a => .variant k a.ast

def Field.step (formal : Code n) : Field table → Step n
  | .formal => ⟨formal,[],none⟩
  | .data e => e.step
  | .via _ a => a.step formal
  | .pair a b => (a.step formal).combine .pair (b.step formal)
  | .variant k a => ⟨⟨.variant k (a.step formal).code.ty,(a.step formal).code.row⟩,
      (a.step formal).needs,none⟩

def Field.reads : Field table → List Nat
  | .formal | .data _ => []
  | .via i a => i :: a.reads
  | .pair a b => a.reads ++ b.reads
  | .variant _ a => a.reads

def Field.tickets : Field table → Nat
  | .formal | .data _ => 0
  | .via _ a => 1 + a.tickets
  | .pair a b => a.tickets + b.tickets
  | .variant _ a => a.tickets

theorem identity_fields_use_only_the_ordinary_semantic_rules
    (f : Field table) (v : Fin n → Common.Ty) (q : Nat → Computation)
    (Γ : List (Binding 1)) (formal : Code n)
    (first : Γ[0]? = some (.mono (formal.eval Common.model (decode v q))))
    (captures : ∀ j ∈ f.reads, Identity.Exact (semantics (fromFamily table) v) Γ j) :
    ExactAt (semantics (fromFamily table) v) Γ f.ast.embed (decode v q) (f.step formal) := by
  induction f with
  | formal => exact mono_at _ _ _ 0 _ first
  | data e => exact closed_family_data_has_its_ordinary_model_in_an_arbitrary_context e v q Γ
  | via j a ih =>
    have argument := ih (fun i mem => captures i (List.mem_cons_of_mem _ mem))
    intro out
    change Typing (semantics (fromFamily table) v) Γ (.app (.var j) a.ast.embed) out ↔
      Lower (decode v q) (a.step formal) out
    rw [true_polymorphic_identity_preserves_the_entire_result_set_of_its_argument _ _ _ _
      (captures j List.mem_cons_self)]
    constructor
    · rintro ⟨x,sense,upper⟩
      have got := (argument x).mp sense
      exact ⟨got.1,le_trans _ _ _ got.2 upper⟩
    · intro lower
      exact ⟨out,(argument out).mpr lower,comp_refl _⟩
  | pair l r L R =>
    exact pair_at (L (fun j m => captures j (List.mem_append_left _ m)))
      (R (fun j m => captures j (List.mem_append_right _ m)))
  | variant tag a A => exact variant_at tag (A captures)

theorem identity_fields_are_printable (f : Field table) (formal : Code n) (visible : Existing formal.ty) :
    Existing (f.step formal).code.ty := by
  induction f with
  | formal => exact visible
  | data e => exact data_type_existing e
  | via _ _ ih => exact ih
  | pair l r L R => exact .pair L R
  | variant tag a A => exact .variant tag A

theorem identity_field_needs_are_all_unit (f : Field table) (formal : Code n) :
    ∀ q ∈ (f.step formal).needs, q = trivialUnit := by
  induction f with
  | formal => intro _ h; cases h
  | data e => exact needs_are_only_unit e
  | via _ _ ih => exact ih
  | pair l r L R =>
    intro q h
    exact (List.mem_append.mp h).elim (L q) (R q)
  | variant _ _ A => exact A

abbrev Spine (table : Table n) := List (Nat × Field table)

def source : Spine table → Resolved 1
  | [] => .emptyRecord
  | (tag,f)::rest => .record tag f.ast (source rest)

def readNames : Spine table → List Nat
  | [] => []
  | (_,f)::rest => f.reads ++ readNames rest

def tickets : Spine table → Nat
  | [] => 0
  | (_,f)::rest => f.tickets + tickets rest

def step (formal : Code n) : Spine table → Step n
  | [] => .pure .exactEmpty
  | (tag,f)::rest => fieldStep tag (f.step formal) (step formal rest)

theorem spine_is_exact_in_its_lexical_semantics
    (fs : Spine table) (v : Fin n → Common.Ty) (q : Nat → Computation)
    (Γ : List (Binding 1)) (formal : Code n)
    (first : Γ[0]? = some (.mono (formal.eval Common.model (decode v q))))
    (captures : ∀ j ∈ readNames fs, Identity.Exact (semantics (fromFamily table) v) Γ j) :
    ExactAt (semantics (fromFamily table) v) Γ (source fs).embed (decode v q) (step formal fs) := by
  induction fs with
  | nil => exact empty_at _ _ _
  | cons firstField rest ih =>
    exact record_at firstField.1
      (identity_fields_use_only_the_ordinary_semantic_rules firstField.2 v q Γ formal first
        (fun j m => captures j (List.mem_append_left _ m)))
      (ih (fun j m => captures j (List.mem_append_right _ m)))

theorem every_record_width_constraint_is_safe (fs : Spine table) (formal : Code n) :
    ∀ g ∈ (step formal fs).needs, Cheap g := by
  induction fs with
  | nil => intro _ h; cases h
  | cons h t ih =>
    intro g m
    rcases List.mem_append.mp m with prior | goal
    · rcases List.mem_append.mp prior with left | right
      · rw [identity_field_needs_are_all_unit h.2 formal g left]
        exact .unit
      · exact ih g right
    · obtain rfl := List.mem_singleton.mp goal
      cases t with
      | nil => exact .empty
      | cons p ps => exact .record p.1 (p.2.step formal).code.ty (step formal ps).code.ty

theorem canonical_record_width_code_is_printable (fs : Spine table) (formal : Code n)
    (visible : Existing formal.ty) :
    Existing (step formal fs).code.ty := by
  induction fs with
  | nil => exact .empty
  | cons h t ih => exact .record h.1 (identity_fields_are_printable h.2 formal visible) ih

end Yulang.I146.C703.Capture
