import Yulang.I146RecordWidthBeforeCloseC702

/-! Captured formals can occur in any field of a finite symbolic
record spine. The ordinary body visit emits the actual width tests,
counter and names. The single pre-close normalization is independent
of labels, field count, and assignment. -/
namespace Yulang.I146.C702.Records.Open

open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Surface (Existing)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I145.C698.Relation (DataPlus Data)
open Yulang.I146.C701.FamilyData (Expr data_type_existing no_free_slot noLocal both_names join_uses_only_named)

inductive Field (table : Table n) where
  | formal
  | closed (x : Expr table)

abbrev Fields (table : Table n) := List (Nat × Field table)

variable {n : Nat} {table : Table n}

def Field.ast : Field table → Resolved 1
  | .formal => .var 0
  | .closed x => x.ast

def Field.openStep : Field table → Step n
  | .formal => ⟨.var (localName 0),[],none⟩
  | .closed x => x.step

def recordAst : Fields table → Resolved 1
  | [] => .emptyRecord
  | (tag,f)::xs => .record tag f.ast (recordAst xs)

def recordStep : Fields table → Step n
  | [] => .pure .exactEmpty
  | (tag,f)::xs => fieldStep tag f.openStep (recordStep xs)

theorem closed_data_uses_common_source_rules (f : Expr table) : DataPlus f.ast := by
  induction f with
  | lit b => exact .lit b
  | emptyRecord => exact .empty
  | request op signature read => exact .request op (.lit .unit)
  | pair l r L R => exact .pair L R
  | variant tag e E => exact .variant tag E

theorem ordinary_open_record_grammar (xs : Fields table) : DataPlus (recordAst xs) := by
  induction xs with
  | nil => exact .empty
  | cons p rest ih =>
    have field : DataPlus p.2.ast := by
      cases p.2 with
      | formal => exact .var 0
      | closed e => exact closed_data_uses_common_source_rules e
    exact .record _ field ih

theorem actual_field_visit (f : Field table) (k : Nat) :
    visit table [.mono (.var (localName 0))] f.ast k = some (f.openStep,k) := by
  cases f with
  | formal => rfl
  | closed x => exact Yulang.I146.C701.FamilyData.visit_family_data x _ k

theorem actual_formal_record_visit (xs : Fields table) (k : Nat) :
    visit table [.mono (.var (localName 0))] (recordAst xs) k = some (recordStep xs,k) := by
  induction xs with
  | nil => rfl
  | cons h t ih =>
    rcases h with ⟨tag,f⟩
    simp only [visit,recordAst,recordStep,actual_field_visit,bind,Option.bind_some,Option.pure_def,ih,fieldStep]
    rfl

theorem open_record_type_is_printable (xs : Fields table) : Existing (recordStep xs).code.ty := by
  induction xs with
  | nil => exact .empty
  | cons h rest ih =>
    have printable : Existing h.2.openStep.code.ty := by
      cases h.2 with
      | formal => exact .var _
      | closed e => exact data_type_existing e
    exact .record _ printable ih

theorem every_open_record_need_is_cheap (xs : Fields table) : ∀ q ∈ (recordStep xs).needs, Cheap q := by
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    intro q hit
    change q ∈ (p.2.openStep.needs ++ (recordStep rest).needs) ++ [_] at hit
    rcases List.mem_append.mp hit with earlier | width
    · rcases List.mem_append.mp earlier with field | tail
      · have leaf (f : Field table) (w : Need n) (mem : w ∈ f.openStep.needs) : Cheap w := by
          cases f with
          | formal => cases mem
          | closed e =>
            change w ∈ e.step.needs at mem
            rw [Yulang.I146.C701.FamilyData.needs_are_only_unit e w mem]
            exact .unit
        exact leaf p.2 _ field
      · exact ih _ tail
    · obtain rfl := List.mem_singleton.mp width
      cases rest with
      | nil => exact .empty
      | cons u us => exact .record _ _ _

def Allowed (k : Name n) : Prop :=
  match k with
  | .parameter (.localSlot j) => j = 0
  | _ => True

theorem noLocal_implies_allowed {p : Name n} (h : noLocal p) : Allowed p := by
  cases p with
  | operation k => trivial
  | parameter k =>
    cases k with
    | center i => trivial
    | localSlot i => exact False.elim h

theorem all_scoped_names_concatenate {ls rs : List (Name n)} (L : ∀ k ∈ ls, Allowed k)
    (R : ∀ k ∈ rs, Allowed k) : ∀ k ∈ ls ++ rs, Allowed k :=
  fun k h => (List.mem_append.mp h).elim (L k) (R k)

theorem joined_rows_have_only_formal_or_public_names {x y : Row n}
    (L : ∀ k ∈ rowSlots x, Allowed k) (R : ∀ k ∈ rowSlots y, Allowed k) :
    ∀ k ∈ rowSlots (join x y), Allowed k := by
  cases x <;> cases y <;> simp only [join] <;>
    first | exact L | exact R | (split; exact L; exact all_scoped_names_concatenate L R)

theorem record_body_has_only_one_formal_place (xs : Fields table) :
    ∀ k ∈ codeSlots (recordStep xs).code, Allowed k := by
  induction xs with
  | nil => intro _ h; cases h
  | cons p rest ih =>
    have owns (f : Field table) (k : Name n) (h : k ∈ codeSlots f.openStep.code) : Allowed k := by
      cases f with
      | formal =>
        change k ∈ [localName 0] ++ [localName 0] at h
        have same : k = localName 0 := (List.mem_append.mp h).elim List.mem_singleton.mp List.mem_singleton.mp
        exact same ▸ (show Allowed (localName 0 : Name n) from rfl)
      | closed x => exact noLocal_implies_allowed (no_free_slot x k h)
    exact all_scoped_names_concatenate
      (all_scoped_names_concatenate (fun k h => owns p.2 k (List.mem_append_left _ h))
        (fun k h => ih k (List.mem_append_left _ h)))
      (joined_rows_have_only_formal_or_public_names
        (fun k h => owns p.2 k (List.mem_append_right _ h))
        (fun k h => ih k (List.mem_append_right _ h)))

def twoFieldControl : Fields ([] : Table 1) := [(1,.closed (.lit .unit)),(2,.formal)]

theorem old_collector_fails_on_the_real_bound_tail :
    visit ([] : Table 1) [] (.lam (recordAst twoFieldControl)) 0 = none := rfl

theorem repaired_body_compiles_at_one_actual_formal (xs : Fields table) :
    afterWidth (localName 0) (recordStep xs) = some (plainClosure (localName 0) (recordStep xs)) :=
  afterWidth_reconstructs_exactly_the_unrestricted_formal _ _ (every_open_record_need_is_cheap xs)

end Yulang.I146.C702.Records.Open
