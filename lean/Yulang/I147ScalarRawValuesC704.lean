import Yulang.I147CertifiedScalarBoundaryC704
import Yulang.I146FixedFamilyDataC703

/-! Public scalar certificates preserve the syntactic distinction
between declared raw operation names and free or handler-visible
ports. No type, model, or closure success is a precondition. -/
namespace Yulang.I147.C704.ScalarProof

open Core.PresenceGeneration (TyTerm RowTerm CompTerm)
open Yulang.I142.C677 (External)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I145.C697.Surface (Existing checkTy check_exact)
open Yulang.I146.C698.Shared (Name)
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground
open Yulang.I146.C698.Shared.IR (RowIR Piece fromRowTerm flatten renderPieces Piece.read)
open Yulang.I146.C701.FamilyData (existing_rename)
open Yulang.I145.C698.Alloc (ty_rename_names)

def IsRaw : Name α → Prop
  | .operation _ => True
  | _ => False

def RawNames (ns : List (Name α)) : Prop :=
  ∀ k ∈ ns, IsRaw k

abbrev RawRow (r : RowTerm (Name α)) : Prop := RawNames (rowSlots r)
abbrev RawTy (t : TyTerm (Name α)) : Prop := RawNames (typeSlots t)

structure Valid (x : Code n) : Prop where
  printable : Existing x.ty
  value : RawTy x.ty
  row : RawRow x.row

theorem raw_append {a b : List (Name α)} (L : RawNames a) (R : RawNames b) :
    RawNames (a++b) :=
  fun k mem => (List.mem_append.mp mem).elim (L k) (R k)

theorem raw_none : RawNames ([] : List (Name α)) := fun _ no => False.elim (List.not_mem_nil no)
theorem raw_operation (k : Nat) : RawNames ([.operation k] : List (Name α)) :=
  fun a mem => by obtain rfl := List.mem_singleton.mp mem; trivial

theorem raw_joins (keys : List Nat) : RawRow (rows (n := n) keys) := by
  induction keys with
  | nil => exact raw_none
  | cons k ks ih => exact raw_append (raw_operation k) ih

theorem lifted_empty_value_uses_no_names (t : TyTerm Empty) :
    RawTy (t.rename (Empty.elim : Empty → Name α)) := by
  change RawNames (typeSlots (t.rename (Empty.elim : Empty → Name α)))
  rw [ty_rename_names]
  intro k seen
  obtain ⟨no,_,_⟩ := List.mem_map.mp seen
  exact no.elim

theorem authored_public_external_is_valid (d : External) (known : checkTy d.value = true) :
    Valid (external (n := n) d) :=
  ⟨existing_rename d.value Empty.elim ((check_exact _).mp known),
    lifted_empty_value_uses_no_names d.value,raw_joins _⟩

theorem raw_ground_joined {a b : R n} (L : RawRow a) (R' : RawRow b) :
    RawRow (joined a b) := by
  unfold joined
  split
  · exact L
  · cases a <;> cases b <;> first | exact L | exact R' | exact raw_append L R'

theorem merging_valid_ground_values_preserves_public_syntax_and_raw_names
    {a b : Value n} (A : Existing a) (B : Existing b) (L : RawTy a) (R : RawTy b) :
    Existing (merged a b) ∧ RawTy (merged a b) := by
  unfold merged
  split
  · exact ⟨A,L⟩
  · exact ⟨.union A B,raw_append L R⟩

theorem paired_ground_codes_are_valid {a b : Code n} (A : Valid a) (B : Valid b) :
    Valid (data .pair a b) :=
  ⟨.pair A.printable B.printable,raw_append A.value B.value,raw_ground_joined A.row B.row⟩

theorem every_name_in_valid_code_is_raw {a : Code n} (A : Valid a) : RawNames (codeSlots a) :=
  raw_append A.value A.row

theorem actual_draft_does_not_detect_any_stray_parameter {a : Code n} (A : Valid a) :
    (codeSlots a).any (fun k => match k with | .param _ => true | _ => false) = false := by
  apply Bool.eq_false_iff.mpr
  intro q
  obtain ⟨name,mem,hit⟩ := List.any_eq_true.mp q
  have raw := every_name_in_valid_code_is_raw A name mem
  cases name with
  | operation _ => cases hit
  | visible _ | param _ => cases raw

theorem valid_code_passes_the_same_checker (a : Code n) (A : Valid a) :
    ∃ r, Yulang.I146.C698.Shared.checked [] a = some r := by
  apply Yulang.I146.C700.ReadbackTotal.checked_total_given_surface _ _ A.printable
  intro key inCode
  exact False.elim (every_name_in_valid_code_is_raw A (.visible key) inCode)

theorem raw_row_uses_operation_pieces (r : RowTerm (Name α)) (h : RawRow r) :
    ∀ p ∈ flatten (fromRowTerm r), ∃ k, p.atom = .operation k := by
  induction r with
  | empty => intro _ m; cases m
  | var nm =>
    intro p m
    change p ∈ [⟨nm,[]⟩] at m
    obtain rfl := List.mem_singleton.mp m
    have actual := h nm List.mem_cons_self
    cases nm with
    | operation k => exact ⟨k,rfl⟩
    | param _ | visible _ => cases actual
  | join a b A B =>
    intro p found
    rcases List.mem_append.mp found with L | R
    · exact A (fun q hq => h q (List.mem_append_left _ hq)) p L
    · exact B (fun q hq => h q (List.mem_append_right _ hq)) p R

theorem rendering_raw_pieces_preserves_raw_names
    (ls : List (Piece α)) (raw : ∀ p ∈ ls, ∃ k, p.atom = .operation k) :
    ∃ r : RowTerm (Name α), renderPieces ls = some r ∧ RawRow r := by
  induction ls with
  | nil => exact ⟨.empty,rfl,raw_none⟩
  | cons p ps ih =>
    obtain ⟨k,h⟩ := raw p List.mem_cons_self
    obtain ⟨r,ran,valid⟩ := ih (fun q m => raw q (List.mem_cons_of_mem _ m))
    obtain ⟨name,keys⟩ := p
    change name = .operation k at h
    subst name
    by_cases gate : k ∈ keys
    · exact ⟨.join .empty r,by simp [renderPieces,Piece.read,gate,ran],raw_append raw_none valid⟩
    · exact ⟨.join (.var (.operation k)) r,by simp [renderPieces,Piece.read,gate,ran],
        raw_append (raw_operation k) valid⟩

theorem subtracting_a_declared_head_from_a_raw_row_remains_public
    (r : R n) (valid : RawRow r) (key : Nat) :
    ∃ term, Yulang.I146.C698.Shared.IR.render (.minus [key] (fromRowTerm r)) = some term ∧ RawRow term := by
  apply rendering_raw_pieces_preserves_raw_names
  intro p mem
  obtain ⟨q,seen,rfl⟩ := List.mem_map.mp mem
  exact raw_row_uses_operation_pieces r valid q seen

end Yulang.I147.C704.ScalarProof
