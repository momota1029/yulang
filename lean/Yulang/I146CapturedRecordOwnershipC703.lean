import Yulang.I146CapturedRecordUseVisitC703

/-! The captured identity read consumes a ticket, but the ticket
cannot occur in its returned code. Only the genuine current formal
can be mentioned besides resolved centres and operation names. -/
namespace Yulang.I146.C703.Capture

open Core.PresenceGeneration (CompTerm)
open Yulang.I145.C697.Emitter
open Yulang.I145.C696.Readback (typeSlots rowSlots codeSlots)
open Yulang.I145.C698.Alloc (Below WC names_append joinBounds)
open Yulang.I146.C701.FamilyData (noLocal no_free_slot)
open Yulang.I146.C702.Records (fieldStep)
open Yulang.I146.C702.Records.Policy.Trees (count count_has_a_leaf)

variable {n : Nat} {table : Table n}

def OnlyFormal (j : Nat) : Name n → Prop
  | .parameter (.localSlot i) => i = j
  | _ => True

def HoldsNames (j : Nat) (ls : List (Name n)) : Prop := ∀ k ∈ ls, OnlyFormal j k
def HoldsCode (j : Nat) (c : Code n) : Prop := HoldsNames j (codeSlots c)

theorem names_join {j : Nat} {a b : List (Name n)} (A : HoldsNames j a) (B : HoldsNames j b) :
    HoldsNames j (a++b) :=
  fun k m => (List.mem_append.mp m).elim (A k) (B k)

theorem code_has_separate_name_checks (j : Nat) (c : Code n) :
    HoldsCode j c ↔ HoldsNames j (typeSlots c.ty) ∧ HoldsNames j (rowSlots c.row) :=
  List.forall_mem_append

theorem only_actual_formal_can_be_in_the_symbolic_row {j : Nat} {a b : Row n}
    (A : HoldsNames j (rowSlots a)) (B : HoldsNames j (rowSlots b)) :
    HoldsNames j (rowSlots (join a b)) := by
  cases a <;> cases b <;> simp only [join] <;>
    first | exact A | exact B | (split; exact A; exact names_join A B)

theorem no_used_local_implies_any_formal_scope {k : Name n} (span : Nat) (no : noLocal k) :
    OnlyFormal span k := by
  cases k with
  | operation _ => trivial
  | parameter p =>
    cases p with
    | center _ => trivial
    | localSlot _ => cases no

theorem each_field_mentions_only_the_real_formal
    (f : Field table) (j : Nat) :
    HoldsCode j (f.step (.var (localName j))).code := by
  induction f with
  | formal =>
    exact names_join (fun _ m => by obtain rfl := List.mem_singleton.mp m; rfl)
      (fun _ m => by obtain rfl := List.mem_singleton.mp m; rfl)
  | data e => exact fun k m => no_used_local_implies_any_formal_scope j (no_free_slot e k m)
  | via _ _ A => exact A
  | pair l r L R =>
    obtain ⟨a,b⟩ := (code_has_separate_name_checks _ _).mp L
    obtain ⟨c,d⟩ := (code_has_separate_name_checks _ _).mp R
    exact names_join (names_join a c) (only_actual_formal_can_be_in_the_symbolic_row b d)
  | variant _ _ A => exact A

theorem each_record_mentions_only_the_real_formal
    (fs : Spine table) (j : Nat) :
    HoldsCode j (step (.var (localName j)) fs).code := by
  induction fs with
  | nil => intro _ no; cases no
  | cons p ps ih =>
    obtain ⟨A,X⟩ := (code_has_separate_name_checks _ _).mp (each_field_mentions_only_the_real_formal p.2 j)
    obtain ⟨B,Y⟩ := (code_has_separate_name_checks _ _).mp ih
    exact names_join (names_join A B) (only_actual_formal_can_be_in_the_symbolic_row X Y)

theorem the_saved_body_uses_no_transient_identity_slot
    (fs : Spine table) : HoldsCode 1 (step rawFormal fs).code :=
  each_record_mentions_only_the_real_formal fs 1

theorem when_freshened_every_referenced_slot_is_owned
    (fs : Spine table) (j cap : Nat) (ok : j < cap) : WC cap (usedFrame fs j).body := by
  apply (Yulang.I146.C702.Records.Policy.within_a_code_iff_all_its_names _ _).mpr
  intro k mem
  change k ∈ codeSlots ((step rawFormal fs).code.rename (relocate fs j)) at mem
  rw [Yulang.I146.C701.FamilyData.rename_code_slots] at mem
  obtain ⟨origin,seen,rfl⟩ := List.mem_map.mp mem
  have side := the_saved_body_uses_no_transient_identity_slot fs origin seen
  cases origin with
  | operation _ => trivial
  | parameter p =>
    cases p with
    | center _ => trivial
    | localSlot i =>
      change i = 1 at side
      subst i
      change Below cap (relocate fs j (localName 1))
      rw [relocating_a_saved_record_moves_its_only_surviving_formal]
      exact ok

end Yulang.I146.C703.Capture
