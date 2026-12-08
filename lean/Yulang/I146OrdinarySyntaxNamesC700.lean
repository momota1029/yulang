import Yulang.I146CheckedReadbackTotalC700

/-! Public ordinary syntax never invents a handler-visible atom.
This invariant is preserved by row composition and semantic-neutral
substitution, including the shared Boolean clamp. -/
namespace Yulang.I146.C700.ReadbackTotal

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined merged)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I145.C698.Alloc (ty_subst_names row_subst_names)
open Yulang.I145.C697.Surface (Existing)
open Yulang.I146.C700.BoolLedger (assignment clampedCode abstractPlan Plan)
open Yulang.I146.C699.Local.ScalarLambda (formal binder)

def NamesClear (ls : List (Name α)) : Prop := ∀ k, Name.visible k ∉ ls
def CodeClear (c : CompTerm (Name α)) : Prop := NamesClear (typeSlots c.ty) ∧ NamesClear (rowSlots c.row)

theorem clear_nil : NamesClear ([] : List (Name α)) := by intro _ h; cases h
theorem clear_append {a b : List (Name α)} (A : NamesClear a) (B : NamesClear b) :
    NamesClear (a++b) := fun k h => (List.mem_append.mp h).elim (A k) (B k)

theorem clear_left {a b : List (Name α)} (p : NamesClear (a++b)) : NamesClear a :=
  fun k h => p k (List.mem_append_left _ h)
theorem clear_right {a b : List (Name α)} (p : NamesClear (a++b)) : NamesClear b :=
  fun k h => p k (List.mem_append_right _ h)

theorem clear_code_names (c : CompTerm (Name α)) (h : CodeClear c) : NamesClear (codeSlots c) :=
  clear_append h.1 h.2

theorem clear_code_variable {v : Name α} (h : ∀ k, .visible k ≠ v) :
    CodeClear (CompTerm.var v) := ⟨fun k m => h k (List.mem_singleton.mp m),fun k m => h k (List.mem_singleton.mp m)⟩

theorem clear_pure {v : TyTerm (Name α)} (B : NamesClear (typeSlots v)) :
    CodeClear (CompTerm.pure v) := ⟨B,clear_nil⟩

theorem clear_joined {a b : RowTerm (Name (Port n))} (A : NamesClear (rowSlots a)) (B : NamesClear (rowSlots b)) :
    NamesClear (rowSlots (joined a b)) := by
  unfold joined
  split
  · exact A
  · split
    · exact B
    · exact A
    · exact clear_append A B

theorem clear_merged {a b : TyTerm (Name (Port n))} (A : NamesClear (typeSlots a)) (B : NamesClear (typeSlots b)) :
    NamesClear (typeSlots (merged a b)) := by
  unfold merged
  split
  · exact A
  · exact clear_append A B

theorem existing_merged {a b : TyTerm (Name (Port n))} (A : Existing a) (B : Existing b) :
    Existing (merged a b) := by
  unfold merged
  split
  · exact A
  · exact .union A B

theorem existing_subst {t : TyTerm α} (h : Existing t) (f : α → CompTerm β)
    (good : ∀ a, Existing (f a).ty) : Existing (t.subst f) := by
  induction h with
  | var k => exact good k
  | base b => exact .base b
  | bottom => exact .bottom
  | top => exact .top
  | empty => exact .empty
  | union _ _ a b => exact .union a b
  | inter _ _ a b => exact .inter a b
  | pair _ _ a b => exact .pair a b
  | record key _ _ a b => exact .record key a b
  | variant key _ a => exact .variant key a
  | arrow _ _ _ _ a b => exact .arrow _ _ a b

theorem code_clear_subst (p : CompTerm (Name α)) (f : Name α → CompTerm (Name β))
    (source : CodeClear p) (result : ∀ k, (∀ d, .visible d ≠ k) → CodeClear (f k)) :
    CodeClear (p.subst f) := by
  constructor
  · intro d present
    obtain ⟨k,m,found⟩ := ty_subst_names _ f _ present
    have no (z : Nat) : .visible z ≠ k := fun eq => source.1 z (eq.symm ▸ m)
    exact clear_code_names (f k) (result k no) d found
  · intro d present
    obtain ⟨k,m,found⟩ := row_subst_names _ f _ present
    have no (z : Nat) : .visible z ≠ k := fun eq => source.2 z (eq.symm ▸ m)
    exact (result k no).2 d found

theorem clamped_clear (b : Bool) : CodeClear (clampedCode (n := n) b) := by
  cases b with
  | false => exact clear_code_variable (fun _ h => by cases h)
  | true =>
    refine ⟨clear_append ?_ clear_nil,?_⟩
    all_goals intro k h; cases List.mem_singleton.mp h

theorem assigned_clear (b : Bool) (k : Name (Port n)) (no : ∀ d, .visible d ≠ k) :
    CodeClear (assignment b k) := by
  unfold assignment
  split
  · exact clamped_clear b
  · exact clear_code_variable no

theorem assigned_existing (b : Bool) (k : Name (Port n)) : Existing (assignment b k).ty := by
  unfold assignment
  split
  · cases b
    · exact .var _
    · exact .inter (.var _) (.base _)
  · exact .var _

theorem abstract_plan_clear (p : Plan n) (H : CodeClear p.code) : CodeClear (abstractPlan p) := by
  have a := clamped_clear (n := n) p.bool
  have b := code_clear_subst p.code (assignment p.bool) H (assigned_clear p.bool)
  exact clear_pure (clear_append (clear_append (clear_append a.1 a.2) b.1) b.2)

theorem abstract_plan_existing (p : Plan n) (h : Existing p.code.ty) : Existing (abstractPlan p).ty := by
  have t : Existing (clampedCode (n := n) p.bool).ty := by
    cases p.bool
    · exact .var _
    · exact .inter (.var _) (.base _)
  exact .arrow _ _ t (existing_subst h _ (assigned_existing _))

end Yulang.I146.C700.ReadbackTotal
