import Yulang.I146FamilyRecordSpineC702

/-! At cutoff zero the ordinary ledger still checks every record-tail
width. It never instantiates a symbolic centre to demonstrate width. -/
namespace Yulang.I146.C702.Records

open Core.PresenceGeneration (CompTerm TyTerm)
open Yulang.I141.C675 (Resolved)
open Yulang.I145.C697
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead Rigid packet lowerTest obvious visibleName)
open Yulang.I145.C697.Rows (Test)
open Yulang.I145.C696.Readback (codeSlots cleanCode)
open Yulang.I146.C698.Shared.Assembly (Draft liftName)
open Yulang.I146.C700.ReadbackTotal (clean_code_slots)
open Yulang.I146.C700.Relocation (code_identity_on_used)
open Yulang.I146.C701.FamilyData

inductive Cheap : Need n → Prop
  | unit : Cheap (.val (.base .unit) (.base .unit))
  | empty : Cheap (.val .exactEmpty .emptyRecord)
  | record (tag : Nat) (head tail : Ty n) :
    Cheap (.val (.record tag head tail) .emptyRecord)

theorem width_of_the_tail_is_a_real_check (ls : Spine table) :
    Cheap (.val (step ls).code.ty .emptyRecord) := by
  cases ls with
  | nil => exact .empty
  | cons p ps => exact .record p.1 p.2.step.code.ty (step ps).code.ty

theorem closed_record_needs_are_covered (ls : Spine table) : ∀ w ∈ (step ls).needs, Cheap w := by
  induction ls with
  | nil => intro _ h; cases h
  | cons p ps ih =>
    intro w hit
    change w ∈ (p.2.step.needs ++ (step ps).needs) ++ [_] at hit
    rcases List.mem_append.mp hit with older | width
    · rcases List.mem_append.mp older with field | tail
      · rw [needs_are_only_unit p.2 w field]
        exact .unit
      · exact ih w tail
    · obtain rfl := List.mem_singleton.mp width
      exact width_of_the_tail_is_a_real_check ps

def ValueOnly (t : Test α) : Prop := ∃ a b, t = .value a b

theorem lowered_check_is_an_obvious_value {g : Need n} (safe : Cheap g) :
    ValueOnly (lowerTest 0 g) ∧ obvious (lowerTest 0 g) = true := by
  cases safe <;> exact ⟨⟨_,_,rfl⟩,rfl⟩

theorem lowered_list_has_only_values (xs : List (Test (Heads.Names (Rigid n) 0)))
    (valueTests : ∀ q ∈ xs, ValueOnly q) :
    Heads.partition xs = (Heads.empty,xs) := by
  induction xs with
  | nil => rfl
  | cons q qs ih =>
    obtain ⟨_,_,rfl⟩ := valueTests q List.mem_cons_self
    simp only [Heads.partition,Heads.extract,ih (fun q seen => valueTests q (List.mem_cons_of_mem _ seen))]

theorem value_goal_is_unchanged_at_zero (q : Test (Heads.Names (Rigid n) 0)) (v : ValueOnly q) :
    q.subst (Heads.substitution Heads.empty) = q := by
  obtain ⟨a,b,rfl⟩ := v
  have H (t : TyTerm (Heads.Names (Rigid n) 0)) :
      t.subst (Heads.substitution Heads.empty) = t := by
    have same := code_identity_on_used (.pure t) (Heads.substitution Heads.empty)
      (fun p _ => substitution_at_zero p)
    exact congrArg CompTerm.ty same
  change Test.value (a.subst _) (b.subst _) = Test.value a b
  rw [H,H]

def flatAfter (q : Step n) : Heads.Pending (Rigid n) 0 :=
  ⟨cleanCode (packet 0 q).body,(packet 0 q).needs⟩

theorem the_real_cutoff_zero_ledger (table : Table n) (t : Resolved 1) (q : Step n)
    (got : visit table [] t 0 = some (q,0)) (h : ∀ w ∈ q.needs, Cheap w) :
    FiniteAdapter.run table t = some ⟨0,q,flatAfter q⟩ := by
  have values (w : Test (Heads.Names (Rigid n) 0)) (mem : w ∈ (packet 0 q).needs) : ValueOnly w := by
    obtain ⟨prior,seen,rfl⟩ := List.mem_map.mp mem
    exact (lowered_check_is_an_obvious_value (h prior seen)).1
  have derivative : Heads.partition (packet 0 q).needs = (Heads.empty,(packet 0 q).needs) :=
    lowered_list_has_only_values _ values
  have id₁ (c : CompTerm (Heads.Names (Rigid n) 0)) :
      c.subst (Heads.substitution Heads.empty) = c :=
    code_identity_on_used c _ (fun p _ => substitution_at_zero p)
  have id₂ := (List.map_congr_left (fun w mem => value_goal_is_unchanged_at_zero w (values w mem))).trans
    (List.map_id (packet 0 q).needs)
  have transform : Heads.transformed Heads.empty (packet 0 q) = flatAfter q := by
    unfold Heads.transformed flatAfter
    rw [id₁,id₂]
  simp only [FiniteAdapter.run,got,bind,Option.bind_some,Option.pure_def]
  unfold Heads.closeRows Heads.residual
  rw [derivative]
  have okay : CommonRowHeadFlow.check ((Heads.empty : Heads.Problem 0).semantics 1) = true := rfl
  simp only [Heads.eliminate,okay,ite_true,Option.bind_some]
  exact congrArg some (congrArg (RawRead.mk 0 q) transform)

theorem exact_names_survive_only_rigid_lowering (q : Step n) (names : CodeNoLocal q.code) :
    (codeSlots (flatAfter q).body).all visibleName = true := by
  apply List.all_eq_true.mpr
  intro p seen
  change p ∈ codeSlots (cleanCode (q.code.rename (FiniteAdapter.classify 0))) at seen
  rw [clean_code_slots,rename_code_slots] at seen
  obtain ⟨k,mem,rfl⟩ := List.mem_map.mp seen
  have he := names k mem
  cases k with
  | operation j => rfl
  | parameter c =>
    cases c with
    | center i => rfl
    | localSlot j => cases he

def existingDraft (q : Step n) : Draft n := ⟨[],(flatAfter q).body.rename liftName⟩

theorem constructed_data_uses_the_actual_existing_public_draft (table : Table n) (t : Resolved 1)
    (q : Step n) (got : visit table [] t 0 = some (q,0)) (h : ∀ w ∈ q.needs, Cheap w)
    (names : CodeNoLocal q.code) :
    Yulang.I146.C698.Shared.Assembly.selectedDraft table t = some (existingDraft q) := by
  have valid : (flatAfter q).needs.all obvious = true := by
    apply List.all_eq_true.mpr
    intro w m
    obtain ⟨prior,hit,rfl⟩ := List.mem_map.mp m
    exact (lowered_check_is_an_obvious_value (h prior hit)).2
  simp only [Yulang.I146.C698.Shared.Assembly.selectedDraft,
    Yulang.I146.C698.Shared.Assembly.ordinaryDraft,the_real_cutoff_zero_ledger _ _ _ got h,
    Option.bind_some,Yulang.I146.C698.Shared.Assembly.simpleDraft,Option.orElse,
    valid,exact_names_survive_only_rigid_lowering q names,Bool.and_self,ite_true,existingDraft]

end Yulang.I146.C702.Records
