import Yulang.I146FamilyDataEmitterC701
import Yulang.I146OrdinarySyntaxNamesC700

/-! Uniform closure of the actual finite ledger when no local row is
allocated. Source operation keys and valuation centres are preserved
literally by lowering and the public port rename. -/
namespace Yulang.I146.C701.FamilyData

open Core.PresenceGeneration (CompTerm TyTerm RowTerm)
open Yulang.I143.C688
open Yulang.I145.C697.Emitter
open Yulang.I145.C697.Emitter.FiniteAdapter (RawRead Rigid packet lowerTest obvious visibleName)
open Yulang.I145.C697.Rows (Test)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots cleanCode)
open Yulang.I145.C698.Alloc (ty_rename_names row_rename_names)
open Yulang.I145.C697
open Yulang.I146.C698.Shared.Assembly (Port Draft liftName)
open Yulang.I146.C700.ReadbackTotal (clean_code_slots)
open Yulang.I146.C700.Relocation (code_identity_on_used)

variable {n : Nat} {table : List (SymbolicCenter.Ref n)}

def gate : Test (Heads.Names (Rigid n) 0) := .value (.base .unit) (.base .unit)

theorem all_lowered_are_gate (e : Expr table) :
    ∀ q ∈ (packet 0 e.step).needs, q = gate := by
  intro q h
  obtain ⟨before,seen,rfl⟩ := List.mem_map.mp h
  rw [needs_are_only_unit e before seen]
  rfl

theorem partition_only_unit (xs : List (Test (Heads.Names (Rigid n) 0)))
    (h : ∀ q ∈ xs, q = gate) : Heads.partition xs = (Heads.empty,xs) := by
  induction xs with
  | nil => rfl
  | cons k ks ih =>
    obtain rfl := h k List.mem_cons_self
    simp only [Heads.partition,ih (fun q ok => h q (List.mem_cons.mpr (.inr ok))),Heads.extract,gate]

theorem substitution_at_zero (key : Heads.Names (Rigid n) 0) :
    Heads.substitution Heads.empty key = .var key := by
  cases key with
  | operation _ => rfl
  | parameter p =>
    cases p with
    | inl k => rfl
    | inr k => exact Fin.elim0 k

def after (e : Expr table) : Heads.Pending (Rigid n) 0 :=
  ⟨cleanCode (packet 0 e.step).body,(packet 0 e.step).needs⟩

theorem transformed_stays_at_source_names (e : Expr table) :
    Heads.transformed Heads.empty (packet 0 e.step) = after e := by
  have identity (c : CompTerm (Heads.Names (Rigid n) 0)) :
      c.subst (Heads.substitution Heads.empty) = c :=
    code_identity_on_used c _ (fun k _ => substitution_at_zero k)
  have test_id (q : Test (Heads.Names (Rigid n) 0)) (h : q ∈ (packet 0 e.step).needs) :
      q.subst (Heads.substitution Heads.empty) = q := by
    rw [all_lowered_are_gate _ _ h]
    rfl
  have simple := (List.map_congr_left test_id).trans (List.map_id _)
  unfold Heads.transformed after
  rw [identity,simple]

theorem actual_no_local_ledger (e : Expr table) :
    FiniteAdapter.run table e.ast = some ⟨0,e.step,after e⟩ := by
  simp only [FiniteAdapter.run,visit_family_data,bind,Option.bind_some,Option.pure_def]
  have p := partition_only_unit _ (all_lowered_are_gate e)
  unfold Heads.closeRows Heads.residual
  rw [p]
  have okay : CommonRowHeadFlow.check ((Heads.empty : Heads.Problem 0).semantics 1) = true := rfl
  simp only [Heads.eliminate,okay,ite_true,Option.bind_some]
  exact congrArg some (congrArg (RawRead.mk 0 e.step) (transformed_stays_at_source_names e))

theorem rename_code_slots (c : CompTerm α) (f : α → β) :
    codeSlots (c.rename f) = (codeSlots c).map f := by
  unfold codeSlots
  change typeSlots (c.ty.rename f) ++ rowSlots (c.row.rename f) = _
  rw [ty_rename_names,row_rename_names,List.map_append]

theorem all_public_names (e : Expr table) : (codeSlots (after e).body).all visibleName = true := by
  apply List.all_eq_true.mpr
  intro key seen
  change key ∈ codeSlots (cleanCode (e.step.code.rename (FiniteAdapter.classify 0))) at seen
  rw [clean_code_slots,rename_code_slots] at seen
  obtain ⟨prior,proof,rfl⟩ := List.mem_map.mp seen
  have no := no_free_slot e prior proof
  cases prior with
  | operation k => rfl
  | parameter a =>
    cases a with
    | center j => rfl
    | localSlot j => cases no

def familyDraft (e : Expr table) : Draft n := ⟨[],(after e).body.rename liftName⟩

theorem actual_public_draft (e : Expr table) :
    Yulang.I146.C698.Shared.Assembly.selectedDraft table e.ast = some (familyDraft e) := by
  have simple : (after e).needs.all obvious = true := by
    apply List.all_eq_true.mpr
    intro c seen
    rw [all_lowered_are_gate e c seen]
    rfl
  simp only [Yulang.I146.C698.Shared.Assembly.selectedDraft,
    Yulang.I146.C698.Shared.Assembly.ordinaryDraft,actual_no_local_ledger,
    Option.bind_some,Yulang.I146.C698.Shared.Assembly.simpleDraft,Option.orElse,
    simple,all_public_names,Bool.and_self,ite_true,familyDraft]

end Yulang.I146.C701.FamilyData
