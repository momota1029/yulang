import Yulang.I146HigherPayloadModelsC701

namespace Yulang.I146.C701.Signed.Higher

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code data joined)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize)
open Yulang.I146.C699.Local (localArrow)
open Yulang.I146.C699.Local.Higher (State Val ClosePolicy)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C701.Walk (scan materialize CallPolicy)
open Yulang.I146.C701.Covariant.Data (Shape argument_depth_positive)
open Yulang.I145.C696.Readback (codeSlots typeSlots rowSlots)
open Yulang.I146.C701.Signed (permittedValue permittedRow)

theorem payload_cost (a : Shape) (slot : Nat) :
    a.depth ≤ termSize (payloadAt (s := s) slot a) := by
  induction a <;> simp_all only [payloadAt,Shape.depth,termSize] <;> omega

theorem code_payload_only_names_root (a : Shape) :
    ∀ x ∈ codeSlots (a.code (n := n)), x = binder := by
  have rowOnly {r s : Yulang.Core.PresenceGeneration.RowTerm (Name (Port n))}
      (R : ∀ x ∈ rowSlots r, x = binder) (S : ∀ x ∈ rowSlots s, x = binder) :
      ∀ x ∈ rowSlots (joined r s), x = binder := by
    unfold joined
    split
    · exact R
    · split
      · exact S
      · exact R
      · exact fun k mem => (List.mem_append.mp mem).elim (R k) (S k)
  induction a with
  | root =>
    intro k mem
    rcases List.mem_append.mp mem with l|r <;> exact List.mem_singleton.mp (by assumption)
  | literal b =>
    intro _ mem
    cases mem
  | pair l r il ir =>
    intro k m
    rcases List.mem_append.mp m with child|rows
    · rcases List.mem_append.mp child with L|R
      · exact il k (List.mem_append_left _ L)
      · exact ir k (List.mem_append_left _ R)
    · exact rowOnly (fun j h => il j (List.mem_append_right _ h))
        (fun j h => ir j (List.mem_append_right _ h)) k rows
  | variant tag a ih => exact ih

theorem payload_code_positive (a : Shape) : permittedValue true (a.code (n := n)).ty = true := by
  induction a with
  | root | literal _ => rfl
  | pair l r il ir => exact Bool.and_eq_true_iff.mpr ⟨il,ir⟩
  | variant k a ih => exact ih

theorem reify_code_succeeds_immediately (ds : Declarations Empty) (policy : ClosePolicy n)
    (call : CallPolicy n) (k : Nat) (c : Code n) (st : State n) :
    materialize ds policy (s := s) call (k+1) (.code c) st = some (c,st) := rfl

theorem evaluated_payload_has_no_generated_calls (ds : Declarations Empty)
    (policy : ClosePolicy n) (call : CallPolicy n) (a : Shape)
    (env : List (Val n s)) (atRoot : env[j]? = some (.code (.var binder))) (st : State n)
    (fuel : Nat) (room : a.depth ≤ fuel) :
    scan ds policy call fuel env (payloadAt j a) st = some (.code a.code,st) := by
  induction a generalizing fuel with
  | root =>
    cases fuel with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ k => simp [scan,payloadAt,atRoot,bind,Option.pure_def,Shape.code]
  | literal b =>
    cases fuel with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ k => rfl
  | pair l r il ir =>
    cases fuel with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ k =>
      have maxBound : max l.depth r.depth ≤ k := by simp only [Shape.depth] at room; omega
      have left := Nat.le_trans (Nat.le_max_left l.depth r.depth) maxBound
      have right := Nat.le_trans (Nat.le_max_right l.depth r.depth) maxBound
      have positive := argument_depth_positive l
      obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
      rw [payloadAt,scan]
      simp only [bind,il _ left,ir _ right,Option.bind_some,reify_code_succeeds_immediately,Option.pure_def,Shape.code]
  | variant tag a ih =>
    cases fuel with
    | zero => exact False.elim (by simp [Shape.depth] at room)
    | succ k =>
      have child : a.depth ≤ k := by simp only [Shape.depth] at room; omega
      have positive := argument_depth_positive a
      obtain ⟨m,rfl⟩ : ∃ m, k = m+1 := ⟨k-1,by omega⟩
      rw [payloadAt,scan]
      simp only [bind,ih _ child,Option.bind_some,reify_code_succeeds_immediately,Option.pure_def,Shape.code]

end Yulang.I146.C701.Signed.Higher
