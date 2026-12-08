import Yulang.I146BooleanBranchModelsC699

/-! Boolean guards in the scalar walk carry an explicit lexical
obligation. Only a rigid Boolean or the same root computation can
generate it. The binder's immediate row is not replaced. -/
namespace Yulang.I146.C700.BoolLedger

open Core.PresenceGeneration (Comp CompTerm TyTerm)
open CommonEffectRequestGeneration (Computation Declarations)
open CommonEffectRecursiveSource (Typing Binding Expr)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Value)
open Yulang.I146.C698.Shared.Assembly.Ground (Code compile joined merged data)
open Yulang.I146.C699.Local.GroundScope
open Yulang.I146.C699.Local.Lexical (head_projection_models)
open Yulang.I146.C699.Local.ClosedHigher.BooleanProbe (symbolic_branch_all_outcomes)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I145.C697.Emitter.Data (pair_minimum)

structure Plan (n : Nat) where
  code : Code n
  bool : Bool
  deriving Repr

def RootOK (need : Bool) (γ : Port n → Computation) : Prop :=
  need = true → Common.Subtype (γ .argument).1 (.base .bool)

def test : Value n → Option Bool
  | .base .bool => some false
  | .var (.param .argument) => some true
  | _ => none

def branchCode (a b c : Code n) : Code n :=
  ⟨merged b.ty c.ty,joined a.row (joined b.row c.row)⟩

def gather (table : Declarations Empty) (Γ : List (Code n)) (cut : Nat) : Resolved s → Option (Plan n)
  | .branch g a b => do
    let guard ← gather table Γ cut g
    let need ← test guard.code.ty
    let left ← gather table Γ cut a
    let right ← gather table Γ cut b
    return ⟨branchCode guard.code left.code right.code, ((guard.bool || need) || left.bool) || right.bool⟩
  | .pair a b => do
    let left ← gather table Γ cut a
    let right ← gather table Γ cut b
    return ⟨data .pair left.code right.code,left.bool || right.bool⟩
  | t => ((compile table Γ t cut).map Prod.fst).map (fun c => ⟨c,false⟩)

theorem test_exact (s : Nat) (γ : Port n → Computation) (c : Code n) (b : Bool)
    (ran : test c.ty = some b) :
    Common.Subtype (valCode s γ c).1 (.base .bool) ↔ RootOK b γ := by
  unfold test at ran
  split at ran
  · rename_i known
    obtain rfl := Option.some.inj ran.symm
    have typing : Common.Subtype (valCode s γ c).1 (.base .bool) := by
      change Common.Subtype (c.ty.eval Common.model (decode s γ)) _
      rw [known]
      exact Common.subtype_refl _
    exact ⟨fun _ no => False.elim (Bool.noConfusion no),fun _ => typing⟩
  · rename_i known
    obtain rfl := Option.some.inj ran.symm
    change Common.Subtype (c.ty.eval Common.model (decode s γ)) _ ↔ _
    rw [known]
    change Common.Subtype (γ .argument).1 (.base .bool) ↔ (true = true → _)
    exact ⟨fun h _ => h,fun h => h rfl⟩
  · cases ran

theorem root_or (x y : Bool) (γ : Port n → Computation) :
    RootOK (x || y) γ ↔ RootOK x γ ∧ RootOK y γ := by
  cases x <;> cases y <;> simp [RootOK]

def ExactModels (table : Declarations Empty) (Γ : List (Code n)) (t : Resolved s)
    (plan : Plan n) (γ : Port n → Computation) : Prop :=
  ∀ out, Typing (signatures table) (arity s γ Γ) t.embed out ↔
    RootOK plan.bool γ ∧ Comp.le Common.model (valCode s γ plan.code) out

theorem ground_no_bool (table : Declarations Empty) (Γ : List (Code n)) (t : Resolved s)
    (cut : Nat) (p : Plan n) (safe : Env cut Γ)
    (ran : ((compile table Γ t cut).map Prod.fst).map (fun c => (⟨c,false⟩ : Plan n)) = some p)
    (γ : Port n → Computation) : ExactModels table Γ t p γ := by
  obtain ⟨code,observed,rfl⟩ := Option.map_eq_some_iff.mp ran
  intro out
  have exactAt := head_projection_models table Γ cut t code safe observed γ out
  exact exactAt.trans ⟨fun h => ⟨by simp [RootOK],h⟩,And.right⟩

theorem pair_models (table : Declarations Empty) (Γ : List (Code n)) (a b : Resolved s)
    (x y : Plan n) (γ : Port n → Computation)
    (left : ExactModels table Γ a x γ) (right : ExactModels table Γ b y γ) :
    ExactModels table Γ (.pair a b) ⟨data .pair x.code y.code,x.bool || y.bool⟩ γ := by
  intro out
  have eq : valCode s γ (data .pair x.code y.code) =
      (Common.pair (valCode s γ x.code).1 (valCode s γ y.code).1,
        Common.rowJoin (valCode s γ x.code).2 (valCode s γ y.code).2) :=
    Prod.ext rfl (ground_row_join s γ x.code.row y.code.row)
  constructor
  · intro h
    obtain ⟨p,q,L,R,_⟩ := (Typing.pair_iff _ _ _ _ _).mp h
    have l := ((left p).mp L).1
    have r := ((right q).mp R).1
    have mins := pair_minimum _ _ _ _ _ _
      (fun o => (left o).trans ⟨And.right,fun h => ⟨l,h⟩⟩)
      (fun o => (right o).trans ⟨And.right,fun h => ⟨r,h⟩⟩) out
    exact ⟨(root_or _ _ _).mpr ⟨l,r⟩,eq.symm ▸ mins.mp h⟩
  · rintro ⟨flags,bound⟩
    obtain ⟨l,r⟩ := (root_or _ _ _).mp flags
    exact (pair_minimum _ _ _ _ _ _
      (fun o => (left o).trans ⟨And.right,fun h => ⟨l,h⟩⟩)
      (fun o => (right o).trans ⟨And.right,fun h => ⟨r,h⟩⟩) out).mpr (eq ▸ bound)

theorem branch_models (table : Declarations Empty) (Γ : List (Code n)) (g a b : Resolved s)
    (z x y : Plan n) (γ : Port n → Computation) (need : Bool)
    (ran : test z.code.ty = some need)
    (child : ExactModels table Γ g z γ) (left : ExactModels table Γ a x γ) (right : ExactModels table Γ b y γ) :
    ExactModels table Γ (.branch g a b)
      ⟨branchCode z.code x.code y.code,((z.bool || need) || x.bool) || y.bool⟩ γ := by
  intro out
  have meaning (C : RootOK z.bool γ) (L : RootOK x.bool γ) (R : RootOK y.bool γ) :
      Typing (signatures table) (arity s γ Γ) (.branch g.embed a.embed b.embed) out ↔
        RootOK need γ ∧ Comp.le Common.model (valCode s γ (branchCode z.code x.code y.code)) out := by
    have rule := symbolic_branch_all_outcomes
      (fun o => (child o).trans ⟨And.right,fun h => ⟨C,h⟩⟩)
      (fun o => (left o).trans ⟨And.right,fun h => ⟨L,h⟩⟩)
      (fun o => (right o).trans ⟨And.right,fun h => ⟨R,h⟩⟩) out
    have rows :
        (joined z.code.row (joined x.code.row y.code.row)).eval Common.model (decode s γ) =
          Common.rowJoin (valCode s γ z.code).2
            (Common.rowJoin (valCode s γ x.code).2 (valCode s γ y.code).2) := by
      rw [ground_row_join,ground_row_join]
      rfl
    have value := merged_value s γ x.code.ty y.code.ty
    let canonical : Computation :=
      (.union (valCode s γ x.code).1 (valCode s γ y.code).1,
        Common.rowJoin (valCode s γ z.code).2 (Common.rowJoin (valCode s γ x.code).2 (valCode s γ y.code).2))
    have down : Comp.le Common.model (valCode s γ (branchCode z.code x.code y.code)) canonical := by
      refine ⟨value.1,?_⟩
      change Common.rowLe ((joined z.code.row (joined x.code.row y.code.row)).eval Common.model (decode s γ)) canonical.2
      rw [rows]
      exact Common.rowLe_refl _
    have up : Comp.le Common.model canonical (valCode s γ (branchCode z.code x.code y.code)) := by
      refine ⟨value.2,?_⟩
      change Common.rowLe canonical.2 ((joined z.code.row (joined x.code.row y.code.row)).eval Common.model (decode s γ))
      rw [rows]
      exact Common.rowLe_refl _
    exact rule.trans
      ⟨fun ⟨e,h⟩ => ⟨(test_exact _ _ _ _ ran).mp e,
        Yulang.I144.C690.FamilySemantics.le_trans _ _ _ down h⟩,
       fun ⟨e,h⟩ => ⟨(test_exact _ _ _ _ ran).mpr e,
        Yulang.I144.C690.FamilySemantics.le_trans _ _ _ up h⟩⟩

  constructor
  · intro h
    obtain ⟨gRow,u,v,tg,ta,tb,_⟩ := (Typing.branch_iff _ _ _ _ _ _).mp h
    have C := ((child (_,gRow)).mp tg).1
    have L := ((left u).mp ta).1
    have R := ((right v).mp tb).1
    have outEq := (meaning C L R).mp h
    exact ⟨(root_or _ _ _).mpr ⟨(root_or _ _ _).mpr ⟨(root_or _ _ _).mpr ⟨C,outEq.1⟩,L⟩,R⟩,outEq.2⟩
  · rintro ⟨flags,bound⟩
    obtain ⟨Both,R⟩ := (root_or _ _ _).mp flags
    obtain ⟨First,L⟩ := (root_or _ _ _).mp Both
    obtain ⟨C,E⟩ := (root_or _ _ _).mp First
    exact (meaning C L R).mpr ⟨E,bound⟩

theorem gather_exact (table : Declarations Empty) (Γ : List (Code n)) (cut : Nat)
    (t : Resolved s) (p : Plan n) (safe : Env cut Γ) (ran : gather table Γ cut t = some p)
    (γ : Port n → Computation) : ExactModels table Γ t p γ := by
  induction t generalizing p with
  | branch g a b hg ha hb =>
    simp only [gather,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨z,hit,k,need,x,lo,y,hi,rfl⟩ := ran
    exact branch_models _ _ _ _ _ _ _ _ _ _ need (hg _ hit) (ha _ lo) (hb _ hi)
  | pair a b ha hb =>
    simp only [gather,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq] at ran
    obtain ⟨x,L,y,R,rfl⟩ := ran
    exact pair_models _ _ _ _ _ _ _ (ha _ L) (hb _ R)
  | _ => exact ground_no_bool _ _ _ _ _ safe ran γ

end Yulang.I146.C700.BoolLedger
