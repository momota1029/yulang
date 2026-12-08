import Yulang.I146WideScalarC700

/-! The constrained scalar walk allocates any private signature type
after all captured values. Its compiler does not change that invariant
when a handler or an algebraic row transform succeeds. -/
namespace Yulang.I146.C700.Wide

open Yulang.I146.C700.BoolLedger (Plan)

open Yulang.I146.C699.Local.GroundScope

open Core.PresenceGeneration (CompTerm)
open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C698.Shared.Assembly.Ground
open Yulang.I146.C698.Shared.IR (render fromRowTerm)

set_option maxHeartbeats 4000000

theorem walk_visited_bounds (gate : Gate n) (table : Declarations Empty) (t : Resolved s)
    (Γ : List (Code n)) (before after : Nat) (q : Plan n)
    (safe : Env before Γ) (ran : walk gate table Γ t before = some (q,after)) :
    before ≤ after ∧ CV after q.code := by
  induction t generalizing Γ before after q with
  | pair a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,first,y,j,second,rfl,rfl⟩ := ran
    have L := ha _ _ _ _ safe first
    have R := hb _ _ _ _ (env_mono L.1 safe) second
    have new := code_mono R.1 L.2
    exact ⟨Nat.le_trans L.1 R.1,both_safe new.1 R.2.1,joined_bound new.2 R.2.2⟩
  | fst a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,first,last⟩ := ran
    have L := ha _ _ _ _ safe first
    split at last
    · rename_i _ _ shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last.symm)
      refine ⟨L.1,?_ ,L.2.2⟩
      have ty := L.2.1
      rw [shape] at ty
      exact take_left ty
    · cases last
  | snd a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,first,last⟩ := ran
    have L := ha _ _ _ _ safe first
    split at last
    · rename_i _ _ shape
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last.symm)
      refine ⟨L.1,?_ ,L.2.2⟩
      have ty := L.2.1
      rw [shape] at ty
      exact take_right ty
    · cases last
  | record tag a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,first,y,j,second,last⟩ := ran
    split at last
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last.symm)
      have L := ha _ _ _ _ safe first
      have R := hb _ _ _ _ (env_mono L.1 safe) second
      have new := code_mono R.1 L.2
      exact ⟨Nat.le_trans L.1 R.1,both_safe new.1 R.2.1,joined_bound new.2 R.2.2⟩
    · cases last
  | field tag a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,first,t,field,rfl,rfl⟩ := ran
    have L := ha _ _ _ _ safe first
    exact ⟨L.1,field_bounded tag L.2.1 field,L.2.2⟩
  | variant tag a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,first,rfl,rfl⟩ := ran
    have L := ha _ _ _ _ safe first
    exact ⟨L.1,L.2.1,L.2.2⟩
  | branch c a b hc ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨g,i,guard,flag,required,l,j,left,r,k,right,rfl,rfl⟩ := ran
    have G := hc _ _ _ _ safe guard
    have L := ha _ _ _ _ (env_mono G.1 safe) left
    have R := hb _ _ _ _ (env_mono (Nat.le_trans G.1 L.1) safe) right
    have new := code_mono R.1 L.2
    exact ⟨Nat.le_trans G.1 (Nat.le_trans L.1 R.1),
      merged_bound new.1 R.2.1,joined_bound (safe_mono (Nat.le_trans L.1 R.1) G.2.2)
        (joined_bound new.2 R.2.2)⟩
  | app a b ha hb =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists] at ran
    obtain ⟨x,i,first,y,j,second,last⟩ := ran
    have L := ha _ _ _ _ safe first
    have R := hb _ _ _ _ (env_mono L.1 safe) second
    split at last
    · rename_i l ir ret or shape
      split at last
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj last.symm)
        have fn := code_mono R.1 L.2
        have ty := fn.1
        rw [shape] at ty
        exact ⟨Nat.le_trans L.1 R.1,take_right (take_left ty),joined_bound fn.2 (take_right ty)⟩
      · cases last
    · cases last
  | letE a b ha hb =>
    simp only [walk] at ran
    split at ran
    · cases ran
    · simp only [bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
      obtain ⟨x,i,first,y,j,second,rfl,rfl⟩ := ran
      have L := ha _ _ _ _ safe first
      have R := hb _ _ _ _ (env_cons (code_pure L.2.1) (env_mono L.1 safe)) second
      exact ⟨Nat.le_trans L.1 R.1,R.2.1,joined_bound (safe_mono R.1 L.2.2) R.2.2⟩
  | request op a ha =>
    simp only [walk,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
    obtain ⟨x,i,first,d,found,v,obtained,rfl,rfl⟩ := ran
    have L := ha _ _ _ _ safe first
    exact ⟨L.1,request_bound d L.2 obtained⟩
  | handler perm op a b c ha hb hc =>
    simp only [walk,bind,Option.bind_eq_some_iff] at ran
    obtain ⟨d,look,last⟩ := ran
    split at last
    · simp only [Option.bind_eq_some_iff,Prod.exists] at last
      obtain ⟨x,i,acted,rt,j,returned,arg,cont,ports,yr,k,armed,last⟩ := last
      split at last
      · cases last
      · simp only [ Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
        obtain ⟨rest,printed,rfl,rfl⟩ := last
        have A := ha _ _ _ _ safe acted
        have B := hb _ _ _ _ (env_cons (code_pure A.2.1) (env_mono A.1 safe)) returned
        have localPorts := handler_bounds d (code_mono B.1 A.2) ports
        have C := hc _ _ _ _ (env_cons localPorts.1 (env_cons localPorts.2
          (env_mono (Nat.le_trans A.1 (Nat.le_trans B.1 (Nat.le_succ _))) safe))) armed
        have mature : j ≤ k := Nat.le_trans (Nat.le_succ _) C.1
        have residual := subtract_bound [d.key] A.2.2 printed
        exact ⟨Nat.le_trans A.1 (Nat.le_trans B.1 mature),merged_bound (safe_mono mature B.2.1) C.2.1,
          joined_bound (safe_mono (Nat.le_trans B.1 mature) residual)
            (joined_bound (safe_mono mature B.2.2) C.2.2)⟩
    · cases last

  | _ =>
    obtain ⟨⟨code,done⟩,hit,⟨rfl,rfl⟩⟩ := Option.map_eq_some_iff.mp ran
    exact ground_visited_bounds _ _ _ _ _ _ safe hit

end Yulang.I146.C700.Wide
