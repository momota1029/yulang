import Yulang.I146CloserPreservationC699

/-! Guarded evaluation/reification preserves every prior outward
obligation in order. This is an execution invariant, not a fuel premise
on any declarative source-coverage theorem. -/
namespace Yulang.I146.C699.Local.Seed.Covariant

open Yulang.I146.C699.Local.Higher
open Yulang.I146.C699.Local.Monomorphic.Run (mayInline)

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)

set_option maxHeartbeats 4000000

theorem execution_conserves (ds : Declarations Empty) (mode : Closer n) (closes : CloserPreserves mode) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a → evaluate ds mode fuel env t a = some (v,b) → Ext a b) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a → reify ds mode fuel t a = some (c,b) → Ext a b) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ h
      cases h
    · intro _ _ _ _ _ h
      cases h
  | succ k ih =>
    constructor
    · intro env t a b value good ran
      cases t with
      | var i =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,_,rfl,rfl⟩ := ran
        exact ext_refl _ good
      | lit scalar =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ext_refl _ good
      | emptyRecord =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ext_refl _ good
      | lam body =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨Nat.le_refl _,rfl,prefix_refl _,prefix_refl _,good⟩
      | letE l r =>
        simp only [evaluate] at ran
        split at ran
        · cases ran
        · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
          obtain ⟨stored,next,first,last⟩ := ran
          have E := ih.1 _ _ _ _ _ good first
          cases stored with
          | code c =>
            exact ext_trans E (ih.1 _ _ _ _ _ E.well last)
          | closure id term cap =>
            cases attempt : reify ds mode k (.closure id term cap) next with
            | none =>
              simp only [attempt] at last
              exact ext_trans E (ih.1 _ _ _ _ _ E.well last)
            | some returned =>
              obtain ⟨c,validated⟩ := returned
              have validatedExt := ih.2 _ _ _ _ E.well attempt
              by_cases accepted : onlyLocalProgress next validated = true
              · simp only [attempt,accepted,ite_true] at last
                exact ext_trans (ext_trans E validatedExt) (ih.1 _ _ _ _ _ validatedExt.well last)
              · simp only [attempt,accepted] at last
                exact ext_trans E (ih.1 _ _ _ _ _ E.well last)
      | app f x =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have A := ih.1 _ _ _ _ _ good fr
        have B := ih.1 _ _ _ _ _ A.well xr
        cases fn with
        | closure ticket body cap =>
          change (if mayInline body arg then
              (evaluate ds mode k (arg::cap) body j).bind
                (fun x => some (x.1,x.2.discharge ticket)) else none) = some (value,b) at last
          split at last
          · simp only [Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at last
            obtain ⟨ret,done,used,rfl,rfl⟩ := last
            exact ext_discharge (ext_trans (ext_trans A B) (ih.1 _ _ _ _ _ B.well used)) ticket
          · cases last
        | code typed =>
          simp only [ Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨argument,k,reified,result,l,added,rfl,rfl⟩ := last
          have C := ih.2 _ _ _ _ B.well reified
          exact ext_trans (ext_trans A (ext_trans B C)) (add_call_extends _ _ _ _ _ C.well added)
      | pair aTerm bTerm =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,k,eb,cb,l,rb,rfl,rfl⟩ := ran
        have A := ih.1 _ _ _ _ _ good ea
        have B := ih.2 _ _ _ _ A.well ra
        have C := ih.1 _ _ _ _ _ B.well eb
        have D := ih.2 _ _ _ _ C.well rb
        exact ext_trans A (ext_trans B (ext_trans C D))
      | fst input =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        have B := ih.2 _ _ _ _ A.well read
        split at done
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          exact ext_trans A B
        · cases done
      | snd input =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        have B := ih.2 _ _ _ _ A.well read
        split at done
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          exact ext_trans A B
        · cases done
      | variant tag input =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        exact ext_trans A (ih.2 _ _ _ _ A.well read)
      | request op input =>
        simp only [evaluate,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,decl,found,output,request,rfl,rfl⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        exact ext_trans A (ih.2 _ _ _ _ A.well read)
      | _ => cases ran
    · intro t a b c good ran
      cases t with
      | code v =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ext_refl _ good
      | closure ticket body cap =>
        simp only [reify,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,i,run,new,k,result,closed⟩ := ran
        have A := ih.1 _ _ _ _ _ (opened_well a good) run
        have B := ih.2 _ _ _ _ A.well result
        exact closes a k b new c ticket good (ext_trans A B) closed

theorem eager_does_not_discard_an_enclosing_constraint
    (ds : Declarations Empty) (mode : Closer n) (closes : CloserPreserves mode) (fuel : Nat)
    (stored : Val n s) (initial final : State n) (c : Code n) (good : Well initial)
    (ran : reify ds mode fuel stored initial = some (c,final))
    (trusted : onlyLocalProgress initial final = true) :
    final.internal.calls = initial.internal.calls ∧
    final.localDemands = initial.localDemands ∧ final.active = initial.active :=
  prefix_under_equal_lengths ((execution_conserves ds mode closes fuel).2 stored initial final c good ran) trusted

theorem default_execution_conserves (ds : Declarations Empty) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a → evaluate ds closeCovariant fuel env t a = some (v,b) → Ext a b) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a → reify ds closeCovariant fuel t a = some (c,b) → Ext a b) :=
  execution_conserves ds closeCovariant covariant_closing_conserves fuel

end Yulang.I146.C699.Local.Seed.Covariant
