import Yulang.I146RetainedCallWalkC701
import Yulang.I146HigherLedgerBasicsC699

/-! A parametric conservation theorem for the single call walk:
preservation under an ordinary call is enough for every successful
scan, even when a speculative closure check is accepted. -/
namespace Yulang.I146.C701.Walk

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared.Assembly.Ground (Code)
open Yulang.I146.C699.Local.Higher
open Yulang.I146.C700.SelfDemand (classify)

def Conserving (call : CallPolicy n) : Prop :=
  ∀ f x a b v, Well a → call f x a = some (v,b) → Ext a b

theorem retained_call_preserves : Conserving (retainedCall (n := n)) := by
  intro f x a b v good ran
  unfold retainedCall at ran
  split at ran
  · cases classified : classify x with
    | none => simp [classified,bind] at ran
    | some label =>
      simp only [classified,bind,Option.bind_some,Option.pure_def] at ran
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨Nat.le_succ _,rfl,⟨[_],rfl⟩,prefix_refl _,
        ⟨fun j m => Nat.lt_trans (good.1 j m) (Nat.lt_succ_self _),good.2⟩⟩
  · exact add_call_extends _ _ _ _ _ good ran

set_option maxHeartbeats 4000000

theorem walk_conserves (ds : Declarations Empty) (policy : ClosePolicy n)
    (call : CallPolicy n) (preserves : Conserving call) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a → scan ds policy call fuel env t a = some (v,b) → Ext a b) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a → materialize ds policy call fuel t a = some (c,b) → Ext a b) := by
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
        simp only [scan,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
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
        simp only [scan] at ran
        split at ran
        · cases ran
        · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
          obtain ⟨stored,next,first,last⟩ := ran
          have E := ih.1 _ _ _ _ _ good first
          cases stored with
          | code c =>
            exact ext_trans E (ih.1 _ _ _ _ _ E.well last)
          | closure id term cap =>
            cases attempt : materialize ds policy call k (.closure id term cap) next with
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
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have A := ih.1 _ _ _ _ _ good fr
        have B := ih.1 _ _ _ _ _ A.well xr
        cases fn with
        | closure ticket body cap =>
          simp only [ Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨ret,done,used,rfl,rfl⟩ := last
          exact ext_discharge (ext_trans (ext_trans A B) (ih.1 _ _ _ _ _ B.well used)) ticket
        | code typed =>
          simp only [ Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨argument,k,reified,result,l,added,rfl,rfl⟩ := last
          have C := ih.2 _ _ _ _ B.well reified
          exact ext_trans (ext_trans A (ext_trans B C)) (preserves _ _ _ _ _ C.well added)
      | pair aTerm bTerm =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,k,eb,cb,l,rb,rfl,rfl⟩ := ran
        have A := ih.1 _ _ _ _ _ good ea
        have B := ih.2 _ _ _ _ A.well ra
        have C := ih.1 _ _ _ _ _ B.well eb
        have D := ih.2 _ _ _ _ C.well rb
        exact ext_trans A (ext_trans B (ext_trans C D))
      | fst input =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        have B := ih.2 _ _ _ _ A.well read
        split at done
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          exact ext_trans A B
        · cases done
      | snd input =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        have B := ih.2 _ _ _ _ A.well read
        split at done
        · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          exact ext_trans A B
        · cases done
      | variant tag input =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have A := ih.1 _ _ _ _ _ good hit
        exact ext_trans A (ih.2 _ _ _ _ A.well read)
      | request op input =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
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
        simp only [materialize,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,i,run,new,k,result,closed⟩ := ran
        have A := ih.1 _ _ _ _ _ (opened_well a good) run
        have B := ih.2 _ _ _ _ A.well result
        exact closing_restores policy a k b new c ticket good (ext_trans A B) closed


theorem accepted_eager_readback_has_no_lost_call
    (ds : Declarations Empty) (policy : ClosePolicy n) (fuel : Nat)
    (stored : Val n s) (initial final : State n) (c : Code n) (good : Well initial)
    (ran : materialize ds policy retainedCall fuel stored initial = some (c,final))
    (trusted : onlyLocalProgress initial final = true) :
    final.internal.calls = initial.internal.calls ∧
    final.localDemands = initial.localDemands ∧ final.active = initial.active :=
  prefix_under_equal_lengths
    ((walk_conserves ds policy retainedCall retained_call_preserves fuel).2 stored initial final c good ran) trusted

end Yulang.I146.C701.Walk
