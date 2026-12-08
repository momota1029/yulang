import Yulang.I146FreshCallTransitionsC701

/-! Verified for the actual parameterized constructor walk. Every
allocated result and every used site name in a saved value or ledger
lies below the current counter. Speculative elaboration cannot leak
names from the state it discarded. -/
namespace Yulang.I146.C701.Fresh

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code requestCode)
open Yulang.I146.C699.Local.Higher (State Val Well ClosePolicy Ext newFormal closeFormal
  onlyLocalProgress opened_well)
open Yulang.I146.C699.Local.GroundScope (CV code_mono code_pure exact_nil take_left take_right request_bound)
open Yulang.I146.C701.Walk

set_option maxHeartbeats 6000000 in
theorem walk_has_no_future_names (ds : Declarations Empty) (policy : ClosePolicy n)
    (boundClose : ScopedClose policy) (call : CallPolicy n) (conserve : Conserving call)
    (boundCall : ScopedCall call) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a → Ledger a → Environment a.internal.next env →
      scan ds policy call fuel env t a = some (v,b) →
        Ledger b ∧ ValueBound b.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a → Ledger a → ValueBound a.internal.next t →
      materialize ds policy call fuel t a = some (c,b) →
        Ledger b ∧ CV b.internal.next c) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ no; cases no
    · intro _ _ _ _ _ _ _ no; cases no
  | succ k ih =>
    have advanced := walk_conserves (s := s) ds policy call conserve k
    constructor
    · intro env t a b v good ledger scopedEnv ran
      cases t with
      | var j =>
        simp only [scan,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨q,m,rfl,rfl⟩ := ran
        exact ⟨ledger,scopedEnv q (List.mem_of_getElem? m)⟩
      | lit b =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨ledger,.code (code_pure (exact_nil _))⟩
      | emptyRecord =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨ledger,.code (code_pure (exact_nil _))⟩
      | lam body =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨ledger,.closure scopedEnv⟩
      | letE l r =>
        simp only [scan] at ran
        split at ran
        · cases ran
        · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
          obtain ⟨stored,i,first,last⟩ := ran
          have A := advanced.1 _ _ _ _ _ good first
          have A' := ih.1 _ _ _ _ _ good ledger scopedEnv first
          have old := environment_mono A.next scopedEnv
          cases stored with
          | code c =>
            exact ih.1 _ _ _ _ _ A.well A'.1 (env_push A'.2 old) last
          | closure id term cap =>
            cases attempt : materialize ds policy call k (.closure id term cap) i with
            | none =>
              simp only [attempt] at last
              exact ih.1 _ _ _ _ _ A.well A'.1 (env_push A'.2 old) last
            | some returned =>
              obtain ⟨c,validated⟩ := returned
              have validatedExt := advanced.2 _ _ _ _ A.well attempt
              have validate := ih.2 _ _ _ _ A.well A'.1 A'.2 attempt
              by_cases accepted : onlyLocalProgress i validated = true
              · simp only [attempt,accepted,ite_true] at last
                exact ih.1 _ _ _ _ _ validatedExt.well validate.1
                  (environment_mono validatedExt.next (env_push A'.2 old)) last
              · simp only [attempt,accepted] at last
                exact ih.1 _ _ _ _ _ A.well A'.1 (env_push A'.2 old) last
      | app f x =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have A := advanced.1 _ _ _ _ _ good fr
        have B := advanced.1 _ _ _ _ _ A.well xr
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv fr
        have B' := ih.1 _ _ _ _ _ A.well A'.1 (environment_mono A.next scopedEnv) xr
        cases fn with
        | closure ticket body cap =>
          simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨ret,done,used,rfl,rfl⟩ := last
          match A'.2 with
          | .closure captured =>
            have preserved := ih.1 _ _ _ _ _ B.well B'.1 (env_push B'.2 (environment_mono B.next captured)) used
            exact preserved
        | code typed =>
          simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨argument,l,reified,result,m,added,rfl,rfl⟩ := last
          have C := advanced.2 _ _ _ _ B.well reified
          have C' := ih.2 _ _ _ _ B.well B'.1 B'.2 reified
          match A'.2 with
          | .code names =>
            have step := boundCall typed argument l m result (code_mono (Nat.le_trans B.next C.next) names)
              C'.2 C'.1 added
            exact ⟨step.1,.code step.2⟩
      | pair left right =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,l,eb,cb,m,rb,rfl,rfl⟩ := ran
        have A := advanced.1 _ _ _ _ _ good ea
        have B := advanced.2 _ _ _ _ A.well ra
        have C := advanced.1 _ _ _ _ _ B.well eb
        have D := advanced.2 _ _ _ _ C.well rb
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv ea
        have B' := ih.2 _ _ _ _ A.well A'.1 A'.2 ra
        have C' := ih.1 _ _ _ _ _ B.well B'.1 (environment_mono (Nat.le_trans A.next B.next) scopedEnv) eb
        have D' := ih.2 _ _ _ _ C.well C'.1 C'.2 rb
        exact ⟨D'.1,.code (binary_code_bounds rfl (code_mono (Nat.le_trans C.next D.next) B'.2) D'.2)⟩
      | fst a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := advanced.1 _ _ _ _ _ good hit
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have B := ih.2 _ _ _ _ A.well A'.1 A'.2 read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := B.2.1
          rw [cut] at two
          exact ⟨B.1,.code ⟨take_left two,B.2.2⟩⟩
        · cases done
      | snd a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have A := advanced.1 _ _ _ _ _ good hit
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have B := ih.2 _ _ _ _ A.well A'.1 A'.2 read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := B.2.1
          rw [cut] at two
          exact ⟨B.1,.code ⟨take_right two,B.2.2⟩⟩
        · cases done
      | variant tag a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have A := advanced.1 _ _ _ _ _ good hit
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have B := ih.2 _ _ _ _ A.well A'.1 A'.2 read
        exact ⟨B.1,.code ⟨B.2.1,B.2.2⟩⟩
      | request op arg =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,decl,found,output,request,rfl,rfl⟩ := ran
        have A := advanced.1 _ _ _ _ _ good hit
        have A' := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have B := ih.2 _ _ _ _ A.well A'.1 A'.2 read
        exact ⟨B.1,.code (request_bound decl B.2 request)⟩
      | _ => cases ran
    · intro t a b c good ledger known ran
      cases t with
      | code value =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        cases known with
        | code h => exact ⟨ledger,h⟩
      | closure ticket body cap =>
        simp only [materialize,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,i,run,new,k',result,closed⟩ := ran
        have W := opened_well a good
        have A := advanced.1 _ _ _ _ _ W run
        have B := advanced.2 _ _ _ _ A.well result
        cases known with
        | closure known =>
          have next : a.internal.next ≤ (newFormal a).2.internal.next := Nat.le_succ _
          have openEnv := env_push (.code (fresh_formal_is_in_scope a)) (environment_mono next known)
          have A' := ih.1 _ _ _ _ _ W (opening_preserves_ledger a ledger) openEnv run
          have B' := ih.2 _ _ _ _ A.well A'.1 A'.2 result
          exact formal_closing_scoped policy boundClose _ _ _ _ _ _ B'.2 B'.1 B.well closed

end Yulang.I146.C701.Fresh
