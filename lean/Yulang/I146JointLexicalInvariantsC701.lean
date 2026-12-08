import Yulang.I146JointLexicalWalkC701

/-! The joint traversal keeps the same freshness, lexical ticket,
and older-prefix invariants. The two transition contracts are
independent; no successful source typing is an input hypothesis. -/
namespace Yulang.I146.C701.Joint

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code requestCode)
open Yulang.I146.C699.Local.Higher (State Val Well ClosePolicy Ext newFormal closeFormal
  onlyLocalProgress opened_well)
open Yulang.I146.C699.Local.GroundScope (CV code_mono code_pure exact_nil take_left take_right request_bound
  safe_mono merged_bound joined_bound)
open Yulang.I146.C699.Local.Higher (addCall add_call_extends ext_refl ext_trans ext_discharge prefix_refl)
open Yulang.I146.C699.Local.Monomorphic.Run (mayInline)
open Yulang.I146.C699.Local.Seed.Covariant (Closer)
open Yulang.I146.C701.Fresh
open Yulang.I146.C701.Walk (CallPolicy Conserving)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C700.Relocation (closingTrial)

set_option maxHeartbeats 6000000 in
theorem joint_walk_preserves_names_and_prefix (ds : Declarations Empty) (mode : Closer n)
    (contract : BoundCloser mode) (call : CallPolicy n) (conserve : Conserving call)
    (scope : ScopedCall call) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a → Ledger a → Environment a.internal.next env →
      scan ds mode call fuel env t a = some (v,b) →
        Ext a b ∧ Ledger b ∧ ValueBound b.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a → Ledger a → ValueBound a.internal.next t →
      materialize ds mode call fuel t a = some (c,b) →
        Ext a b ∧ Ledger b ∧ CV b.internal.next c) := by
  induction fuel with
  | zero =>
    constructor
    · intro _ _ _ _ _ _ _ _ no; cases no
    · intro _ _ _ _ _ _ _ no; cases no
  | succ k ih =>
    constructor
    · intro env t a b v good ledger scopedEnv ran
      cases t with
      | var j =>
        simp only [scan,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨q,m,rfl,rfl⟩ := ran
        exact ⟨ext_refl _ good,ledger,scopedEnv q (List.mem_of_getElem? m)⟩
      | lit b =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨ext_refl _ good,ledger,.code (code_pure (exact_nil _))⟩
      | emptyRecord =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨ext_refl _ good,ledger,.code (code_pure (exact_nil _))⟩
      | lam body =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨⟨Nat.le_refl _,rfl,prefix_refl _,prefix_refl _,good⟩,ledger,.closure scopedEnv⟩
      | letE l r =>
        simp only [scan] at ran
        split at ran
        · cases ran
        · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
          obtain ⟨stored,i,first,last⟩ := ran
          have ⟨A,L,storedBound⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv first
          have old := environment_mono A.next scopedEnv
          cases stored with
          | code c =>
            obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
            exact ⟨ext_trans A B,ordered,bound⟩
          | closure id term cap =>
            cases attempt : materialize ds mode call k (.closure id term cap) i with
            | none =>
              simp only [attempt] at last
              obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
              exact ⟨ext_trans A B,ordered,bound⟩
            | some returned =>
              obtain ⟨c,validated⟩ := returned
              have ⟨V,validatedLedger,_⟩ := ih.2 _ _ _ _ A.well L storedBound attempt
              by_cases accepted : onlyLocalProgress i validated = true
              · simp only [attempt,accepted,ite_true] at last
                obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ V.well validatedLedger
                  (environment_mono V.next (env_push storedBound old)) last
                exact ⟨ext_trans (ext_trans A V) B,ordered,bound⟩
              · simp only [attempt,accepted] at last
                obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
                exact ⟨ext_trans A B,ordered,bound⟩
      | app f x =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have ⟨A,firstLedger,F⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv fr
        have ⟨B,secondLedger,X⟩ := ih.1 _ _ _ _ _ A.well firstLedger (environment_mono A.next scopedEnv) xr
        cases fn with
        | closure ticket body cap =>
          change (if mayInline body arg then
              (scan ds mode call k (arg::cap) body j).bind
                (fun x => some (x.1,x.2.discharge ticket)) else none) = some (v,b) at last
          split at last
          · simp only [Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at last
            obtain ⟨ret,done,used,rfl,rfl⟩ := last
            match F with
            | .closure captured =>
              have ⟨C,endLedger,bound⟩ := ih.1 _ _ _ _ _ B.well secondLedger
                (env_push X (environment_mono B.next captured)) used
              exact ⟨ext_discharge (ext_trans (ext_trans A B) C) ticket,endLedger,bound⟩
          · cases last
        | code typed =>
          simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨argument,l,reified,result,m,added,rfl,rfl⟩ := last
          have ⟨C,readLedger,argBound⟩ := ih.2 _ _ _ _ B.well secondLedger X reified
          match F with
          | .code names =>
            have step := scope typed argument l m result (code_mono (Nat.le_trans B.next C.next) names)
              argBound readLedger added
            have preserves := conserve _ _ _ _ _ C.well added
            exact ⟨ext_trans A (ext_trans B (ext_trans C preserves)),step.1,.code step.2⟩
      | pair left right =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,l,eb,cb,m,rb,rfl,rfl⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv ea
        have ⟨B,Lb,leftCode⟩ := ih.2 _ _ _ _ A.well La X ra
        have ⟨C,Lc,Y⟩ := ih.1 _ _ _ _ _ B.well Lb (environment_mono (Nat.le_trans A.next B.next) scopedEnv) eb
        have ⟨D,Ld,rightCode⟩ := ih.2 _ _ _ _ C.well Lc Y rb
        exact ⟨ext_trans A (ext_trans B (ext_trans C D)),Ld,
          .code (binary_code_bounds rfl (code_mono (Nat.le_trans C.next D.next) leftCode) rightCode)⟩
      | fst a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := Y.1
          rw [cut] at two
          exact ⟨ext_trans A B,Ly,.code ⟨take_left two,Y.2⟩⟩
        · cases done
      | snd a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := Y.1
          rw [cut] at two
          exact ⟨ext_trans A B,Ly,.code ⟨take_right two,Y.2⟩⟩
        · cases done
      | branch g l r =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨gv,i,eg,gc,j,rg,rest⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv eg
        have ⟨B,Lb,G⟩ := ih.2 _ _ _ _ A.well La X rg
        have AB := ext_trans A B
        split at rest
        · cases rest
        · simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at rest
          obtain ⟨lv,k,el,lc,m,rl,rv,n,er,rc,done,rr,rfl,rfl⟩ := rest
          have ⟨C,Lc,U⟩ := ih.1 _ _ _ _ _ B.well Lb (environment_mono AB.next scopedEnv) el
          have ⟨D,Ld,L⟩ := ih.2 _ _ _ _ C.well Lc U rl
          have CD := ext_trans C D
          have ⟨E,Le,V⟩ := ih.1 _ _ _ _ _ D.well Ld (environment_mono (ext_trans AB CD).next scopedEnv) er
          have ⟨F,Lf,R⟩ := ih.2 _ _ _ _ E.well Le V rr
          have EF := ext_trans E F
          have L' := code_mono EF.next L
          have G' := code_mono (ext_trans CD EF).next G
          exact ⟨ext_trans AB (ext_trans CD EF),Lf,
            .code ⟨merged_bound L'.1 R.1,joined_bound G'.2 (joined_bound L'.2 R.2)⟩⟩
      | variant tag a =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        exact ⟨ext_trans A B,Ly,.code Y⟩
      | request op arg =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,decl,found,output,request,rfl,rfl⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        exact ⟨ext_trans A B,Ly,.code (request_bound decl Y request)⟩
      | _ => cases ran
    · intro t a b c good ledger known ran
      cases t with
      | code value =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        cases known with
        | code h => exact ⟨ext_refl _ good,ledger,h⟩
      | closure ticket body cap =>
        simp only [materialize,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,i,run,new,k',result,closed⟩ := ran
        have W := opened_well a good
        cases known with
        | closure known =>
          have next : a.internal.next ≤ (newFormal a).2.internal.next := Nat.le_succ _
          have openEnv := env_push (.code (fresh_formal_is_in_scope a)) (environment_mono next known)
          have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ W (opening_preserves_ledger a ledger) openEnv run
          have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X result
          exact contract _ _ _ _ _ _ good ledger (ext_trans A B) Ly Y closed

theorem signed_call_keeps_prefix : Conserving (signedCall (n := n)) := by
  intro f x a b value old ran
  unfold signedCall at ran
  split at ran
  · split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨Nat.le_succ _,rfl,⟨[_],rfl⟩,prefix_refl _,
        ⟨fun j m => Nat.lt_trans (old.1 j m) (Nat.lt_succ_self _),old.2⟩⟩
    · cases ran
  · exact add_call_extends _ _ _ _ _ old ran

theorem signed_call_stays_scoped : ScopedCall (signedCall (n := n)) := by
  intro f x a b value F X L ran
  unfold signedCall at ran
  split at ran
  · split at ran
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
      exact ⟨⟨root_step_ledger _ _ X L.1,fun q m => call_bound_mono (Nat.le_succ _) (L.2 q m)⟩,
        allocated_result_bound _ _ F⟩
    · cases ran
  · exact old_call_scope _ _ _ _ _ F X L ran

theorem actual_signed_relocation_keeps_older_prefix
    (ds : Declarations Empty) (fuel : Nat) (v : Val n s) (a b : State n) (c : Code n)
    (well : Well a) (names : Ledger a) (bound : ValueBound a.internal.next v)
    (ran : materialize ds closingTrial signedCall fuel v a = some (c,b)) :
    Ext a b ∧ Ledger b ∧ CV b.internal.next c :=
  (joint_walk_preserves_names_and_prefix ds closingTrial relocation_closer_is_bounded
    signedCall signed_call_keeps_prefix signed_call_stays_scoped fuel).2 v a b c well names bound ran

end Yulang.I146.C701.Joint
