import Yulang.I146CompoundGuardWalkC702
import Yulang.I146GuardClosureOwnersC702

/-! The identical scope contract accommodates the compound action
without a second lexical rule. Nothing about the expression's final
type or the solution is assumed. -/
namespace Yulang.I146.C702.Guard.Compound

open CommonEffectRequestGeneration (Declarations)
open Yulang.I141.C675 (Resolved)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port)
open Yulang.I146.C698.Shared.Assembly.Ground (Code requestCode)
open Yulang.I146.C699.Local.Higher (Val Well Ext Prefix prefix_refl prefix_trans newFormal
  ext_refl ext_trans ext_discharge opened_well)
open Yulang.I146.C699.Local.GroundScope (CV code_mono code_pure exact_nil take_left take_right request_bound
  merged_bound joined_bound)
open Yulang.I146.C699.Local.Monomorphic.Run (mayInline)
open Yulang.I146.C699.Local.Seed.Covariant (Closer)
open Yulang.I146.C701.Fresh
open Yulang.I146.C701.Walk (CallPolicy Conserving)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C701.Joint (signed_call_keeps_prefix signed_call_stays_scoped)
open Yulang.I146.C700.Relocation (closingTrial)

def GuardKeeps (a : Action n) : Prop :=
  ∀ c st done, Well st.core → SoundLedger st → a c st = some done →
    Progress st done ∧ SoundLedger done

set_option maxHeartbeats 6000000 in
theorem parametric_guard_walk_preserves_owners (ds : Declarations Empty) (mode : Closer n)
    (contract : BoundCloser mode) (keeps : StillOwns mode) (call : CallPolicy n) (conserve : Conserving call)
    (scope : ScopedCall call) (act : Action n)
    (guardKeeps : GuardKeeps act) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a.core → SoundLedger a → Environment a.core.internal.next env →
      scanWith ds mode call act fuel env t a = some (v,b) →
        Progress a b ∧ SoundLedger b ∧ ValueBound b.core.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a.core → SoundLedger a → ValueBound a.core.internal.next t →
      materializeWith ds mode call act fuel t a = some (c,b) →
        Progress a b ∧ SoundLedger b ∧ CV b.core.internal.next c) := by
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
        simp only [scanWith,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨q,m,rfl,rfl⟩ := ran
        exact ⟨baseProgress (ext_refl _ good) rfl,ledger,scopedEnv q (List.mem_of_getElem? m)⟩
      | lit b =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨baseProgress (ext_refl _ good) rfl,ledger,.code (code_pure (exact_nil _))⟩
      | emptyRecord =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨baseProgress (ext_refl _ good) rfl,ledger,.code (code_pure (exact_nil _))⟩
      | lam body =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        exact ⟨baseProgress ⟨Nat.le_refl _,rfl,prefix_refl _,prefix_refl _,good⟩ rfl,ledger,.closure scopedEnv⟩
      | letE l r =>
        simp only [scanWith] at ran
        split at ran
        · cases ran
        · simp only [bind,Option.bind_eq_some_iff,Prod.exists] at ran
          obtain ⟨stored,i,first,last⟩ := ran
          have ⟨A,L,storedBound⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv first
          have old := environment_mono A.next scopedEnv
          cases stored with
          | code c =>
            obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
            exact ⟨progressTrans A B,ordered,bound⟩
          | closure id term cap =>
            cases attempt : materializeWith ds mode call act k (.closure id term cap) i with
            | none =>
              simp only [attempt] at last
              obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
              exact ⟨progressTrans A B,ordered,bound⟩
            | some returned =>
              obtain ⟨c,validated⟩ := returned
              have ⟨V,validatedLedger,_⟩ := ih.2 _ _ _ _ A.well L storedBound attempt
              by_cases accepted : preserveSpeculation i validated = true
              · simp only [attempt,accepted,ite_true] at last
                obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ V.well validatedLedger
                  (environment_mono V.next (env_push storedBound old)) last
                exact ⟨progressTrans (progressTrans A V) B,ordered,bound⟩
              · simp only [attempt,accepted] at last
                obtain ⟨B,ordered,bound⟩ := ih.1 _ _ _ _ _ A.well L (env_push storedBound old) last
                exact ⟨progressTrans A B,ordered,bound⟩
      | app f x =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have ⟨A,firstLedger,F⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv fr
        have ⟨B,secondLedger,X⟩ := ih.1 _ _ _ _ _ A.well firstLedger (environment_mono A.next scopedEnv) xr
        cases fn with
        | closure ticket body cap =>
          change (if mayInline body arg then
              (scanWith ds mode call act k (arg::cap) body j).bind
                (fun x => some (x.1,{x.2 with core := x.2.core.discharge ticket})) else none) = some (v,b) at last
          split at last
          · simp only [Option.bind_eq_some_iff,Prod.exists,Option.some.injEq,Prod.mk.injEq] at last
            obtain ⟨ret,done,used,rfl,rfl⟩ := last
            match F with
            | .closure captured =>
              have ⟨C,endLedger,bound⟩ := ih.1 _ _ _ _ _ B.well secondLedger
                (env_push X (environment_mono B.next captured)) used
              exact ⟨⟨ext_discharge (progressTrans (progressTrans A B) C).core ticket,
                (progressTrans (progressTrans A B) C).checks⟩,endLedger,bound⟩
          · cases last
        | code typed =>
          simp only [Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at last
          obtain ⟨argument,l,reified,result,m,added,rfl,rfl⟩ := last
          have ⟨C,readLedger,argBound⟩ := ih.2 _ _ _ _ B.well secondLedger X reified
          match F with
          | .code names =>
            have step := scope typed argument l.core m result (code_mono (Nat.le_trans B.next C.next) names)
              argBound readLedger.1 added
            have preserves := conserve _ _ _ _ _ C.well added
            have P : Progress l {l with core := m} := baseProgress preserves rfl
            exact ⟨progressTrans A (progressTrans B (progressTrans C P)),
              ⟨step.1,licensed_kept P.core rfl readLedger.2⟩,.code step.2⟩
      | pair left right =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,l,eb,cb,m,rb,rfl,rfl⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv ea
        have ⟨B,Lb,leftCode⟩ := ih.2 _ _ _ _ A.well La X ra
        have ⟨C,Lc,Y⟩ := ih.1 _ _ _ _ _ B.well Lb (environment_mono (Nat.le_trans A.next B.next) scopedEnv) eb
        have ⟨D,Ld,rightCode⟩ := ih.2 _ _ _ _ C.well Lc Y rb
        exact ⟨progressTrans A (progressTrans B (progressTrans C D)),Ld,
          .code (binary_code_bounds rfl (code_mono (Nat.le_trans C.next D.next) leftCode) rightCode)⟩
      | fst a =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := Y.1
          rw [cut] at two
          exact ⟨progressTrans A B,Ly,.code ⟨take_left two,Y.2⟩⟩
        · cases done
      | snd a =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨v,j,hit,c,l,read,done⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        split at done
        · rename_i p q cut
          obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj done.symm)
          have two := Y.1
          rw [cut] at two
          exact ⟨progressTrans A B,Ly,.code ⟨take_right two,Y.2⟩⟩
        · cases done
      | branch g l r =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨gv,i,eg,gc,j,rg,required,record,lv,k,el,lc,m,rl,rv,n,er,rc,done,rr,rfl,rfl⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv eg
        have ⟨B,Lb,G⟩ := ih.2 _ _ _ _ A.well La X rg
        have ⟨Q,Lq⟩ := guardKeeps _ _ _ B.well Lb record
        have AB := progressTrans (progressTrans A B) Q
        have ⟨C,Lc,U⟩ := ih.1 _ _ _ _ _ Q.well Lq (environment_mono AB.next scopedEnv) el
        have ⟨D,Ld,L⟩ := ih.2 _ _ _ _ C.well Lc U rl
        have CD := progressTrans C D
        have ⟨E,Le,V⟩ := ih.1 _ _ _ _ _ D.well Ld (environment_mono (progressTrans AB CD).next scopedEnv) er
        have ⟨F,Lf,R⟩ := ih.2 _ _ _ _ E.well Le V rr
        have EF := progressTrans E F
        have L' := code_mono EF.next L
        have G' := code_mono (progressTrans Q (progressTrans CD EF)).next G
        exact ⟨progressTrans AB (progressTrans CD EF),Lf,
          .code ⟨merged_bound L'.1 R.1,joined_bound G'.2 (joined_bound L'.2 R.2)⟩⟩
      | variant tag a =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        exact ⟨progressTrans A B,Ly,.code Y⟩
      | request op arg =>
        simp only [scanWith,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,decl,found,output,request,rfl,rfl⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        exact ⟨progressTrans A B,Ly,.code (request_bound decl Y request)⟩
      | _ => cases ran
    · intro t a b c good ledger known ran
      cases t with
      | code value =>
        obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj ran.symm)
        cases known with
        | code h => exact ⟨baseProgress (ext_refl _ good) rfl,ledger,h⟩
      | closure ticket body cap =>
        simp only [materializeWith,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,i,run,new,k',result,out,done,closed,rfl,rfl⟩ := ran
        have W := opened_well a.core good
        cases known with
        | closure known =>
          have more : a.core.internal.next ≤ (newFormal a.core).2.internal.next := Nat.le_succ _
          have openEnv := env_push (.code (fresh_formal_is_in_scope a.core)) (environment_mono more known)
          have ready : SoundLedger {a with core := (newFormal a.core).2} :=
            ⟨opening_preserves_ledger a.core ledger.1,licensed_open a ledger.2⟩
          have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ W ready openEnv run
          have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X result
          have P := progressTrans A B
          have ⟨coreP,endLedger,bound⟩ :=
            contract _ _ _ _ _ _ good ledger.1 P.core Ly.1 Y closed
          refine ⟨⟨coreP,P.checks⟩,⟨endLedger,?_⟩,bound⟩
          exact licensed_close _ _ _ _ _ mode keeps _ closed Ly.2


theorem actual_compound_scope (ds : Declarations Empty) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a.core → SoundLedger a → Environment a.core.internal.next env →
      scanWith ds closingTrial signedCall appendAll fuel env t a = some (v,b) →
        Progress a b ∧ SoundLedger b ∧ ValueBound b.core.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a.core → SoundLedger a → ValueBound a.core.internal.next t →
      materializeWith ds closingTrial signedCall appendAll fuel t a = some (c,b) →
        Progress a b ∧ SoundLedger b ∧ CV b.core.internal.next c) :=
  parametric_guard_walk_preserves_owners ds closingTrial relocation_closer_is_bounded
    (keeps_view_preserves_original_owners actual_closer_keeps_every_result_name)
    signedCall signed_call_keeps_prefix signed_call_stays_scoped appendAll
    compound_action_preserves_and_owns_its_ledger fuel

end Yulang.I146.C702.Guard.Compound
