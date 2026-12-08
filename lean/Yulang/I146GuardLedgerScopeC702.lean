import Yulang.I146GuardLedgerMeaningC702
import Yulang.I146JointLexicalInvariantsC701

/-! Every successful visit extends the actual core ledgers and the separately
owned Boolean checks. Rejected speculation retains neither its new names
nor its condition entries. Closing cannot destroy an outward result owner. -/
namespace Yulang.I146.C702.Guard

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

def Licensed (a : State n) : Prop :=
  ∀ i ∈ a.booleanSites, ownsSite a.core.internal i = true

def SoundLedger (a : State n) : Prop := Ledger a.core ∧ Licensed a

structure Progress (a b : State n) : Prop where
  core : Ext a.core b.core
  checks : Prefix a.booleanSites b.booleanSites

theorem Progress.next {a b : State n} (p : Progress a b) : a.core.internal.next ≤ b.core.internal.next := p.core.next
theorem Progress.well {a b : State n} (p : Progress a b) : Well b.core := p.core.well

theorem baseProgress {a b : State n} (p : Ext a.core b.core) (same : b.booleanSites = a.booleanSites) :
    Progress a b := ⟨p,same ▸ prefix_refl _⟩

theorem progressTrans {a b c : State n} (p : Progress a b) (q : Progress b c) : Progress a c :=
  ⟨ext_trans p.core q.core,prefix_trans p.checks q.checks⟩

theorem licensed_kept {a b : State n} (p : Ext a.core b.core) (same : b.booleanSites = a.booleanSites)
    (owned : Licensed a) : Licensed b := fun i hit => owned_sites_keep_ownership p i (owned i (same ▸ hit))

theorem licensed_open (a : State n) (owned : Licensed a) : Licensed {a with core := (newFormal a.core).2} := by
  intro i hit
  obtain ⟨here,active⟩ := (owns_iff_issued _ _).mp (owned i hit)
  exact (owns_iff_issued _ _).mpr ⟨Nat.lt_trans here (Nat.lt_succ_self _),active⟩

theorem record_scope (g : Code n) (a b : State n) (w : Well a.core) (l : SoundLedger a)
    (r : recordGuard g a = some b) : Progress a b ∧ SoundLedger b := by
  have same := record_keeps_the_actual_core r
  have coreP : Ext a.core b.core := by rw [same]; exact ext_refl _ w
  refine ⟨⟨coreP,record_preserves_existing_conditions r⟩,⟨by rw [same]; exact l.1,?_⟩⟩
  rcases only_branch_result_owners_can_extend_the_ledger r with keep | ⟨key,_,issued,new⟩
  · exact licensed_kept coreP keep l.2
  · intro i hit
    rw [new] at hit
    apply owned_sites_keep_ownership coreP
    rcases List.mem_append.mp hit with old | fresh
    · exact l.2 i old
    · obtain rfl := List.mem_singleton.mp fresh
      exact issued

def StillOwns (mode : Closer n) : Prop :=
  ∀ slot ticket (code out : Code n) middle final, mode slot ticket code middle = some (out,final) →
    ∀ i, ownsSite middle.internal i = true → ownsSite final.internal i = true

theorem licensed_close (middle : State n) (out code : Code n) (slot ticket : Nat)
    (mode : Closer n) (hold : StillOwns mode) (final : Yulang.I146.C699.Local.Higher.State n)
    (ran : mode slot ticket code middle.core = some (out,final)) (l : Licensed middle) :
    Licensed {middle with core := final} :=
  fun i hit => hold slot ticket code out middle.core final ran i (l i hit)

set_option maxHeartbeats 6000000 in
theorem guard_walk_preserves_owned_prefixes (ds : Declarations Empty) (mode : Closer n)
    (contract : BoundCloser mode) (keeps : StillOwns mode) (call : CallPolicy n) (conserve : Conserving call)
    (scope : ScopedCall call) (fuel : Nat) :
    (∀ (env : List (Val n s)) (t : Resolved s) (a b : State n) (v : Val n s),
      Well a.core → SoundLedger a → Environment a.core.internal.next env →
      scan ds mode call fuel env t a = some (v,b) →
        Progress a b ∧ SoundLedger b ∧ ValueBound b.core.internal.next v) ∧
    (∀ (t : Val n s) (a b : State n) (c : Code n),
      Well a.core → SoundLedger a → ValueBound a.core.internal.next t →
      materialize ds mode call fuel t a = some (c,b) →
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
        simp only [scan,bind,Option.bind_eq_some_iff,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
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
            exact ⟨progressTrans A B,ordered,bound⟩
          | closure id term cap =>
            cases attempt : materialize ds mode call k (.closure id term cap) i with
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
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨fn,i,fr,arg,j,xr,last⟩ := ran
        have ⟨A,firstLedger,F⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv fr
        have ⟨B,secondLedger,X⟩ := ih.1 _ _ _ _ _ A.well firstLedger (environment_mono A.next scopedEnv) xr
        cases fn with
        | closure ticket body cap =>
          change (if mayInline body arg then
              (scan ds mode call k (arg::cap) body j).bind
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
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists] at ran
        obtain ⟨va,i,ea,ca,j,ra,vb,l,eb,cb,m,rb,rfl,rfl⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv ea
        have ⟨B,Lb,leftCode⟩ := ih.2 _ _ _ _ A.well La X ra
        have ⟨C,Lc,Y⟩ := ih.1 _ _ _ _ _ B.well Lb (environment_mono (Nat.le_trans A.next B.next) scopedEnv) eb
        have ⟨D,Ld,rightCode⟩ := ih.2 _ _ _ _ C.well Lc Y rb
        exact ⟨progressTrans A (progressTrans B (progressTrans C D)),Ld,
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
          exact ⟨progressTrans A B,Ly,.code ⟨take_left two,Y.2⟩⟩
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
          exact ⟨progressTrans A B,Ly,.code ⟨take_right two,Y.2⟩⟩
        · cases done
      | branch g l r =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨gv,i,eg,gc,j,rg,required,record,lv,k,el,lc,m,rl,rv,n,er,rc,done,rr,rfl,rfl⟩ := ran
        have ⟨A,La,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv eg
        have ⟨B,Lb,G⟩ := ih.2 _ _ _ _ A.well La X rg
        have ⟨Q,Lq⟩ := record_scope _ _ _ B.well Lb record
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
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
        obtain ⟨v,j,hit,c,l,read,rfl,rfl⟩ := ran
        have ⟨A,Lx,X⟩ := ih.1 _ _ _ _ _ good ledger scopedEnv hit
        have ⟨B,Ly,Y⟩ := ih.2 _ _ _ _ A.well Lx X read
        exact ⟨progressTrans A B,Ly,.code Y⟩
      | request op arg =>
        simp only [scan,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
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
        simp only [materialize,bind,Option.bind_eq_some_iff,Prod.exists,Option.pure_def,Option.some.injEq,Prod.mk.injEq] at ran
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


end Yulang.I146.C702.Guard
