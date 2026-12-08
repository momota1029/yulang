import Yulang.I146GuardChainModelC702

/-! An inductive equation for the ordinary traversal: an arbitrary
finite chain of branches, not a shape-specific second implementation.
The normal form states the exact order, disjoint owners, and result. -/
namespace Yulang.I146.C702.Guard.Chain

open CommonEffectRequestGeneration (Declarations)
open Inference (Base)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Port Call Draft base)
open Yulang.I146.C698.Shared.Assembly.Higher (termSize)
open Yulang.I146.C698.Shared.Assembly.Ground (Code joined merged)
open Yulang.I146.C699.Local.Higher (Val allocate)
open Yulang.I146.C699.Local.Seed.Covariant (Closer)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C700.SelfDemand (sealedRoot)
open Yulang.I146.C701.Signed (permittedValue)
open Yulang.I146.C701.Signed.Higher (signedCall)
open Yulang.I146.C701.TreeModel (callCode)

def checks (j : Nat) : List Base → List Nat
  | [] => []
  | _::bs => j :: checks (j+1) bs

def issued (j : Nat) : List Base → List (Call n)
  | [] => []
  | b::bs => ⟨.pure (.base b),j⟩ :: issued (j+1) bs

def returnedArg (j : Nat) : List Base → Code n
  | [] => .var binder
  | _::bs =>
    ⟨.var binder,joined (callCode (n := n) j).row
      (joined (.var binder) (returnedArg (j+1) bs).row)⟩

theorem argument_has_root_value (j : Nat) (tags : List Base) :
    (returnedArg (n := n) j tags).ty = .var binder := by cases tags <;> rfl

def argumentState (st : State n) (tags : List Base) : State n :=
  let k := st.core.internal.next
  let new := {st.core.internal with
    next := k + tags.length
    calls := st.core.internal.calls ++ issued k tags}
  ⟨{st.core with internal := new}, st.booleanSites ++ checks k tags⟩

def afterIssue (b : Base) (st : State n) : State n := argumentState st [b]

theorem extend_chain (b : Base) (bs : List Base) (st : State n) :
    argumentState (afterIssue b st) bs = argumentState st (b::bs) := by
  rcases st with ⟨⟨⟨k,cs,p⟩,ss,active,pending,localDemands⟩,checked⟩
  simp [afterIssue,argumentState,issued,checks,List.append_assoc,
    Nat.add_comm,Nat.add_left_comm]

theorem materialize_code (ds : Declarations Empty) (mode : Closer n) (k : Nat) (c : Code n) (st : State n) :
    materialize ds mode signedCall (s := s) (k+1) (.code c) st = some (c,st) := rfl

theorem root_call_literal (ds : Declarations Empty) (mode : Closer n) (k : Nat) (tag : Base)
    (env : List (Val n s)) (st : State n) :
    let issuedState := afterIssue tag st
    scan ds mode signedCall (k+2) (.code (.var binder)::env) (.app (.var 0) (.lit tag)) st =
      some (.code (callCode st.core.internal.next),{issuedState with booleanSites := st.booleanSites}) := rfl

theorem record_after_issuing (b : Base) (st : State n) :
    recordGuard (callCode st.core.internal.next) {afterIssue b st with booleanSites := st.booleanSites} =
      some (afterIssue b st) := by
  unfold recordGuard
  change (if ownsSite (afterIssue b st).core.internal st.core.internal.next then _ else _) = _
  have found : ownsSite (afterIssue b st).core.internal st.core.internal.next = true := by
    apply (owns_iff_issued _ _).mpr
    exact ⟨Nat.lt_succ_self _,⟨.pure (.base b),st.core.internal.next⟩,
      List.mem_append_right _ List.mem_cons_self,rfl⟩
  rw [found]
  rfl

set_option maxHeartbeats 2500000 in
theorem chain_scan_uses_the_contiguous_slots (ds : Declarations Empty) (mode : Closer n)
    (f : Nat) (bs : List Base) (env : List (Val n s)) (st : State n) (room : bs.length + 3 ≤ f) :
    scan ds mode signedCall f (.code (.var binder)::env) (expression bs) st =
      some (.code (returnedArg st.core.internal.next bs),argumentState st bs) := by
  induction bs generalizing st f with
  | nil =>
    cases f with
    | zero => omega
    | succ k =>
      change some ((Val.code (.var binder) : Val n s),st) =
         some (Val.code (.var binder),argumentState st [])
      simp [argumentState,checks,issued]
  | cons b bs ih =>
    have available : 3 ≤ f := by omega
    obtain ⟨j,rfl⟩ : ∃ j, f = j+3 := ⟨f-3,by omega⟩
    have recRoom : bs.length+3 ≤ j+2 := by simp only [List.length_cons] at room; omega
    rw [expression,scan]
    simp only [bind,root_call_literal,Option.bind_some,materialize_code,record_after_issuing]
    rw [show scan ds mode signedCall (j+2) (.code (.var binder)::env) (.var 0) (afterIssue b st) =
        some (.code (.var binder),afterIssue b st) from rfl]
    simp only [Option.bind_some,materialize_code,ih (j+2) _ recRoom,Option.pure_def,extend_chain]
    rw [argument_has_root_value]
    rfl

def allCalls (bs : List Base) : List (Call n) :=
  issued 0 bs ++ [⟨returnedArg 0 bs,bs.length⟩]

def rawCode (bs : List Base) : Code n := sealedRoot (allCalls bs) (callCode bs.length)
def compiledCode (bs : List Base) : Code n := (rawCode bs).subst (substitution (checks 0 bs))

theorem checks_are_issued (bs : List Base) (j i : Nat) (hit : i ∈ checks j bs) :
    (∃ q ∈ (issued j bs : List (Call n)), q.site = i) ∧ i < j + bs.length := by
  induction bs generalizing j with
  | nil => cases hit
  | cons b bs ih =>
    rcases List.mem_cons.mp hit with rfl|m
    · exact ⟨⟨_,List.mem_cons_self,rfl⟩,by simp only [List.length_cons]; omega⟩
    · obtain ⟨⟨q,seen,eq⟩,bound⟩ := ih _ m
      exact ⟨⟨q,List.mem_cons_of_mem _ seen,eq⟩,by simp only [List.length_cons]; omega⟩

theorem all_chain_arguments_pass_the_polarity_check (bs : List Base) (q : Call n)
    (hit : q ∈ allCalls bs) : permittedValue true q.input.ty = true := by
  have first (bs : List Base) (j : Nat) (q : Call n) (m : q ∈ issued j bs) :
      permittedValue true q.input.ty = true := by
    induction bs generalizing j with
    | nil => cases m
    | cons b bs ih =>
      rcases List.mem_cons.mp m with rfl|seen
      · rfl
      · exact ih _ seen
  rcases List.mem_append.mp hit with first' | last
  · exact first _ _ _ first'
  · obtain rfl := List.mem_singleton.mp last
    change permittedValue true (returnedArg (n := n) 0 bs).ty = true
    rw [argument_has_root_value]
    rfl

theorem sufficient_chain_budget (bs : List Base) :
    bs.length + 3 ≤ termSize (expression (s := s) bs) * 4 + 2 := by
  induction bs with
  | nil => exact Nat.le_add_right 3 3
  | cons b bs ih =>
    simp only [List.length_cons,expression,termSize]
    omega

theorem actual_traversal_of_any_chain (s : Nat) (bs : List Base) :
    traverse (n := n) closingTrial signedCall (source s bs) =
      some (callCode bs.length,
        ⟨⟨⟨bs.length+1,allCalls bs,[]⟩,0,[],[],[]⟩,checks 0 bs⟩) := by
  unfold traverse source
  let F := termSize ((.app (.var 0) (expression bs)) : Resolved s) * 4
  have enough : bs.length+3 ≤ F+3 := by
    have part := sufficient_chain_budget (s := s) bs
    dsimp only [F,termSize]
    omega
  change (do
    let (v,st) ← scan (n := n) (s := s) [] closingTrial signedCall (F+4) [.code (.var binder)]
      (.app (.var 0) (expression bs)) ⟨⟨base,0,[],[],[]⟩,[]⟩
    let (c,done) ← materialize [] closingTrial signedCall (F+4) v st
    if done.core.pending.isEmpty && done.core.localDemands.isEmpty && done.core.active.isEmpty then
      some (c,done) else none) = _
  rw [show F+4 = (F+3)+1 from rfl,scan]
  simp only [bind]
  rw [show scan (n := n) (s := s) [] closingTrial signedCall (F+3) [.code (.var binder)] (.var 0) ⟨⟨base,0,[],[],[]⟩,[]⟩ =
     some (.code (.var binder),⟨⟨base,0,[],[],[]⟩,[]⟩) from rfl,Option.bind_some]
  rw [chain_scan_uses_the_contiguous_slots [] closingTrial _ _ [] _
    enough]
  simp only [Option.bind_some,materialize_code,Option.pure_def,argumentState,base,
    Nat.zero_add,List.nil_append]
  unfold signedCall
  rw [argument_has_root_value]
  rfl

theorem actual_draft_of_any_chain (s : Nat) (bs : List Base) :
    draft (n := n) (source s bs) = some ⟨[],compiledCode bs⟩ := by
  have licensed : (checks 0 bs).all (ownsSite (⟨bs.length+1,allCalls bs,[]⟩ :
      Yulang.I146.C698.Shared.Assembly.Build n)) = true := by
    apply List.all_eq_true.mpr
    intro i hit
    obtain ⟨⟨q,fromGuard,name⟩,bound⟩ := checks_are_issued (n := n) bs 0 i hit
    apply (owns_iff_issued _ _).mpr
    exact ⟨by simp only [Nat.zero_add] at bound; exact Nat.lt_trans bound (Nat.lt_succ_self _),
      q,List.mem_append_left _ fromGuard,name⟩
  have noEmpty : (allCalls bs : List (Call n)).isEmpty = false := by
    unfold allCalls
    cases (issued (n := n) 0 bs) <;> rfl
  have all : (allCalls bs : List (Call n)).all (fun q => permittedValue true q.input.ty) = true :=
    List.all_eq_true.mpr (all_chain_arguments_pass_the_polarity_check bs)
  simp only [draft,actual_traversal_of_any_chain,bind,Option.bind_some,sealDraft,
    noEmpty,all,licensed,Bool.not_false,Bool.and_self,ite_true]
  rfl

end Yulang.I146.C702.Guard.Chain
