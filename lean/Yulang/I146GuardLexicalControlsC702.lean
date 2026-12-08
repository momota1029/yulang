import Yulang.I146GuardLedgerActualC702
import Yulang.I146GuardClosureOwnersC702

/-! Mixed ordinary lexical controls. A Boolean constraint in a saved
closure must survive the real materialization but not the merely
speculative pass. Projection constrains the selected call, not every
call contributing to that guard computation's immediate row. -/
namespace Yulang.I146.C702.Guard.Mixed

set_option maxHeartbeats 600000

open Inference (Base)
open Core.PresenceGeneration (Comp)
open CommonEffectRequestGeneration (Computation)
open CommonEffectRecursiveSource (Typing Binding)
open Yulang.I141.C675 (Resolved)
open Yulang.I142.C677 (Input Declarative)
open Yulang.I144.C690.Fragment (Program)
open Yulang.I144.C690.EntryPoint (original)
open Yulang.I144.C690.Rejection (deferred_models)
open Yulang.I146.C698.Shared
open Yulang.I146.C698.Shared.Assembly (Call Port base)
open Yulang.I146.C699.Local.Higher (Val)
open Yulang.I146.C699.Local.ScalarLambda (binder)
open Yulang.I146.C700.Certified
open Yulang.I146.C700.Relocation (closingTrial)
open Yulang.I146.C701.Signed.Higher (signedCall knownSlices)
open Yulang.I143.C679.LetEta (comp_refl pure)
open Yulang.CommonEffectUniversalArms (union_le_iff)
open Yulang.Common (rowEmpty subtype_refl)

def closureBody (tag : Base) : Resolved s :=
  .branch (.app (.var 1) (.lit tag)) (.var 0) (.var 0)

def captured (tag : Base) : Input 1 :=
  ⟨[],[],.lam (.letE (.lam (closureBody tag)) (.app (.var 1) (.var 0)))⟩

def direct (tag : Base) : Input 1 :=
  ⟨[],[],.lam (.app (.var 0) (.lam (closureBody tag)))⟩

def rootedStart : State n := ⟨⟨base,1,[],[0],[]⟩,[]⟩

def trialClosure (tag : Base) : Val n 1 := .closure 0 (closureBody tag) [.code (.var binder)]

theorem actual_speculation_gets_a_new_condition_but_must_roll_back (tag : Base) :
    ∃ code, ∃ mid, materialize (n := n) [] closingTrial signedCall 9 (trialClosure tag) rootedStart =
      some (code,mid) ∧
      mid.booleanSites = [1] ∧ mid.core.internal.calls.map Call.site = [1] ∧
      preserveSpeculation rootedStart mid = false ∧ mid.core.pending = [] :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl⟩

theorem actual_let_adds_the_guard_once_at_its_real_use (tag : Base) :
    ∃ code, ∃ st, traverse (n := n) closingTrial signedCall (captured tag) = some (code,st) ∧
      st.booleanSites = [1] ∧ st.core.internal.calls.map Call.site = [1,2] ∧
      st.core.internal.next = 3 ∧ st.core.pending = [] ∧ st.core.localDemands = [] :=
  ⟨_,_,rfl,rfl,rfl,rfl,rfl,rfl⟩

def projected (b c : Base) : Input 1 := ⟨[],[],.lam (.app (.var 0)
  (.branch (.fst (.pair (.app (.var 0) (.lit b)) (.app (.var 0) (.lit c)))) (.var 0) (.var 0)))⟩

end Yulang.I146.C702.Guard.Mixed
