import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Occurrence656
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134RowProvenance659
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalValue654
import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Models653

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

def ordinaryInput (v : FinalView655) : Option InputRead :=
  match v.ruling with
  | .prior p => match p.retained.priority with
    | .role r => match r.result.judgment with
      | .elected x => some x.inputs.source
      | .staticRejected _ => none
    | .upper _ => none
  | .delayed _ => none

theorem ordinary_input_is_original659 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (w : FinalViewWritten655 files q v) {p : InputRead}
    (read : ordinaryInput v = some p) : SourceIngress files q p := by
  cases rule : v.ruling with
  | delayed _ => simp [ordinaryInput,rule] at read
  | prior r =>
    have hw := w.1
    rw [rule] at hw
    have ret : AttestedPriorityWritten655 files q r := hw
    obtain ⟨f,orig,written,_⟩ := ret.1
    cases shape : r.retained.priority with
    | upper _ => simp [ordinaryInput,rule,shape] at read
    | role roleView =>
      rw [shape] at written
      have ob : OriginalObservationWritten files q roleView := written.2
      cases judge : roleView.result.judgment with
      | staticRejected _ => simp [ordinaryInput,rule,shape,judge] at read
      | elected e =>
        have typed := ob.1
        unfold OriginalResultWritten at typed
        rw [judge] at typed
        have auth : TypedElectionWritten files q e := typed.1
        have eq : e.inputs.source = p := by
          simpa [ordinaryInput,rule,shape,judge] using read
        rw [← eq]
        exact auth.2.2.1.1

theorem independent_graph_is_unique659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (orig : SourceIngress files q p) (g : SharedGraph) :
    GraphWritten files q g ↔ g = makeGraph p := by
  rw [← make_graph_exact659]
  have r := (source_ingress_exact _ _ _).mpr orig
  simp [runGraph,r,eq_comm]

structure JointReport where
  decision : FinalView655
  rows : Option SharedGraph
  deriving DecidableEq, Repr

def runJoint (files : List OriginalFile) (q : OriginalOccurrence) : Option JointReport :=
  (runFinalView655 files q).map (fun v => ⟨v,(ordinaryInput v).map makeGraph⟩)

def RowExtensionWritten (files : List OriginalFile) (q : OriginalOccurrence)
    (v : FinalView655) (g : Option SharedGraph) : Prop :=
  match ordinaryInput v with
  | none => g = none
  | some _ => ∃ p, g = some p ∧ GraphWritten files q p

def JointWritten (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) : Prop :=
  FinalViewWritten655 files q jr.decision ∧ RowExtensionWritten files q jr.decision jr.rows

/-- A row report is required for all actually observed ordinary elections,
even no match or ambiguity. Diagnostics and other previously supported
paths preserve the entire old result without an invented row report. -/
theorem joint_report_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) :
    runJoint files q = some jr ↔ JointWritten files q jr := by
  cases jr with
  | mk v rows =>
    constructor
    · intro h
      obtain ⟨t,found,equ⟩ := Option.map_eq_some_iff.mp h
      cases equ
      have vw := (final_view_exact655 _ _ _).mp found
      refine ⟨vw,?_⟩
      cases inp : ordinaryInput v with
      | none => simp [RowExtensionWritten,inp]
      | some p =>
        have scope := ordinary_input_is_original659 vw inp
        simp only [RowExtensionWritten,inp,Option.map_some]
        exact ⟨makeGraph p,rfl,(independent_graph_is_unique659 scope _).mpr rfl⟩
    · rintro ⟨vw,extra⟩
      have old := (final_view_exact655 _ _ _).mpr vw
      have there : rows = (ordinaryInput v).map makeGraph := by
        cases inp : ordinaryInput v with
        | none => simpa [RowExtensionWritten,inp] using extra
        | some p =>
          have scope := ordinary_input_is_original659 vw inp
          have : ∃ g, rows = some g ∧ GraphWritten files q g := by
            simpa [RowExtensionWritten,inp] using extra
          obtain ⟨g,rr,ok⟩ := this
          exact rr.trans (congrArg some ((independent_graph_is_unique659 scope _).mp ok))
      simp [runJoint,old,there]

theorem joint_preserves_previous659 (files : List OriginalFile) (q : OriginalOccurrence) :
    (runJoint files q).map JointReport.decision = runFinalView655 files q := by
  cases h : runFinalView655 files q <;> simp [runJoint,h]

def checkJoint (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) : Bool :=
  decide (runJoint files q = some jr)

theorem checked_joint_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (jr : JointReport) :
    checkJoint files q jr = true ↔ JointWritten files q jr := by
  simp only [checkJoint,decide_eq_true_eq,joint_report_exact659]

#print axioms ordinary_input_is_original659
#print axioms independent_graph_is_unique659
#print axioms joint_report_exact659
#print axioms joint_preserves_previous659
#print axioms checked_joint_exact659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C655

namespace C659

def readyOn (v : FinalView655) : Option (ScopedTypedWhere654 × ReadyWhereDict654) := do
  let .prior p := v.ruling | none
  let .role o := p.retained.priority | none
  let .elected j := o.result.judgment | none
  let d ← o.result.ready
  return (j,d)

theorem same_original_ready659 {files : List OriginalFile} {q : OriginalOccurrence}
    {v : FinalView655} (w : FinalViewWritten655 files q v)
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654} (ready : readyOn v = some (p,d)) :
    (∃ t, OriginalObservationWritten files q ⟨⟨.elected p,some d⟩,t⟩) ∧
    ordinaryInput v = some p.inputs.source := by
  cases rule : v.ruling with
  | delayed e => simp [readyOn,rule] at ready
  | prior r =>
    have hw := w.1
    rw [rule] at hw
    have ret : AttestedPriorityWritten655 files q r := hw
    obtain ⟨f,front,claim,_⟩ := ret.1
    cases shape : r.retained.priority with
    | upper a => simp [readyOn,rule,shape] at ready
    | role o =>
      rw [shape] at claim
      have ob : OriginalObservationWritten files q o := claim.2
      cases judge : o.result.judgment with
      | staticRejected diag => simp [readyOn,rule,shape,judge] at ready
      | elected x =>
        cases existsReady : o.result.ready with
        | none => simp [readyOn,rule,shape,judge,existsReady] at ready
        | some y =>
          have eq : x = p ∧ y = d := by simpa [readyOn,rule,shape,judge,existsReady] using ready
          obtain ⟨rfl,rfl⟩ := eq
          refine ⟨⟨o.release,?_⟩,by simp [ordinaryInput,rule,shape,judge]⟩
          have same : o = ⟨⟨.elected x,some y⟩,o.release⟩ := by
            cases o with
            | mk r tokens =>
              cases r
              cases judge
              cases existsReady
              rfl
          exact same ▸ ob

def readyLocalRow : ReadyWhereDict654 → Receipt
  | .string s => s.row
  | .nominal s => s.row

theorem ready_wire_selection_and_old_row659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : ScopedTypedWhere654} {d : ReadyWhereDict654} (w : ReadyDictionaryWritten files q p d) :
    d.selected ∈ p.inputs.rows ∧ (readyLocalRow d) = makeReceipt p.inputs.source.argument d.selected.head := by
  cases d with
  | string s =>
    obtain ⟨h,_,_,visible,_,_,_,row,_⟩ := w
    have yes : s.selected ∈ visibleForHead p.inputs h := by simp [visible]
    exact ⟨(List.mem_filter.mp yes).1,row⟩
  | nominal s =>
    obtain ⟨h,_,_,visible,_,_,_,row,_⟩ := w
    have yes : s.selected ∈ visibleForHead p.inputs h := by simp [visible]
    exact ⟨(List.mem_filter.mp yes).1,row⟩

/-- A genuine ready ordinary dictionary remains precisely the old
value wire, while its selected head is matched to a physical receipt in
the shared row graph. The two solver problems are not conflated. -/
theorem verified_ready_wire_and_physical_receipt659 {files : List OriginalFile} {q : OriginalOccurrence}
    {jr : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q jr = true) (ready : readyOn jr.decision = some (p,d)) :
    ∃ g c t, jr.rows = some g ∧ c ∈ g.receipts ∧
      ReceiptWritten p.inputs.source.argument d.selected.head c ∧
      c.edges.map Edge.constraint = (readyLocalRow d).edges.map Edge.constraint ∧
      g.flows = d.rowProblem ∧ OriginalValuePairWritten files p d ∧
      OriginalObservationWritten files q ⟨⟨.elected p,some d⟩,t⟩ := by
  obtain ⟨old,rows⟩ := (checked_joint_exact659 _ _ _).mp checked
  obtain ⟨⟨tokens,ob⟩,inp⟩ := same_original_ready659 old ready
  have typed : TypedElectionWritten files q p := ob.1.1
  have dr : ReadyDictionaryWritten files q p d := ob.1.2
  have ingress := typed.2.2.1.1
  have order : p.inputs.rows.map (·.head) = p.inputs.source.loaded := typed.2.2.1.2.1
  obtain ⟨membership,oldRow⟩ := ready_wire_selection_and_old_row659 dr
  have head : d.selected.head ∈ p.inputs.source.loaded := order ▸ List.mem_map.mpr ⟨d.selected,membership,rfl⟩
  have extra : ∃ g, jr.rows = some g ∧ GraphWritten files q g := by
    simpa [RowExtensionWritten,inp] using rows
  obtain ⟨g,chosen,wg⟩ := extra
  have read := (independent_graph_is_unique659 ingress g).mp wg
  subst g
  have pair := original_ready_value_pair dr
  refine ⟨makeGraph p.inputs.source,physicalReceipt p.inputs.source.argument d.selected.head,tokens,chosen,?_,?_,?_,?_,pair,ob⟩
  · exact List.mem_map.mpr ⟨d.selected.head,head,rfl⟩
  · exact (physical_receipt_exact659 _ _ _).mp rfl
  · rw [oldRow]
    exact physical_constraints_unchanged659 _ _
  · exact (shared_graph_preserves_order659 p.inputs.source).trans pair.2.2.2.2.2.symm

#print axioms same_original_ready659
#print axioms verified_ready_wire_and_physical_receipt659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

def seedKey (p : InputRead) : RowKey := .seed p.argument.callbackSite
def sourceKey (p : InputRead) : RowKey := .copiedSource p.argument.constructorSite
def argumentKey (p : InputRead) : RowKey := .argument p.argument.argumentSite

def rosterKeys (p : InputRead) : List RowKey :=
  [seedKey p,sourceKey p,argumentKey p] ++
    p.loaded.flatMap (fun h => [RowKey.head h.headerSite,RowKey.binder h.binderSite])

/-- All vertices not named by the source can be given the empty row.
The authored effect seed is fixed; the least extension of a *specified*
actual row assigns that row to every other named vertex. This does not
select a candidate or use an implementation to choose the actual row. -/
def leastExtension (p : InputRead) (actual : RowSet) (k : RowKey) : RowSet :=
  if k = seedKey p then p.argument.body.seed
  else if k ∈ rosterKeys p then actual else fun _ => False

theorem row_pointwise_of_key_mem659 (p : InputRead) (actual : RowSet) (k : RowKey)
    (member : k ∈ rosterKeys p) (notSeed : k ≠ seedKey p) :
    leastExtension p actual k = actual := by
  simp [leastExtension,member,notSeed]

theorem least_source_eq (p : InputRead) (actual : RowSet) :
    leastExtension p actual (sourceKey p) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (by simp [rosterKeys]) (by simp [sourceKey,seedKey])

theorem least_argument_eq (p : InputRead) (actual : RowSet) :
    leastExtension p actual (argumentKey p) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (by simp [rosterKeys]) (by simp [argumentKey,seedKey])

theorem least_head_eq (p : InputRead) (actual : RowSet) (h : HeadRead) (m : h ∈ p.loaded) :
    leastExtension p actual (.head h.headerSite) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,m,by simp⟩)) (by simp [seedKey])

theorem least_binder_eq (p : InputRead) (actual : RowSet) (h : HeadRead) (m : h ∈ p.loaded) :
    leastExtension p actual (.binder h.binderSite) = actual :=
  row_pointwise_of_key_mem659 _ _ _ (List.mem_append_right _ (List.mem_flatMap.mpr
    ⟨h,m,by simp⟩)) (by simp [seedKey])

theorem least_extension_is_source_model659 (p : InputRead) (actual : RowSet)
    (lower : subRow p.argument.body.seed actual) :
    SourceRosterRows p (leastExtension p actual) := by
  refine ⟨⟨by simp [leastExtension,seedKey],?_,?_⟩,?_⟩
  · change subRow p.argument.body.seed (leastExtension p actual (sourceKey p))
    rw [least_source_eq]
    exact lower
  · change leastExtension p actual (argumentKey p) = leastExtension p actual (sourceKey p)
    rw [least_argument_eq,least_source_eq]
  · intro h m
    change leastExtension p actual (.head h.headerSite) = leastExtension p actual (.binder h.binderSite) ∧
      subRow (leastExtension p actual (argumentKey p)) (leastExtension p actual (.head h.headerSite))
    rw [least_head_eq _ _ _ m,least_binder_eq _ _ _ m,least_argument_eq]
    exact ⟨rfl,fun _ e => e⟩

theorem least_extension_is_least659 (p : InputRead) (actual : RowSet) (r : GlobalRows)
    (model : SourceRosterRows p r) (fixed : r (argumentKey p) = actual) :
    ∀ k, subRow (leastExtension p actual k) (r k) := by
  intro k
  obtain ⟨⟨seed,_,sameSource⟩,byHead⟩ := model
  by_cases sk : k = seedKey p
  · subst k
    have eq : r (seedKey p) = p.argument.body.seed := seed
    rw [show leastExtension p actual (seedKey p) = p.argument.body.seed by simp [leastExtension],eq]
    exact fun _ h => h
  · by_cases member : k ∈ rosterKeys p
    · rw [row_pointwise_of_key_mem659 _ _ _ member sk]
      rcases List.mem_append.mp member with front | heads
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at front
        rcases front with e|e|e
        · exact False.elim (sk e)
        · subst k
          change subRow actual (r (.copiedSource p.argument.constructorSite))
          rw [← sameSource]
          exact fun f h => fixed.symm ▸ h
        · subst k
          exact fun f h => fixed.symm ▸ h
      · obtain ⟨j,m,which⟩ := List.mem_flatMap.mp heads
        simp only [List.mem_cons,List.not_mem_nil,or_false] at which
        have above := byHead j m
        rcases which with e|e
        · subst k
          exact fun f h => above.2 f (fixed.symm ▸ h)
        · subst k
          exact fun f h => above.1 ▸ (above.2 f (fixed.symm ▸ h))
    · simp [leastExtension,sk,member,subRow]

/-- The checked graph characterizes the complete range of possible actual
rows. Among all solutions for any specified permissible actual row,
there is a pointwise least one. -/
theorem checked_graph_has_least_extension659 {files : List OriginalFile}
    {q : OriginalOccurrence} {g : SharedGraph} (checked : checkGraph files q g = true) :
    ∃ p, SourceIngress files q p ∧
      ∀ actual, subRow p.argument.body.seed actual →
        (leastExtension p actual) (seedKey p) = p.argument.body.seed ∧
        (leastExtension p actual) (argumentKey p) = actual ∧
        GlobalModel g.flows (leastExtension p actual) ∧
        ∀ r, r (seedKey p) = p.argument.body.seed → r (argumentKey p) = actual →
          GlobalModel g.flows r → ∀ k, subRow (leastExtension p actual k) (r k) := by
  obtain ⟨p,source,_,models⟩ := checked_graph_original_all_models659 checked
  refine ⟨p,source,?_⟩
  intro actual lower
  have mod := (models _).mp (least_extension_is_source_model659 p actual lower)
  exact ⟨mod.1,least_argument_eq p actual,mod.2,fun r seed arg edges =>
    least_extension_is_least659 p actual r ((models r).mpr ⟨seed,edges⟩) arg⟩

#print axioms least_extension_is_source_model659
#print axioms least_extension_is_least659
#print axioms checked_graph_has_least_extension659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

def raiseOne (h : HeadRead) (base : RowSet) (f : String) (k : HeadRead) : RowSet :=
  if k = h then (fun x => base x ∨ x = f) else base

def independentHead (p : InputRead) (h : HeadRead) : Prop :=
  ∀ k ∈ p.loaded, k ≠ h →
    k.headerSite ≠ h.headerSite ∧ k.binderSite ≠ h.binderSite

theorem single_raised_head_fits659 (p : InputRead) (h : HeadRead)
    (r : RowSet) (f : String) (seed : subRow p.argument.body.seed r)
    (independent : independentHead p h) :
    FitsOriginalRows p r (raiseOne h r f) := by
  refine ⟨seed,?_,?_⟩
  · intro j _ effect q
    by_cases choose : j = h
    · rw [raiseOne,ite_eq_left choose]
      exact Or.inl q
    · rw [raiseOne,ite_eq_right choose]
      exact q
  · intro j jm k km aliases
    by_cases left : j = h
    · subst j
      have right : k = h := by
        by_cases same : k = h
        · exact same
        · have d := independent k km same
          rcases aliases with a|b
          · exact False.elim (d.1 a.symm)
          · exact False.elim (d.2 b.symm)
      subst k
      rfl
    · by_cases right : k = h
      · subst k
        have d := independent j jm left
        rcases aliases with a|b
        · exact False.elim (d.1 a)
        · exact False.elim (d.2 b)
      · simp [raiseOne,left,right]

/-- Holding the actual argument fixed, a physically independent
candidate can acquire a fresh effect at both its head and written
binder without forcing that effect into the argument or another
candidate. The witness is a source/graph model, not a selection. -/
theorem checked_graph_has_independent_strict_head659 {files : List OriginalFile}
    {q : OriginalOccurrence} {g : SharedGraph} (checked : checkGraph files q g = true) :
    ∃ p, SourceIngress files q p ∧
      ∀ h ∈ p.loaded, ∀ r : RowSet, ∀ f : String,
        subRow p.argument.body.seed r → ¬ r f → independentHead p h →
        ∃ v : GlobalRows,
          v (.seed p.argument.callbackSite) = p.argument.body.seed ∧
          GlobalModel g.flows v ∧ v (.argument p.argument.argumentSite) = r ∧
          v (.head h.headerSite) f ∧ v (.binder h.binderSite) f ∧
          ¬ subRow (v (.head h.headerSite)) (v (.argument p.argument.argumentSite)) ∧
          ∀ k ∈ p.loaded, k ≠ h →
            v (.head k.headerSite) = r ∧ v (.binder k.binderSite) = r := by
  obtain ⟨p,source,_,flows⟩ := written_graph_preserves_order659
    ((checked_graph_exact659 _ _ _).mp checked)
  refine ⟨p,source,?_⟩
  intro h hm r f seed absent independent
  have fit := single_raised_head_fits659 p h r f seed independent
  obtain ⟨v,base,model,actual,heads⟩ := (row_family_exact_graph _ _ _).mp fit
  have high : v (.head h.headerSite) f := by rw [(heads h hm).1]; simp [raiseOne]
  have highBinder : v (.binder h.binderSite) f := by rw [(heads h hm).2]; simp [raiseOne]
  have notReverse : ¬ subRow (v (.head h.headerSite)) (v (.argument p.argument.argumentSite)) := by
    intro e
    exact absent (actual ▸ e f high)
  refine ⟨v,base,flows.symm ▸ model,actual,high,highBinder,notReverse,?_⟩
  intro k km distinct
  simpa only [raiseOne,ite_eq_right distinct] using heads k km

#print axioms single_raised_head_fits659
#print axioms checked_graph_has_independent_strict_head659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.GeneralDeclarativeWitnessSparseVariance357

namespace C659

theorem head_window_starts_before_binder659 {f : OriginalFile} {b : Block} {h : HeadRead}
    (w : HeadWritten f b h) : h.headerSite.lo < h.binderSite.lo := by
  obtain ⟨first,ast,_,_,rfl,_,_⟩ := w
  change b.origin.lo + "".utf8ByteSize < b.origin.lo + (headBinderPrefix ast).utf8ByteSize
  simp only [headBinderPrefix,String.utf8ByteSize_append]
  have z : "".utf8ByteSize = 0 := rfl
  have s : "impl ".utf8ByteSize = 5 := rfl
  omega

theorem loaded_head_window_starts_before_binder659 {nominal : String}
    {sites : List (OriginalFile × Block)} {hs : List HeadRead}
    (w : RosterWritten nominal sites hs) {h : HeadRead} (m : h ∈ hs) :
    h.headerSite.lo < h.binderSite.lo := by
  induction w with
  | nil => simp at m
  | skip _ _ ih => exact ih m
  | keep hwrite _ ih =>
    rcases List.mem_cons.mp m with rfl|rest
    · exact head_window_starts_before_binder659 hwrite.1
    · exact ih rest

theorem legacy_misses_every_properly_written_head659 {files : List OriginalFile}
    {q : OriginalOccurrence} {p : InputRead} (w : SourceIngress files q p)
    {h : HeadRead} (m : h ∈ p.loaded) :
    ¬ ReceiptWritten p.argument h (makeReceipt p.argument h) := by
  obtain ⟨_,_,_,roster,_⟩ := w
  have sep := loaded_head_window_starts_before_binder659 roster m
  have different : h.headerSite ≠ h.binderSite :=
    fun eq => (Nat.ne_of_lt sep) (congrArg FileSite.lo eq)
  intro old
  obtain ⟨e,existsEdge,cov,unnamed⟩ := legacy_covariance_target_mismatch659 p.argument h different
  have receipt_eq := (physical_receipt_exact659 _ _ _).mpr old
  have included : e ∈ (physicalReceipt p.argument h).edges := by
    rw [receipt_eq]
    exact existsEdge
  exact unnamed (physical_edge_labels_match_slots659 ((physical_edge_exact659 _ _ _).mp included)).2

/-- The two occurrences of the same written row variable are distinct
windows: the declaration ends before the covariant return-row use. -/
theorem declaration_ends_before_return_row659 {entry : ReadEntry}
    {q : OriginalOccurrence} {a : ArgumentRead} (w : ArgumentWritten entry q a) :
    a.declarationSite.hi < a.fieldRowSite.lo := by
  obtain ⟨cb,call,ctor,arg,n,f,c,decl,n',v,field,fn,c',body,op,
    _,_,_,_,_,_,_,_,_,_,rfl,_⟩ := w
  let lead := "struct " ++ n ++ " "
  change decl.origin.lo + lead.utf8ByteSize + ("'" ++ v).utf8ByteSize <
    decl.origin.lo + (lead ++ "'" ++ v ++ " { " ++ f ++ ": () -> [").utf8ByteSize
  simp only [String.utf8ByteSize_append]
  have gap : " { ".utf8ByteSize = 3 := rfl
  omega

theorem authenticated_positive_row_origin659 {files : List OriginalFile} {q : OriginalOccurrence}
    {p : InputRead} (w : SourceIngress files q p) :
    let a := p.argument
    a.declarationSite.hi < a.fieldRowSite.lo ∧
    WindowInOriginal files ("'" ++ a.declaredBinder).toUTF8 a.declarationSite ∧
    WindowInOriginal files ("'" ++ a.declaredBinder).toUTF8 a.fieldRowSite ∧
    ((Yulang.GeneralDeclarativeWitnessSparseVariance357.compile (declaredShape a)).bind
      (fun table => Yulang.GeneralDeclarativeWitnessSparseVariance357.lookup table 0)) =
      some [⟨.row,.covariant⟩] := by
  have windows := original_actual_row_windows w
  obtain ⟨_,_,arg,_,_⟩ := w
  exact ⟨declaration_ends_before_return_row659 arg,windows.2.2.2.1,windows.2.2.2.2.1,declared_shape_mode _⟩

#print axioms head_window_starts_before_binder659
#print axioms legacy_misses_every_properly_written_head659
#print axioms declaration_ends_before_return_row659
#print axioms authenticated_positive_row_origin659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

namespace C659

/-- The recognized ready value dictionary and physical row graph
of the same original call present the product of the two *entire*
model sets. The explicit assignment adequacy is a relation on solver
models, never an extra input to the original source observer. -/
theorem verified_joint_models659 {files : List OriginalFile} {q : OriginalOccurrence}
    {jr : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q jr = true) (ready : readyOn jr.decision = some (p,d)) :
    ∃ g, jr.rows = some g ∧
      ∀ (v : ValueKey654 → RegularVal635) (u : Fin 4 → RegularVal635)
        (rows : GlobalRows), WrittenValueVal654 d.valuePair v u →
      ((PhysicalValueMeaning654 d.valuePair v ∧ SourceRosterRows p.inputs.source rows) ↔
        ((solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
          rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
          GlobalModel g.flows rows)) := by
  obtain ⟨g,c,t,same,_,_,_,flows,_,o⟩ := verified_ready_wire_and_physical_receipt659 checked ready
  have cr := (checked_observation_exact files q ⟨⟨.elected p,some d⟩,t⟩).mpr o
  refine ⟨g,same,?_⟩
  intro v u rows assign
  rw [flows]
  exact checked_physical_original_models files q p d t cr v u rows assign

theorem verified_joint_interpreted_models659 {files : List OriginalFile} {q : OriginalOccurrence}
    {jr : JointReport} {p : ScopedTypedWhere654} {d : ReadyWhereDict654}
    (checked : checkJoint files q jr = true) (ready : readyOn jr.decision = some (p,d)) :
    ∃ g, jr.rows = some g ∧
      ∀ (v : ValueKey654 → RegularVal635) (u : Fin 4 → RegularVal635)
        (rows : GlobalRows) (readValue : FileSite → Shape → RegularVal635)
        (readPattern : FileSite → Pat → RegularVal635),
      WrittenValueVal654 d.valuePair v u →
      WrittenInterpretations654 p d v readValue readPattern →
      ((InterpretedOriginalValues654 p d v readValue readPattern ∧ SourceRosterRows p.inputs.source rows) ↔
        ((solveWrittenInputs d.valueProblem).Models (fun _ _ => True) u ∧
          rows (.seed p.inputs.source.argument.callbackSite) = p.inputs.source.argument.body.seed ∧
          GlobalModel g.flows rows)) := by
  obtain ⟨g,c,t,same,_,_,_,flows,_,o⟩ := verified_ready_wire_and_physical_receipt659 checked ready
  have cr := (checked_observation_exact files q ⟨⟨.elected p,some d⟩,t⟩).mpr o
  refine ⟨g,same,?_⟩
  intro v u rows readValue readPattern assign meaning
  rw [flows]
  exact checked_interpreted_original_models files q p d t cr v u rows readValue readPattern assign meaning

#print axioms verified_joint_models659
#print axioms verified_joint_interpreted_models659
end C659
