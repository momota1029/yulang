import Yulang.GeneralDeclarativeI65I74SurfaceA2I134PhysicalFlow654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

namespace C659

def sourceSite (a : ArgumentRead) (h : HeadRead) (s : Slot) : FileSite :=
  RowKeySite (positionKey a h s)

def normalizeEdge (a : ArgumentRead) (h : HeadRead) (e : Edge) : Edge :=
  ⟨e.low,e.high,e.basis,sourceSite a h e.low,sourceSite a h e.high⟩

def physicalEdges (a : ArgumentRead) (h : HeadRead) : List Edge :=
  (edges a h).map (normalizeEdge a h)

def physicalReceipt (a : ArgumentRead) (h : HeadRead) : Receipt :=
  ⟨a,h,.row,.positive,physicalEdges a h⟩

inductive WrittenPhysicalEdge (a : ArgumentRead) (h : HeadRead) : Edge → Prop where
  | lower : WrittenPhysicalEdge a h ⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩
  | copy : WrittenPhysicalEdge a h ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩
  | uncopy : WrittenPhysicalEdge a h ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩
  | bind : WrittenPhysicalEdge a h ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩
  | unbind : WrittenPhysicalEdge a h ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩
  | covariance : WrittenPhysicalEdge a h ⟨.argument,.head,.covariance,a.argumentSite,h.headerSite⟩

private theorem list_eq (a : ArgumentRead) (h : HeadRead) :
    physicalEdges a h =
  [⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩,
   ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩,
   ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩,
   ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩,
   ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩,
   ⟨.argument,.head,.covariance,a.argumentSite,h.headerSite⟩] := rfl

theorem physical_edge_exact659 (a : ArgumentRead) (h : HeadRead) (e : Edge) :
    e ∈ physicalEdges a h ↔ WrittenPhysicalEdge a h e := by
  rw [list_eq]
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (rfl|rfl|rfl|rfl|rfl|rfl)
    · exact .lower
    · exact .copy
    · exact .uncopy
    · exact .bind
    · exact .unbind
    · exact .covariance
  · intro w
    cases w
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))

theorem physical_edge_labels_match_slots659 {a : ArgumentRead} {h : HeadRead} {e : Edge}
    (w : WrittenPhysicalEdge a h e) :
    e.fromSite = sourceSite a h e.low ∧ e.intoSite = sourceSite a h e.high := by
  cases w <;> exact ⟨rfl,rfl⟩

def edgeKeys (a : ArgumentRead) (h : HeadRead) (e : Edge) : RowKey × RowKey :=
  (positionKey a h e.low,positionKey a h e.high)

theorem physical_edge_key_list659 (a : ArgumentRead) (h : HeadRead) :
    (physicalEdges a h).map (edgeKeys a h) = commonFlows a ++ headFlows a h := rfl

theorem physical_constraints_unchanged659 (a : ArgumentRead) (h : HeadRead) :
    (physicalEdges a h).map Edge.constraint = rowProblem a h := rfl

/-- The old serializer has the old behavior exactly, but does not imply
the newly requested pairing of a slot and that slot's physical window. -/
theorem legacy_covariance_target_mismatch659 (a : ArgumentRead) (h : HeadRead)
    (different : h.headerSite ≠ h.binderSite) :
    ∃ e ∈ edges a h, e.basis = .covariance ∧
      e.intoSite ≠ sourceSite a h e.high := by
  refine ⟨⟨.argument,.head,.covariance,a.argumentSite,h.binderSite⟩,?_,rfl,different.symm⟩
  unfold edges
  simp

#print axioms physical_edge_exact659
#print axioms physical_edge_labels_match_slots659
#print axioms physical_edge_key_list659
#print axioms physical_constraints_unchanged659
#print axioms legacy_covariance_target_mismatch659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open Yulang.RowFlowSchemes I133

namespace C659

/-- The independent report supplies each of the six ordered incidences.
The binder's equality evidence is separate from the head endpoint of the
inclusion, even when models assign the same row to both slots. -/
def ReceiptWritten (a : ArgumentRead) (h : HeadRead) (r : Receipt) : Prop :=
  r.argument = a ∧ r.head = h ∧ r.kind = .row ∧ r.polarity = .positive ∧
  r.edges =
    [⟨.seed,.source,.effectLower,a.callbackSite,a.constructorSite⟩,
     ⟨.source,.argument,.sourceIdentity,a.constructorSite,a.argumentSite⟩,
     ⟨.argument,.source,.sourceIdentity,a.argumentSite,a.constructorSite⟩,
     ⟨.head,.binder,.binderIdentity,h.headerSite,h.binderSite⟩,
     ⟨.binder,.head,.binderIdentity,h.binderSite,h.headerSite⟩,
     ⟨.argument,.head,.covariance,a.argumentSite,h.headerSite⟩]

theorem physical_receipt_exact659 (a : ArgumentRead) (h : HeadRead) (r : Receipt) :
    physicalReceipt a h = r ↔ ReceiptWritten a h r := by
  cases r
  simp only [ReceiptWritten,physicalReceipt,Receipt.mk.injEq,eq_comm]
  rfl

def runReceipts (files : List OriginalFile) (q : OriginalOccurrence) : Option (List Receipt) :=
  (guardedInput files q).map (fun p => p.loaded.map (physicalReceipt p.argument))

def WrittenReceipts (files : List OriginalFile) (q : OriginalOccurrence) (rs : List Receipt) : Prop :=
  ∃ p : InputRead, SourceIngress files q p ∧ Corresponds (ReceiptWritten p.argument) p.loaded rs

theorem receipt_list_exact659 (a : ArgumentRead) (hs : List HeadRead) (rs : List Receipt) :
    hs.map (physicalReceipt a) = rs ↔ Corresponds (ReceiptWritten a) hs rs := by
  induction hs generalizing rs with
  | nil => cases rs <;> simp [Corresponds]
  | cons h hs ih =>
    cases rs with
    | nil => simp [Corresponds]
    | cons r rs =>
      simp only [List.map_cons, List.cons.injEq,Corresponds,physical_receipt_exact659,ih]

theorem physical_receipts_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (rs : List Receipt) :
    runReceipts files q = some rs ↔ WrittenReceipts files q rs := by
  simp only [runReceipts,Option.map_eq_some_iff,source_ingress_exact,receipt_list_exact659,WrittenReceipts]

def checkReceipts (files : List OriginalFile) (q : OriginalOccurrence) (rs : List Receipt) : Bool :=
  decide (runReceipts files q = some rs)

theorem checked_physical_receipts_exact659 (files : List OriginalFile)
    (q : OriginalOccurrence) (rs : List Receipt) :
    checkReceipts files q rs = true ↔ WrittenReceipts files q rs := by
  simp only [checkReceipts,decide_eq_true_eq,physical_receipts_exact659]

theorem checked_local_constraints_all_models659 {a : ArgumentRead} {h : HeadRead}
    {r : Receipt} (w : ReceiptWritten a h r) (v : Rows) :
    SourceRows a.body v ↔
      v.atSlot .seed = a.body.seed ∧ Models rowSetAlgebra (r.edges.map Edge.constraint) v := by
  rw [← (physical_receipt_exact659 _ _ _).mpr w]
  change SourceRows a.body v ↔ v.atSlot .seed = a.body.seed ∧
    Models rowSetAlgebra ((physicalEdges a h).map Edge.constraint) v
  rw [physical_constraints_unchanged659]
  exact source_generated_all_models _ _ _

private theorem all_sources {a : ArgumentRead} {hs : List HeadRead}
    {rs : List Receipt} (r : Corresponds (ReceiptWritten a) hs rs) {x : Receipt} (mem : x ∈ rs) :
    ∃ h ∈ hs, ReceiptWritten a h x := by
  induction hs generalizing rs with
  | nil => cases rs <;> simp_all [Corresponds]
  | cons h hs ih =>
    cases rs with
    | nil => simp at mem
    | cons y ys =>
      change ReceiptWritten a h y ∧ Corresponds (ReceiptWritten a) hs ys at r
      rcases List.mem_cons.mp mem with rfl|rest
      · exact ⟨h,List.mem_cons_self,r.1⟩
      · obtain ⟨other,hm,rel⟩ := ih r.2 rest
        exact ⟨other,List.mem_cons_of_mem _ hm,rel⟩

theorem checked_edge_has_original_windows659 {files : List OriginalFile} {q : OriginalOccurrence}
    {rs : List Receipt} (checked : checkReceipts files q rs = true)
    {r : Receipt} (mem : r ∈ rs) {e : Edge} (edge : e ∈ r.edges) :
    ∃ p : InputRead, SourceIngress files q p ∧
      ∃ h ∈ p.loaded, ReceiptWritten p.argument h r ∧ WrittenPhysicalEdge p.argument h e ∧
      (∃ f : String, WindowInOriginal files f.toUTF8 e.fromSite) ∧
      (∃ f : String, WindowInOriginal files f.toUTF8 e.intoSite) := by
  obtain ⟨p,orig,roster⟩ := (checked_physical_receipts_exact659 _ _ _).mp checked
  obtain ⟨h,hm,w⟩ := all_sources roster mem
  have atEdge : e ∈ physicalEdges p.argument h := by
    rw [← (physical_receipt_exact659 _ _ _).mpr w] at edge
    exact edge
  have authored := (physical_edge_exact659 _ _ _).mp atEdge
  have eqs := physical_edge_labels_match_slots659 authored
  have shared : edgeKeys p.argument h e ∈ rosterFlows p := by
    have loc : edgeKeys p.argument h e ∈ (physicalEdges p.argument h).map (edgeKeys p.argument h) := List.mem_map.mpr ⟨e,atEdge,rfl⟩
    rw [physical_edge_key_list659] at loc
    rcases List.mem_append.mp loc with common | localEdge
    · exact List.mem_append_left _ common
    · exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨h,hm,localEdge⟩)
  have found := (generated_row_edges_have_original_direction_and_bytes orig _ _).mp shared
  exact ⟨p,orig,h,hm,w,authored,eqs.1.symm ▸ found.2.1,eqs.2.symm ▸ found.2.2⟩

#print axioms physical_receipt_exact659
#print axioms physical_receipts_exact659
#print axioms checked_physical_receipts_exact659
#print axioms checked_local_constraints_all_models659
#print axioms checked_edge_has_original_windows659
end C659

open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C653
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652.C654
open I133

namespace C659

structure SharedGraph where
  common : List (RowKey × RowKey)
  receipts : List Receipt
  deriving DecidableEq, Repr

private theorem graph_ext {g h : SharedGraph} (common : g.common = h.common)
    (receipts : g.receipts = h.receipts) : g = h := by
  cases g
  cases h
  cases common
  cases receipts
  rfl

def receiptSuffix (r : Receipt) : List (RowKey × RowKey) :=
  (r.edges.drop 3).map (edgeKeys r.argument r.head)

def SharedGraph.flows (g : SharedGraph) : List (RowKey × RowKey) :=
  g.common ++ g.receipts.flatMap receiptSuffix

/-- The shared source triplet is independent of the roster's length. A
flattening which copied the triplet only through candidate receipts
would erase the actual row constraint on a valid empty roster. -/
def makeGraph (p : InputRead) : SharedGraph :=
  ⟨commonFlows p.argument,p.loaded.map (physicalReceipt p.argument)⟩

def runGraph (files : List OriginalFile) (q : OriginalOccurrence) : Option SharedGraph :=
  (guardedInput files q).map makeGraph

def GraphWritten (files : List OriginalFile) (q : OriginalOccurrence) (g : SharedGraph) : Prop :=
  ∃ p : InputRead, SourceIngress files q p ∧
    g.common =
      [(.seed p.argument.callbackSite,.copiedSource p.argument.constructorSite),
       (.copiedSource p.argument.constructorSite,.argument p.argument.argumentSite),
       (.argument p.argument.argumentSite,.copiedSource p.argument.constructorSite)] ∧
    Corresponds (ReceiptWritten p.argument) p.loaded g.receipts

theorem make_graph_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (g : SharedGraph) :
    runGraph files q = some g ↔ GraphWritten files q g := by
  rw [runGraph,Option.map_eq_some_iff]
  constructor
  · rintro ⟨p,got,rfl⟩
    exact ⟨p,(source_ingress_exact _ _ _).mp got,rfl,(receipt_list_exact659 _ _ _).mp rfl⟩
  · rintro ⟨p,ingress,commons,rs⟩
    exact ⟨p,(source_ingress_exact _ _ _).mpr ingress,
      graph_ext commons.symm ((receipt_list_exact659 _ _ _).mpr rs)⟩

theorem suffix_is_head_flows659 (a : ArgumentRead) (h : HeadRead) :
    receiptSuffix (physicalReceipt a h) = headFlows a h := rfl

theorem shared_graph_preserves_order659 (p : InputRead) : (makeGraph p).flows = rosterFlows p := by
  unfold makeGraph SharedGraph.flows rosterFlows
  congr 1
  induction p.loaded with
  | nil => rfl
  | cons h hs ih => simp only [List.map_cons,List.flatMap_cons,suffix_is_head_flows659,ih]

theorem written_graph_preserves_order659 {files : List OriginalFile} {q : OriginalOccurrence}
    {g : SharedGraph} (w : GraphWritten files q g) :
    ∃ p, SourceIngress files q p ∧ g = makeGraph p ∧ g.flows = rosterFlows p := by
  obtain ⟨p,ingress,commons,rs⟩ := w
  have eq : g = makeGraph p := graph_ext commons ((receipt_list_exact659 _ _ _).mpr rs).symm
  exact ⟨p,ingress,eq,eq.symm ▸ shared_graph_preserves_order659 p⟩

def checkGraph (files : List OriginalFile) (q : OriginalOccurrence) (g : SharedGraph) : Bool :=
  decide (runGraph files q = some g)

theorem checked_graph_exact659 (files : List OriginalFile) (q : OriginalOccurrence) (g : SharedGraph) :
    checkGraph files q g = true ↔ GraphWritten files q g := by
  simp only [checkGraph,decide_eq_true_eq,make_graph_exact659]

/-- Every accepted graph has all of the independently written directed
edges, their two actual byte locations, and precisely the source model
family, including on the empty and non-selected candidate rosters. -/
theorem checked_graph_original_all_models659 {files : List OriginalFile}
    {q : OriginalOccurrence} {g : SharedGraph} (h : checkGraph files q g = true) :
    ∃ p, SourceIngress files q p ∧
      (∀ u v, (u,v) ∈ g.flows ↔ AuthoredFlow p u v ∧
        (∃ t : String, WindowInOriginal files t.toUTF8 (RowKeySite u)) ∧
        (∃ t : String, WindowInOriginal files t.toUTF8 (RowKeySite v))) ∧
      (∀ r, SourceRosterRows p r ↔
        r (.seed p.argument.callbackSite) = p.argument.body.seed ∧ GlobalModel g.flows r) := by
  obtain ⟨p,w,_,eq⟩ := written_graph_preserves_order659 ((checked_graph_exact659 _ _ _).mp h)
  refine ⟨p,w,?_,?_⟩
  · rw [eq]
    exact generated_row_edges_have_original_direction_and_bytes w
  · rw [eq]
    exact roster_model_exact p

theorem empty_roster_retains_all_three_source_edges659 (p : InputRead) (h : p.loaded = []) :
    (makeGraph p).receipts = [] ∧ (makeGraph p).flows = commonFlows p.argument := by
  constructor
  · simp [makeGraph,h]
  · simp [shared_graph_preserves_order659,rosterFlows,h]

#print axioms make_graph_exact659
#print axioms shared_graph_preserves_order659
#print axioms checked_graph_original_all_models659
#print axioms empty_roster_retains_all_three_source_edges659
end C659
