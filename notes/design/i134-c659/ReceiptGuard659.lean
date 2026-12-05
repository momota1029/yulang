import EndpointBridge659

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
