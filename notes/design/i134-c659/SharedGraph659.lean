import ReceiptGuard659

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
