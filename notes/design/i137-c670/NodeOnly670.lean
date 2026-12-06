import OriginalSubmission670

namespace Dots.I137.C670
open Dots.I137.C666 RootOrdinal HeldRoot

def nodeCatalog : List Entry → List Entry
  | [] => []
  | .token :: tail => nodeCatalog tail
  | (.node mark t) :: tail => .node mark t :: nodeCatalog tail

def nodeRankHit (p : Hit) : Hit := (p.2,p.2)

theorem native_node_only_catalog_uses_same_ranks (roots : List Entry) (raw rank : Nat) :
    hitsFrom rank rank ((nodeCatalog roots).map mark) =
      (hitsFrom raw rank (roots.map mark)).map nodeRankHit := by
  induction roots generalizing raw rank with
  | nil => rfl
  | cons a as ih =>
    cases a with
    | token => exact ih (raw+1) rank
    | node selected tree =>
      cases selected
      · exact ih (raw+1) (rank+1)
      · simp only [nodeCatalog,List.map_cons,mark,hitsFrom,nodeRankHit]
        rw [ih (raw+1) (rank+1)]

theorem native_select_uses_same_node_ordinal (roots : List Entry) :
    select ((nodeCatalog roots).map mark) =
      (select (roots.map mark)).map nodeRankHit := by
  unfold select hits
  rw [native_node_only_catalog_uses_same_ranks roots 0 0]
  cases hitsFrom 0 0 (roots.map mark) with
  | nil => rfl
  | cons a as => cases as <;> rfl

theorem exact_node_recovered_from_node_only_catalog (roots : List Entry) (raw rank : Nat)
    (marked : Bool) (tree : OwnerShape.Tree)
    (entry : roots[raw]? = some (.node marked tree))
    (ranked : rawToNode ((roots.map mark).map isNode) raw = some rank) :
    (nodeCatalog roots)[rank]? = some (.node marked tree) := by
  induction roots generalizing raw rank with
  | nil => simp at entry
  | cons head tail ih =>
    cases head with
    | token =>
      cases raw with
      | zero => simp at entry
      | succ raw =>
        have h : tail[raw]? = some (.node marked tree) := by simpa using entry
        have k : rawToNode ((tail.map mark).map isNode) raw = some rank := by
          simpa [mark,isNode,rawToNode] using ranked
        exact ih _ _ h k
    | node p t =>
      cases raw with
      | zero =>
        have r : rank = 0 := by simpa [rawToNode,isNode,mark,eq_comm] using ranked
        subst rank
        simpa [nodeCatalog] using entry
      | succ raw =>
        cases e : rawToNode ((tail.map mark).map isNode) raw with
        | none =>
          simp only [List.map_cons,mark,isNode,rawToNode,e,Option.map_none] at ranked
          contradiction
        | some k =>
          have r : rank = k+1 := by simpa only [List.map_cons,mark,isNode,rawToNode,e,Option.map_some,Option.some.injEq,eq_comm,ite_true] using ranked
          subst rank
          have h : tail[raw]? = some (.node marked tree) := by simpa using entry
          simpa [nodeCatalog] using ih _ _ h e

theorem checking_same_single_owner_is_invariant_under_root_token_erasure
    (entries : List Entry) (rs : Option (List I137Observer662.Recovery)) (win : OwnerShape.Span) :
    checked (nodeCatalog entries) rs win = checked entries rs win := by
  unfold checked
  rw [native_select_uses_same_node_ordinal entries]
  cases sel : select (entries.map mark) with
  | none => rfl
  | some found =>
    obtain ⟨raw,rank⟩ := found
    obtain ⟨⟨m,r⟩,_⟩ := (unique_selection _ _ _).mp sel
    have en : ∃ tree, entries[raw]? = some (.node true tree) := by
      unfold Marked at m
      rw [List.getElem?_map] at m
      obtain ⟨entry,h,k⟩ := Option.map_eq_some_iff.mp m
      cases entry
      · simp [mark] at k
      · rename_i flag tree
        have yes : flag = true := by simpa [mark] using k
        subst flag
        exact ⟨tree,h⟩
    obtain ⟨tree,here⟩ := en
    have there := exact_node_recovered_from_node_only_catalog _ _ _ _ _ here r
    simp [nodeRankHit,here,there]

def nodeOnlyObservation (s : OriginalWindowGuard.Observation) : OriginalWindowGuard.Observation :=
  {s with entries := nodeCatalog s.entries}

theorem original_observation_does_not_require_raw_root_token_catalog
    (s : OriginalWindowGuard.Observation) (path : String) (raw : List UInt8) :
    OriginalWindowGuard.inspectOriginal path raw (nodeOnlyObservation s) =
      OriginalWindowGuard.inspectOriginal path raw s := by
  simp [OriginalWindowGuard.inspectOriginal,nodeOnlyObservation]
  by_cases check : s.sourcePath = path ∧ s.sourceBytes = raw
  · simp [check]
    cases TerminalWindow.window raw with
    | none => rfl
    | some w => exact checking_same_single_owner_is_invariant_under_root_token_erasure _ _ _
  · simp [check]

open Dots.I137.C668 Dots.I137.C669 Dots.I137.C667.Mask

theorem full_call_does_not_require_root_tokens (s : OriginalWindowGuard.Observation)
    (path : String) (raw : Bytes) :
    checkFullCall path raw (nodeOnlyObservation s) = checkFullCall path raw s := by
  simp [checkFullCall,alignFixedSource,original_observation_does_not_require_raw_root_token_catalog]

def nodeOnlyPort (f : FrontEnd Product) : FrontEnd Product :=
  {f with roots := fun p => nodeCatalog (f.roots p)}

def onlyRawChanges (a : Admitted) : Admitted := {a with rawChild := a.rootOrdinal}

theorem single_product_output_has_same_node_owner
    (f : FrontEnd Product) (p : Product) (path : String) (raw : Bytes) (site : LexicalSite) :
    inspectProduct (nodeOnlyPort f) p path raw site =
      (inspectProduct f p path raw site).map onlyRawChanges := by
  have e : observation (nodeOnlyPort f) p = nodeOnlyObservation (observation f p) := rfl
  unfold inspectProduct
  rw [e,full_call_does_not_require_root_tokens]
  simp only [nodeOnlyPort]
  rw [native_select_uses_same_node_ordinal]
  cases grammar : checkFullCall path raw (observation f p) with
  | none => rfl
  | some call =>
    by_cases yes : site.window = call.physical.window
    · simp only [Option.bind_eq_bind,Option.bind_some,ite_eq_left yes]
      cases sel : select ((f.roots p).map mark) with
      | none => rfl
      | some out =>
        obtain ⟨a,b⟩ := out
        rfl
    · simp [yes]

theorem original_node_numbers_preserve_admission
    (f : FrontEnd Product) (files : List OriginalPayload) (q : OccurrenceQuery) :
    admitOriginal (nodeOnlyPort f) files q = (admitOriginal f files q).map onlyRawChanges := by
  simp only [admitOriginal,nodeOnlyPort]
  cases raw : uniqueOriginal files q.file with
  | none => rfl
  | some orig =>
    cases s : sourceSite (f.pack files) q with
    | none => rfl
    | some site =>
      cases p : f.parse files q.file orig with
      | none => simp only [Option.bind_eq_bind,Option.bind_some,p,Option.bind_none,Option.map_none]
      | some product =>
        simpa only [Option.bind_eq_bind,Option.bind_some,p,nodeOnlyPort] using
          single_product_output_has_same_node_owner f product q.file orig site

theorem both_endpoint_values_ignore_root_tokens [DecidableEq Success] [DecidableEq Fault]
    (f : FrontEnd Product) (old : StaticEngine Success Fault)
    (files : List OriginalPayload) (q : OccurrenceQuery) (out : Reply Success Fault) :
    runOriginal (nodeOnlyPort f) old files q = runOriginal f old files q ∧
    checkOriginal (nodeOnlyPort f) old files q out = checkOriginal f old files q out := by
  have same : runOriginal (nodeOnlyPort f) old files q = runOriginal f old files q := by
    cases h : old files q with
    | none => simp [runOriginal,h]
    | some v =>
      cases v with
      | resolved a => simp [runOriginal,h]
      | diagnostic ds =>
        cases a : admitOriginal f files q <;>
          simp [runOriginal,h,original_node_numbers_preserve_admission,a]
  exact ⟨same,by simp [checkOriginal,same]⟩

#print axioms native_node_only_catalog_uses_same_ranks
#print axioms native_select_uses_same_node_ordinal
#print axioms exact_node_recovered_from_node_only_catalog
#print axioms checking_same_single_owner_is_invariant_under_root_token_erasure
#print axioms original_observation_does_not_require_raw_root_token_catalog
#print axioms full_call_does_not_require_root_tokens
#print axioms single_product_output_has_same_node_owner
#print axioms original_node_numbers_preserve_admission
#print axioms both_endpoint_values_ignore_root_tokens
end Dots.I137.C670
