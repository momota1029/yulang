import BundleOperation672
import Yulang.GeneralDeclarativeI65I74SurfaceA2I131Loader648

namespace Dots.I134.C672
open Dots.I134.C671 Dots.I134.C670 Dots.I137.C669 Dots.I137.C667.Mask
open Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131

def projectFile (f : OriginalFile) : File := ⟨f.path,f.bytes.data.toList⟩

def asBundle (r : ReadEntry) : List File :=
  projectFile r.file :: r.children.map (fun c => projectFile c.file)

def loadedRead (files : List OriginalFile) (q : Query) : Option Result := do
  let scope ← readEntry files q.consumer
  let out ← bundleRead (asBundle scope) q
  if out.provider.path = scope.file.path then none else some out

def LoadedWritten (files : List OriginalFile) (q : Query) (result : Result) : Prop :=
  ∃ r, EntryReadWritten files q.consumer r ∧ BundleWritten (asBundle r) q result ∧
    result.provider.path ≠ r.file.path

theorem loaded_read_exact (files : List OriginalFile) (q : Query) (result : Result) :
    loadedRead files q = some result ↔ LoadedWritten files q result := by
  unfold loadedRead LoadedWritten
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,direct_entry_exact,bundle_read_exact]
  constructor
  · rintro ⟨r,load,out,written,eq⟩
    by_cases same : out.provider.path = r.file.path
    · simp [same] at eq
    · have e : out = result := by simpa [same] using eq
      cases e
      exact ⟨r,load,written,same⟩
  · rintro ⟨r,load,written,different⟩
    exact ⟨r,load,result,written,by simp [different]⟩

theorem right_has_written_edge {A B : Type} (f : A → B → Prop) (as : List A) (bs : List B)
    (h : Corresponds f as bs) (b : B) (member : b ∈ bs) :
    ∃ a ∈ as, f a b := by
  induction as generalizing bs with
  | nil => cases bs <;> simp [Corresponds] at h member
  | cons a as ih =>
    cases bs with
    | nil => simp at member
    | cons b₀ bs =>
      change f a b₀ ∧ Corresponds f as bs at h
      rcases List.mem_cons.mp member with eq|rest
      · subst b
        exact ⟨a,List.mem_cons_self,h.1⟩
      · obtain ⟨found,mem,c⟩ := ih bs h.2 rest
        exact ⟨found,List.mem_cons_of_mem a mem,c⟩

theorem loaded_child_has_origin_in_original_entry (files : List OriginalFile) (path : String)
    (r : ReadEntry) (load : EntryReadWritten files path r) (c : DirectChild)
    (member : c ∈ r.children) :
    ∃ b ∈ r.directives, ChildWritten files b c ∧ IsOriginalBlock r.file b := by
  obtain ⟨_,_,⟨bs,blocks,dirs,_⟩,matching,_,_⟩ := load
  obtain ⟨b,mem,edge⟩ := right_has_written_edge _ _ _ matching c member
  have directive := (List.mem_filter.mp mem).1
  have orig : b ∈ bs := by
    rw [dirs] at directive
    exact List.takeWhile_subset _ directive
  exact ⟨b,directive,edge,readOriginalBlocks_authentic ((original_blocks_exact _ _).mpr blocks) orig⟩

theorem chosen_distinct_provider_comes_from_a_written_load_edge
    (files : List OriginalFile) (q : Query) (result : Result)
    (h : loadedRead files q = some result) :
    ∃ r c b, EntryReadWritten files q.consumer r ∧ c ∈ r.children ∧
      b ∈ r.directives ∧ ChildWritten files b c ∧ IsOriginalBlock r.file b ∧
      result.provider = projectFile c.file ∧ CanonicalAct c.file.bytes.data.toList result.name := by
  obtain ⟨r,load,written,differentFromEntry⟩ := (loaded_read_exact _ _ _).mp h
  have bundle := (bundle_read_exact _ _ _).mpr written
  obtain ⟨p,canonical,_⟩ := bundle_keeps_exact_original_provider _ _ _ bundle
  rcases List.mem_cons.mp p with same|inChild
  · exact False.elim (differentFromEntry (congrArg File.path same))
  · obtain ⟨c,member,e⟩ := List.mem_map.mp inChild
    obtain ⟨b,mem,edge,origin⟩ := loaded_child_has_origin_in_original_entry _ _ _ load c member
    exact ⟨r,c,b,load,member,mem,edge,origin,e.symm,by simpa [← e,projectFile] using canonical⟩

theorem equal_direct_loader_scope_means_equal_operation_results
    (files other : List OriginalFile) (q : Query)
    (unchanged : readEntry files q.consumer = readEntry other q.consumer) :
    loadedRead files q = loadedRead other q := by
  simp [loadedRead,unchanged]

#print axioms loaded_read_exact
#print axioms right_has_written_edge
#print axioms loaded_child_has_origin_in_original_entry
#print axioms chosen_distinct_provider_comes_from_a_written_load_edge
#print axioms equal_direct_loader_scope_means_equal_operation_results

end Dots.I134.C672
