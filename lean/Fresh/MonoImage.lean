import Fresh.MonoListing
import Fresh.MonoLinks

namespace Fresh.Mono
open Fresh.Effect.Branch.Regular.Nested.Args.Source
open Link Link.Rec Interval

/-- Finite executable part consumed by a first-order linker. Entry
    position is the occurrence in the client, not a declaration id. -/
structure Image where
  code : List (Nat × Code)
  entries : List Entry
  deriving DecidableEq, Repr

def Program.image (p : Program) : Image := ⟨p.code.listing,p.body.entries⟩

def Image.Linked (m : Image) :=
  (m.code.map Prod.fst).Nodup ∧
  (∀ d ∈ m.code, d.2.targets ⊆ m.code.map Prod.fst) ∧
  (∀ a ∈ m.entries, a.target ∈ m.code.map Prod.fst)

theorem labels {ds : Definitions} {plan}
    (res : Scc.Online.Resolves ds.group [] ds.group.dots plan) (i) :
    i ∈ (assemble ds plan).listing.map Prod.fst ↔ i ∈ ds.names := by
  constructor
  · intro hit
    obtain ⟨⟨_,a⟩,h,rfl⟩ := List.mem_map.mp hit
    rw [Index.listing_mem,assembled] at h
    split at h
    · assumption
    · contradiction
  · intro mem
    obtain ⟨a,h⟩ := total res mem
    exact List.mem_map.mpr ⟨(i,a),by rw [Index.listing_mem,assembled,ite_eq_left mem,h],rfl⟩

theorem specialized (i s) : (specialize i s).target = i := by
  obtain ⟨a,b⟩ := s
  cases a <;> cases b <;> rfl

/-- No unbound labels, including in branches that will not run.
    Repeated calls to the same function retain separate entry shapes. -/
theorem linked {e : Rec.Module} {p} (out : compile e = some p) : p.image.Linked := by
  obtain ⟨a,mem,g⟩ := emitted out
  rw [Rec.Module.infer,e.block.pruned_eq] at mem
  obtain ⟨c,h,rfl⟩ := Option.map_eq_some_iff.mp g
  have res : Scc.Online.Resolves e.defs.group [] e.defs.group.dots a.group.plan :=
    Link.Block.resolved mem
  have allowed := ((Link.Block.captures mem _).mp (e.block.witnessed mem)).2
  simp only [Image.Linked,Program.image,entries_exact h]
  refine ⟨Index.listing_unique _,?_,?_⟩
  · rintro ⟨i,k⟩ hit j edge
    exact (labels res j).mpr (targets res ((Index.listing_mem ..).mp hit) edge)
  · intro ent hit
    obtain ⟨⟨i,s⟩,use,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,inst,_⟩ := allowed _ use
    rw [specialized]
    exact (labels res _).mpr (Scc.Program.declared inst)

theorem checked_linked {e : Rec.Module} {cs mask p} (out : compileChecked e cs mask = some p) :
    p.image.Linked := by
  rw [compileChecked] at out
  split at out
  · exact linked out
  · contradiction

end Fresh.Mono
