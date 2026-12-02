import Yulang.GeneralDeclarativeI65I74SurfaceS1TopChild574

set_option maxHeartbeats 4000000
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574

theorem child_mem_owner {f : File} {i : Nat} {s : Located Statement} {c : Child}
    (m : c ∈ childrenAt f i s) : c.owner = i := by
  obtain ⟨⟨_,_⟩,_,rfl⟩ := List.mem_map.mp m
  rfl

theorem site_rank_lt (s : Site) : s.rank < 6 := by
  cases s <;> decide

private theorem children_at_order (f : File) (i : Nat) (s : Located Statement) :
    (childrenAt f i s).Pairwise fun a b => a.order < b.order := by
  rcases s with ⟨_,s⟩
  cases s with
  | implementation d =>
    cases h : d.prereq <;>
      simp [childrenAt,partsOf,h,childRow,Child.order,Piece.site,Site.rank]
  | enum | role | recursive | invocation =>
    simp [childrenAt,partsOf,childRow,Child.order,Piece.site,Site.rank]

theorem zip_original_ordinal_order {α : Type} (xs : List α) :
    xs.zipIdx.Pairwise fun a b => a.2 < b.2 := by
  apply List.pairwise_iff_getElem.mpr
  intro i j hi hj h
  simp only [List.getElem_zipIdx]
  omega

theorem child_catalog_order (f : File) :
    (childCatalog f).Pairwise fun a b => a.order < b.order := by
  unfold childCatalog
  refine List.pairwise_flatMap.mpr ⟨?_,?_⟩
  · intro a _
    exact children_at_order f a.2 a.1
  · apply (zip_original_ordinal_order f.statements).imp
    intro a b oa x mx y my
    have h := child_mem_owner mx
    have k := child_mem_owner my
    have bound := site_rank_lt x.piece.site
    unfold Child.order
    omega

/-- Keep every impl source in the original order, including rivals. -/
def registryCatalog (f : File) : List Nat :=
  (registryOrigins f).map Prod.snd

theorem registry_entry_source {f : File} {j source : Nat} {d : Impl}
    (r : LookupImpl f j source d) :
    ∃ s : Located Statement, f.statements[source]? = some s ∧ s.value = .implementation d := by
  have m : (d,source) ∈ registryOrigins f := List.mem_of_getElem? r
  obtain ⟨⟨s,i⟩,mem,tag⟩ := List.mem_filterMap.mp m
  cases value : s.value with
  | implementation d' =>
    change (match s.value with | .implementation q => some (q,i) | _ => none) = some (d,source) at tag
    rw [value] at tag
    have sides := Prod.mk.inj (Option.some.inj tag)
    obtain ⟨ed,ei⟩ := sides
    subst source
    subst d'
    exact ⟨s,List.mem_zipIdx_iff_getElem?.1 mem,value⟩
  | enum | role | recursive | invocation =>
    change (match s.value with | .implementation q => some (q,i) | _ => none) = some (d,source) at tag
    rw [value] at tag
    contradiction

/-- The registry's own ordinal is separate from the original statement
address. Soundness and inverse lookup use an actual decoder reading,
without any selected candidate, typed author, or model. -/
theorem registry_catalog_lookup {f : File} {t : Tape}
    (reg : t.registry = registryCatalog f)
    (decoded : ∀ i (s : Located Statement), f.statements[i]? = some s → t.atStatement i = some s)
    (j source : Nat) (d : Impl) :
    LookupImpl f j source d ↔
      t.registry[j]? = some source ∧
      (t.atStatement source).map Located.value = some (.implementation d) := by
  constructor
  · intro h
    obtain ⟨s,loc,impl⟩ := registry_entry_source h
    refine ⟨?_,?_⟩
    · rw [reg,registryCatalog,List.getElem?_map]
      rw [show (registryOrigins f)[j]? = some (d,source) from h]
      rfl
    · rw [decoded source s loc]
      exact congrArg some impl
  · rintro ⟨h,tr⟩
    rw [reg,registryCatalog,List.getElem?_map] at h
    cases seat : (registryOrigins f)[j]? with
    | none =>
      rw [seat] at h
      contradiction
    | some data =>
      obtain ⟨d',k⟩ := data
      rw [seat] at h
      have ek : k = source := Option.some.inj h
      subst k
      obtain ⟨s,loc,impl⟩ := registry_entry_source (show LookupImpl f j source d' from seat)
      rw [decoded source s loc] at tr
      have eq : s.value = .implementation d := Option.some.inj tr
      rw [impl] at eq
      injection eq with eq
      subst d'
      exact seat

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.Emit574
