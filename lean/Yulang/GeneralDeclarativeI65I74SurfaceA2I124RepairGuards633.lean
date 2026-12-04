import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairElection633
import Yulang.GeneralDeclarativeI65I74SurfaceA2I124RepairMetadata633

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1000000

theorem source_row_occurs633 {f : Source2} {i : Nat} {row : Row2}
    (h : f.rows[i]? = some row) : row ∈ f.rows := by
  obtain ⟨hi,eq⟩ := List.getElem?_eq_some_iff.mp h
  exact List.mem_iff_getElem.mpr ⟨i,hi,eq⟩

theorem occurrence_from_mem633 {f : Source2} {row : Row2} (h : row ∈ f.rows) :
    ∃ i : Nat,f.rows[i]? = some row := by
  obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp h
  exact ⟨i,List.getElem?_eq_some_iff.mpr ⟨hi,e⟩⟩

/-- Method separation is precisely the three frozen source clauses;
none of the erased consumer heads can leak into the producer method. -/
theorem ground_method_separation_exact633 (f : Source2) :
    validGroundSeparation f = true ↔
      (f.consumer.method ≠ f.producer.method ∧
       (∀ (j : Nat) (d : Role629), f.rows[j]? = some (.legacy (.role d)) →
          d.method ≠ f.consumer.method) ∧
       (∀ (j : Nat) (r : Role2), f.rows[j]? = some (.role r) →
          r.declaration.method ≠ f.producer.method)) := by
  simp only [validGroundSeparation,Bool.and_eq_true,List.all_eq_true,bne_iff_ne]
  constructor
  · rintro ⟨h,m⟩
    exact ⟨m,fun j d row => by simpa using h _ (source_row_occurs633 row),
      fun j r row => by simpa using h _ (source_row_occurs633 row)⟩
  · rintro ⟨m,g,multi⟩
    refine ⟨?_,m⟩
    intro i inRows
    obtain ⟨j,atRow⟩ := occurrence_from_mem633 inRows
    cases i with
    | legacy decl =>
      cases decl with
      | role d => simpa using g j d atRow
      | _ => rfl
    | role r => simpa using multi j r atRow
    | impl i => rfl

/-- The arity guard checks every two-head declaration, including the
negative rows in the tape, against its unique written role header. -/
theorem arity_guard_exact633 (f : Source2) :
    validMultiArities f = true ↔
      ∀ j (d : Impl2), f.rows[j]? = some (.impl d) →
        ∃ ri r, MultiHeadWritten f j d ri r ∧ d.heads.length = 2 := by
  simp only [validMultiArities,List.all_eq_true]
  constructor
  · intro h j d row
    have run := h (.impl d) (source_row_occurs633 row)
    cases hg : getRole2 f d.role with
    | none => simp [hg] at run
    | some pair =>
      obtain ⟨ri,r⟩ := pair
      have hd : (r.declaration.method = f.consumer.method ∧ r.arity = 2) ∧
          d.heads.length = r.arity := by simpa [hg] using run
      exact ⟨ri,r,⟨row,(multiRole_lookup_iff _ _ _ _).mp hg,hd.1.1,hd.1.2⟩,
        hd.2.trans hd.1.2⟩
  · intro h row found
    cases row with
    | legacy d => rfl
    | role r => rfl
    | impl d =>
      obtain ⟨j,seen⟩ := occurrence_from_mem633 found
      obtain ⟨ri,r,hw,l⟩ := h j d seen
      simp [(multiRole_lookup_iff _ _ _ _).mpr hw.2.1,hw.2.2.1,hw.2.2.2,l]

private theorem metadata_map_exists633 (g : Seat2 → Option I122.BodyEvidence) (xs : List Seat2) :
    (∃ ms,xs.mapM g = some ms) ↔ ∀ s ∈ xs, ∃ b,g s = some b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.mapM_cons,Option.bind_eq_bind,Option.bind_eq_some_iff,List.mem_cons]
    constructor
    · rintro ⟨_,a,e1,b,e2,_⟩ s (rfl | hs)
      · exact ⟨a,e1⟩
      · exact ih.mp ⟨b,e2⟩ _ hs
    · intro e
      obtain ⟨a,h⟩ := e x (Or.inl rfl)
      obtain ⟨b,hb⟩ := ih.mpr fun s hs => e s (Or.inr hs)
      exact ⟨a::b,a,h,b,hb,rfl⟩

private theorem two_heads633 (d : Impl2) (h : d.heads.length = 2) :
    ∃ a b,d.heads = [a,b] := by
  cases hh : d.heads with
  | nil => simp [hh] at h
  | cons a ls => cases ls with
    | nil => simp [hh] at h
    | cons b ls => cases ls with
      | nil => exact ⟨a,b,rfl⟩
      | cons c ls => simp [hh] at h

/-- The actual all-arity check and the metadata collected on its tape
are jointly exact for the frozen raw declaration premise. In particular
a failed ordinary match does not bypass its declaration checks. -/
theorem repaired_declaration_guard_exact633 (f : Source2) (x y : InputSite) :
    (validMultiArities f = true ∧
      ∃ ms,(actualPairTape632 f x y).mapM (meta2WithUniqueMembersI124 f) = some ms) ↔
      ∀ j (d : Impl2), f.rows[j]? = some (.impl d) →
        ∃ ri r,MultiHeadWritten f j d ri r ∧ d.heads.length = 2 ∧
          (d.heads.flatMap Pat.vars).Nodup ∧ MultiBodyWritten f d r ∧
            ∀ w ∈ d.wheres,RawWhereWritten f d w := by
  constructor
  · rintro ⟨arity,metadata⟩ j d atRow
    obtain ⟨ri,r,head,l⟩ := (arity_guard_exact633 f).mp arity j d atRow
    obtain ⟨a,b,heads⟩ := two_heads633 d l
    obtain ⟨s,ran,own,si,_,_⟩ := paired_visits_for_written_head x y head heads
    have metadataAt := (metadata_map_exists633 _ _).mp metadata _ (seat_tape_contains633 ran)
    have row : f.rows[s.owner]? = some (.impl d) := by simpa [own] using atRow
    have rr : RoleRowWritten f s.roleRow r := by simpa [si] using head.2.1.1
    obtain ⟨b,n,w⟩ := (repaired_metadata_present_exact633 row rr).mp metadataAt
    exact ⟨ri,r,head,l,n,b,w⟩
  · intro h
    refine ⟨(arity_guard_exact633 f).mpr (fun j d row => ?_),?_⟩
    · obtain ⟨ri,r,head,l,_,_,_⟩ := h j d row
      exact ⟨ri,r,head,l⟩
    · apply (metadata_map_exists633 _ _).mpr
      intro s inTape
      obtain ⟨d,ri,r,_,_,head,_,_,si,_,_⟩ := computed_seat_has_written_head (seat_tape_row633 inTape)
      obtain ⟨j,t,other,_,n,b,w⟩ := h s.owner d head.1
      have eq := Prod.mk.inj (Option.some.inj
        (((multiRole_lookup_iff _ _ _ _).mpr head.2.1).symm.trans
          ((multiRole_lookup_iff _ _ _ _).mpr other.2.1)))
      obtain ⟨rfl,rfl⟩ := eq
      have rr : RoleRowWritten f s.roleRow r := by simpa [si] using head.2.1.1
      exact (repaired_metadata_present_exact633 head.1 rr).mpr ⟨b,n,w⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
