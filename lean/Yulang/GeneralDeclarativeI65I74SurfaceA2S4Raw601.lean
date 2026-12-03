import Yulang.GeneralDeclarativeI65I74SurfaceA2S4Source601

/-! Independent membership bridges for the original, unmodified raw list.
Upper choices are not added to the raw tape. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
open SurfaceA2Goal594
open GeneralNominalCommonBridge (Assignment)
open CommonNominalFullCarrier (nominal)
open SurfaceA1Goal570 (Located RecBinder key listKey labelKey returned rhsType receiverType itemType
  RootRow NamedItemRow RecRhsRow)

theorem original_equations_have_exact_written_meaning {f : File} {q : Nat}
    {c : Call} {e : GeneralDeclarativeHead320.Equation} :
    e ∈ I116.authoredBaseRows f q c ↔ BaseEq f q c e := by
  simp only [I116.authoredBaseRows,List.mem_cons,List.mem_append,BaseEq]
  constructor
  · rintro (equal | named | rec)
    · exact Or.inl equal
    · cases op : c.operand with
      | recCall n a => simp [I116.authoredNamedRows,op] at named
      | variant n t =>
        unfold I116.authoredNamedRows at named
        rw [op] at named
        obtain ⟨i,_,h⟩ := List.mem_filterMap.mp named
        split at h
        · rename_i matched
          exact Or.inr (Or.inl ⟨n,t,i,rfl,beq_iff_eq.mp matched,(Option.some.inj h).symm⟩)
        · contradiction
    · obtain ⟨i,_,atRec⟩ := List.mem_filterMap.mp rec
      obtain ⟨r,found,same⟩ := Option.map_eq_some_iff.mp atRec
      exact Or.inr (Or.inr ⟨i,r,authoredRecAt_iff_written_origin.mp found,same.symm⟩)
  · rintro (equal | ⟨n,t,i,op,atI,rfl⟩ | ⟨i,r,source,rfl⟩)
    · exact Or.inl equal
    · apply Or.inr ∘ Or.inl
      unfold I116.authoredNamedRows
      rw [op]
      obtain ⟨row,loc,_⟩ := Option.map_eq_some_iff.mp atI
      exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp loc).1,
        by
          change (f.rows[i]?).map Located.value = some (.enum n t) at atI
          simp [atI]⟩
    · apply Or.inr ∘ Or.inr
      obtain ⟨row,d,loc,tag,physical⟩ := source
      exact List.mem_filterMap.mpr ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp loc).1,
        by simp [I116.authoredRecAt,loc,tag,physical]⟩

theorem actual_prefix_equation_iff {f : File} {q : Nat} {c : Call}
    {p : S2.Prefix} {e : GeneralDeclarativeHead320.Equation} (h : S2.ExactPrefix f q c p) :
    e ∈ p.equations ↔ BaseEq f q c e := by
  rw [h.2.2.1]
  exact original_equations_have_exact_written_meaning

theorem roster_lookup_finds_the_own_binder {f : File} {rs : List (Nat × RecBinder)}
    (roster : ∀ i r, (i,r) ∈ rs ↔ OriginRec f i r) {i : Nat} {r : RecBinder}
    (written : OriginRec f i r) :
    rs.find? (fun ir => ir.1 == i) = some (i,r) := by
  cases hit : rs.find? (fun ir => ir.1 == i) with
  | none =>
    have h := List.find?_eq_none.mp hit (i,r) ((roster i r).mpr written)
    simp at h
  | some entry =>
    obtain ⟨j,r'⟩ := entry
    have tag := List.find?_some hit
    have j_eq : j = i := beq_iff_eq.mp tag
    subst j
    have real := (roster i r').mp (List.mem_of_find?_eq_some hit)
    rw [rec_at_position_has_a_unique_binder real written]

theorem instantiate_receiver_reads_the_same_item (s : Scheme) (p : Assignment) :
    (instantiate s p (receiverType s.originalPrefix.callOwner)).1 =
      nominal listKey [.inl (itemAt p s.item)] := by
  simp [instantiate,instantiateValue] <;> rfl

theorem instantiate_item_reads_the_own_recipe (s : Scheme) (p : Assignment) :
    (instantiate s p (itemType s.originalPrefix.callOwner)).1 = itemAt p s.item := by
  have ne : itemType s.originalPrefix.callOwner ≠ receiverType s.originalPrefix.callOwner := by
    simp [itemType,receiverType]
  simp [instantiate,instantiateValue,ne] <;> rfl

theorem instantiate_return_finds_own_original_recipe {f : File} {s : Scheme} (p : Assignment)
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    {i : Nat} {r : RecBinder} (written : OriginRec f i r) :
    (instantiate s p (returned i)).1 = returnAt p i r := by
  have nr : returned i ≠ receiverType s.originalPrefix.callOwner := by
    simp only [returned,receiverType]; omega
  have ni : returned i ≠ itemType s.originalPrefix.callOwner := by
    simp only [returned,itemType]; omega
  have dv : returned i / 4 = i := by simp [returned]
  have md : returned i % 4 = 0 := by simp [returned]
  simp [instantiate,instantiateValue,nr,ni,dv,md,roster_lookup_finds_the_own_binder roster written] <;> rfl

theorem instantiate_rhs_uses_own_return_before_writes {f : File} {s : Scheme} (p : Assignment)
    (roster : ∀ i r, (i,r) ∈ s.recs ↔ OriginRec f i r)
    {i : Nat} {r : RecBinder} (written : OriginRec f i r) :
    (instantiate s p (rhsType i)).1 =
      CommonNominalFullCarrier.record (labelKey r.field) (returnAt p i r) .emptyRecord := by
  have nr : rhsType i ≠ receiverType s.originalPrefix.callOwner := by
    simp only [rhsType,receiverType]; omega
  have ni : rhsType i ≠ itemType s.originalPrefix.callOwner := by
    simp only [rhsType,itemType]; omega
  have dv : rhsType i / 4 = i := by simp only [rhsType]; omega
  have md : rhsType i % 4 = 1 := by simp only [rhsType]; omega
  simp [instantiate,instantiateValue,nr,ni,dv,md,roster_lookup_finds_the_own_binder roster written] <;> rfl

theorem active_alias_uses_the_same_item_recipe {f : File} {q : Nat} {c : Call}
    {item : ItemOrigin} (sc : SyntaxScope f) (itemRead : ExactItemRead f q c item)
    {i : Nat} {r : RecBinder} {n : String} {a : Nat}
    (origin : OriginRec f i r) (op : c.operand = .recCall n a) (nameEq : r.name = n) :
    item = .recursive i r := by
  cases item with
  | named j b t =>
    have conflict := itemRead.1.symm.trans op
    cases conflict
  | recursive j rr =>
    obtain ⟨written,_,b,got⟩ := itemRead
    have names : rr.name = n := (SurfaceA1Goal570.Operand.recCall.inj (got.symm.trans op)).1
    have eq := written_recursive_name_has_only_one_position sc written origin (names.trans nameEq.symm)
    subst j
    rw [rec_at_position_has_a_unique_binder written origin]

theorem active_literal_uses_the_same_enum_recipe {f : File} {q : Nat} {c : Call}
    {item : ItemOrigin} (sc : SyntaxScope f) (itemRead : ExactItemRead f q c item)
    {i : Nat} {n t : String} (op : c.operand = .variant n t)
    (loc : atStmt f i = some (.enum n t)) : item = .named i n t := by
  cases item with
  | recursive j r =>
    obtain ⟨_,_,a,got⟩ := itemRead
    exact SurfaceA1Goal570.Operand.noConfusion (got.symm.trans op)
  | named j name tag =>
    obtain ⟨head,atJ⟩ := itemRead
    obtain ⟨rfl,rfl⟩ := SurfaceA1Goal570.Operand.variant.inj (head.symm.trans op)
    rw [written_enum_name_has_only_one_position sc atJ loc]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.S4
