import Yulang.GeneralDeclarativeI65I74SurfaceEnumRootRosterGoal586
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoutingSupply584

/-! Position-only executable supply for the enum lane: obtain the actual
enum without assuming a where, and recover each real where from its own
parent on exactly the same stages. No enum election is performed here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584 (exact_same_role_written_where_supplies_its_own_lexical_receipt)

theorem the_actual_enum_source_has_a_physical_read_even_without_where
    {f : File} {q : Nat} {c : Call} {t : Tape} {name tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (ht : ExactTape f q c t)
    (written : c.item.value = .variant name tag) :
    ∃ p st v, Lower576.lower t = some p ∧ ExactPrefix f q c t p ∧ Lower578.lower t = some st ∧
      ExactStage f q c p st ∧ readEnumOperand p = some v ∧
      WrittenItem f q c (.writtenEnum v.enumSource name tag) ∧ EnumAt f v.enumSource name tag ∧
      v.rawOrdinal = 1 ∧ v.slot = itemType q ∧ v.constructorKey = key v.enumSource ∧
      p.equations[0]? = some (RootRow q) ∧ p.equations[1]? = some (NamedItemRow q v.enumSource) := by
  obtain ⟨p,st,lp,ep,ls,es⟩ := Lower578.exact_lower_of_source sc ca ht
  have fromOrigin : p = Lower576.fromOrigin f q c p.call.item := by
    have writtenLower := lp
    rw [Coherence576.lower_exact_tape_read_formula ht] at writtenLower
    obtain ⟨a,_,rfl⟩ := Option.map_eq_some_iff.mp writtenLower
    rfl
  have item := ep.exactOccurrence.itemOrigin
  cases hi : p.call.item with
  | earlierReturn i n par arg => simp [hi,WrittenItem,written] at item
  | writtenEnum i n ttag =>
    rw [hi] at item
    have hp : name = n ∧ tag = ttag ∧ EnumAt f i name tag ∧ SourceItem f c.item.value (.inl i) := by
      simpa [WrittenItem,written] using item
    obtain ⟨rfl,rfl,located,_⟩ := hp
    have enumReads : readEnumOperand p = some ⟨i,itemType q,1,key i⟩ := by
      rw [fromOrigin,hi]
      exact written_enum_operand_is_read_from_original_lowering sc item
    exact ⟨p,st,_,lp,ep,ls,es,enumReads,item,located,rfl,rfl,rfl,
      (Complete580.first_receiver_of_actual_prefix ht lp).1,(enum_receipt_replays enumReads).2.2.2.2⟩

def findOriginalEnumParent (rows : List Receipt) (ord src : Nat) : Option Receipt :=
  rows.find? fun x => x.parent.registryOrdinal == ord && x.parent.source == src

theorem same_original_enum_parent_selects_its_own_literal_typed_child
    {f : File} {q root ord : Nat} {c : Call} {t : Tape} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {orig : RegistryReceipt} {cl : Located Clause} {v : EnumRead}
    (sc : SyntaxScope f) (ca : CallAt f q c) (rt : RootRole f c root rn)
    (emit : Emit574.emit f q = some t) (lp : Lower576.lower t = some p)
    (ls : Lower578.lower t = some st) (es : ExactStage f q c p st)
    (enum : c.item.value = .variant name tag) (ev : readEnumOperand p = some v)
    (row : st.registry[ord]? = some orig) (role : orig.declaration.role = key root)
    (literal : orig.whereClause = some cl) :
    ∃ (xs : List Receipt) (x : Receipt), read t = some xs ∧ atStages p st = some xs ∧
      findOriginalEnumParent xs ord orig.source = some x ∧ Original f q c x ∧
      x.parent.registryOrdinal = ord ∧ x.parent.source = orig.source ∧
      x.parent.clauseSpan = cl.span ∧ x.parentRole = key root ∧
      TypedWhereLink sourceClassifier f q c p x v name tag := by
  obtain ⟨x,isOriginal,ordEq,srcEq,byteEq,roleEq⟩ :=
    exact_same_role_written_where_supplies_its_own_lexical_receipt sc rt es row role literal
  obtain ⟨t',p',st',ys,v',e0,_,p0,_,s0,_,fromStage,xMem,readV,typed⟩ :=
    actual_where_join_uses_exact_source_types_and_positions f q c x name tag sc ca isOriginal enum
  have tEq := Option.some.inj (e0.symm.trans emit)
  subst t'
  have pEq := Option.some.inj (p0.symm.trans lp)
  have sEq := Option.some.inj (s0.symm.trans ls)
  subst p'
  subst st'
  have vEq := Option.some.inj (readV.symm.trans ev)
  subst v'
  obtain ⟨t0,xs,e1,_,total,correct⟩ := Complete580.every_actual_source_has_exact_position_readback f q c sc ca
  have tEq := Option.some.inj (e1.symm.trans emit)
  subst t0
  have exactStage : atStages p st = some xs := by simpa [read,lp,ls] using total
  have sameRows := Option.some.inj (exactStage.symm.trans fromStage)
  subst ys
  have found : findOriginalEnumParent xs ord orig.source = some x := by
    cases h : findOriginalEnumParent xs ord orig.source with
    | none =>
      have no := List.find?_eq_none.mp h x xMem
      simp [ordEq,srcEq] at no
    | some u =>
      have existsU : u ∈ xs := List.mem_of_find?_eq_some h
      have uOrd : u.parent.registryOrdinal = ord := by
        have k := List.find?_some h
        simpa using (Bool.and_eq_true_iff.mp k).1
      have same := original_functional_at_registry_ordinal sc ((correct u).mp existsU)
        isOriginal (uOrd.trans ordEq.symm)
      exact congrArg some same
  exact ⟨xs,x,total,exactStage,found,isOriginal,ordEq,srcEq,byteEq,roleEq,typed⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
