import Yulang.GeneralDeclarativeI65I74SurfaceEnumStageWire587

/-! Exact literal finite fields returned by the selected-stage reader.
They are stronger than checking just the selected node or the final
dictionary. This theorem makes no claim about a raw File-level gate. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586

theorem enum_stage_wire_preserves_all_ordered_fields
    {st : Stage} {out : EnumRouting} {sel : Election} {wire : SurfaceWire}
    (read : enumWireAt587 st out sel = some wire) :
    wire.rootOrdinal = sel.rootOrdinal ∧ wire.childOrdinal = sel.childOrdinal ∧
    wire.receiverRowOrdinal = 0 ∧ wire.rawAddresses = st.equationSeeds.map RawEquationSeed.ordinal ∧
    wire.rootMarks = out.rows.map readEnumMark587 ∧ wire.steps = [] ∧
    match sel.childOrdinal with
    | none => wire.childMarks = []
    | some j => ∃ row ∈ out.rows, ∃ b : ChildRows,
        row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable (some j) ∧ row.child = some b ∧
        wire.childMarks = b.rows.map enumChildMark587 := by
  cases ch : sel.childOrdinal with
  | none =>
    have e : (⟨sel.rootOrdinal,sel.childOrdinal,0,st.equationSeeds.map RawEquationSeed.ordinal,
         out.rows.map readEnumMark587,[],[]⟩ : SurfaceWire) = wire :=
      Option.some.inj (by simpa only [enumWireAt587,ch,bind,pure,Option.bind_some] using read)
    subst wire
    simp [ch]
  | some j =>
    cases found : findElectedEnumRow587 out.rows sel with
    | none => simp [enumWireAt587,ch,found] at read
    | some row =>
      cases child : row.child with
      | none => simp [enumWireAt587,ch,found,child] at read
      | some b =>
        let expected : SurfaceWire :=
          ⟨sel.rootOrdinal,sel.childOrdinal,0,st.equationSeeds.map RawEquationSeed.ordinal,
            out.rows.map readEnumMark587,b.rows.map enumChildMark587,[]⟩
        have run : enumWireAt587 st out sel = some expected := by
          simp [enumWireAt587,ch,found,child,expected]
        have e := Option.some.inj (read.symm.trans run)
        subst wire
        have matchKeys : row.ordinal = sel.rootOrdinal ∧ row.offer = .applicable (some j) := by
          simpa [ch] using List.find?_some found
        have mem := List.mem_of_find?_eq_some found
        exact ⟨rfl,ch,rfl,rfl,rfl,rfl,by
          exact ⟨row,mem,b,matchKeys.1,matchKeys.2,child,rfl⟩⟩

theorem ids_of_same_original_election_are_unique
    {f : File} {sel : Election} {d1 d2 : CommonRoleOutermostResolver.Dictionary}
    (a : Ids f sel d1) (b : Ids f sel d2) : d1 = d2 := by
  obtain ⟨s,p,atP,a⟩ := a
  obtain ⟨s',p',atP',b⟩ := b
  have sr : s = s' := congrArg Prod.snd (Option.some.inj (atP.symm.trans atP'))
  subst s'
  cases ch : sel.childOrdinal with
  | none =>
    rw [ch] at a b
    exact a.trans b.symm
  | some j =>
    rw [ch] at a b
    obtain ⟨i,k,atK,e⟩ := a
    obtain ⟨i',k',atK',e'⟩ := b
    have leaf : i = i' := congrArg Prod.snd (Option.some.inj (atK.symm.trans atK'))
    subst i'
    exact e.trans e'.symm

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
