import Yulang.GeneralDeclarativeI65I74SurfaceEnumSelectedChild587

/-! Local wire readback from the selected actual stage. The caller
here is an already authenticated enum route; this is not the frozen
File maker/checker. The child markers stay with the winning parent. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
namespace EnumRoster586
open RecursivePrincipal582.RootRouting584
  (physical_raw_addresses_of_original_equation_seeds_are_valid)
open RawHandoff578 (atWrittenRoot)
open InputCoordinates475 (rawAt registryAt)

def enumWireAt587 (st : Stage) (out : EnumRouting) (sel : Election) : Option SurfaceWire := do
  let marks ← match sel.childOrdinal with
    | none => some []
    | some _ => do
      let root ← findElectedEnumRow587 out.rows sel
      let child ← root.child
      pure (child.rows.map enumChildMark587)
  pure ⟨sel.rootOrdinal,sel.childOrdinal,0,st.equationSeeds.map RawEquationSeed.ordinal,
    out.rows.map readEnumMark587,marks,[]⟩

theorem actual_registry_read_is_full_problem_read587
    {f : File} {q root j : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {row : RegistryReceipt}
    (es : ExactStage f q c p st) (atRow : st.registry[j]? = some row) :
    (registryAt (atWrittenRoot p st root))[j]? = some row.declaration := by
  change st.bundle.declarations[j]? = some row.declaration
  simp [es.bundleDeclarations,atRow]

theorem actual_enum_stage_produces_independent_report_and_wire
    {f : File} {q root : Nat} {c : Call} {t : Tape} {rn name tag : String}
    {p : TypedPrefix} {st : Stage} {out : EnumRouting} {sel : Election}
    (sc : SyntaxScope f) (rt : RootRole f c root rn)
    (pf : ExactPrefix f q c t p) (es : ExactStage f q c p st)
    (enumAt : EnumAt f out.item.enumSource name tag)
    (sourceItem : SourceItem f c.item.value (.inl out.item.enumSource))
    (first : p.equations[0]? = some (RootRow q))
    (order : out.rows.map rootAddress = RecursivePrincipal582.RootRouting584.registryAddresses root st)
    (each : ∀ r ∈ out.rows, ExactEnumRow f q c root p st out.item name tag r)
    (elected : electFromEnumRows out.rows = some sel) (independent : Selects f c sel) :
    ∃ rep wire, enumBodiesAt587 p st sel = some rep ∧ enumWireAt587 st out sel = some wire ∧
      ExactSelectedReport f c sel rep.dictionary rep ∧ ReadsProblem (atWrittenRoot p st root) q rep wire ∧
      ReadsMarks f c sel wire := by
  obtain ⟨rep,readBody,original⟩ := actual_enum_election_reads_both_original_bodies
    pf es enumAt each elected independent
  obtain ⟨row,found,rowMem,ord,offer⟩ := findElectedEnumRow587_exact elected
  have rowExact := each row rowMem
  have rootMarks := all_actual_enum_root_marks_have_independent_meaning sc rt es each
  have visible := actual_enum_root_marks_cover_every_visible_ordinal_in_order es order
  have raw := physical_raw_addresses_of_original_equation_seeds_are_valid (root := root) es
  let w : List (Nat × CandidateMark) → SurfaceWire := fun cm =>
    ⟨sel.rootOrdinal,sel.childOrdinal,0,st.equationSeeds.map RawEquationSeed.ordinal,out.rows.map readEnumMark587,cm,[]⟩
  cases ch : sel.childOrdinal with
  | none =>
    obtain ⟨rg,d,loc,atD,src,role,_,srcOffer,_⟩ := rowExact
    have e : sourceOffer f (.inl out.item.enumSource) d = .applicable none := by
      rw [←srcOffer,offer,ch]
    have wh := original_applicable_offer_has_just_its_actual_where e
    obtain ⟨d',atD',decl,_,orig⟩ := es.exactRegistry row.ordinal rg loc
    rw [src] at atD' decl
    have same : d' = d := (Prod.mk.inj (Option.some.inj (atD'.symm.trans atD))).1
    subst d'
    have req := decl.2.2.2.1
    unfold RequirementsOf at req
    have empty : d.prereq = none := wh
    rw [empty] at req
    have absent := orig.trans empty
    rw [ord] at loc
    let just : SelectedReport := ⟨p.call.callSpan,.node (key rg.source) [],
      ⟨rg.source,sel.rootOrdinal,rg.rhs⟩,none,[]⟩
    have canon : enumBodiesAt587 p st sel = some just := by
      simp [enumBodiesAt587,loc,absent,ch,just]
    have eq := Option.some.inj (readBody.symm.trans canon)
    subst rep
    refine ⟨just,w [],canon,by simp [enumWireAt587,ch,w],original,?_,?_⟩
    · refine ⟨first,raw,visible,rg.declaration,actual_registry_read_is_full_problem_read587 es loc,?_,role,rfl,?_⟩
      · simpa only [just,src] using decl.1
      · simp [w,just,ch,req]
    · exact ⟨root,rn,.inl out.item.enumSource,rt,sourceItem,rootMarks,by simp [w,ch]⟩
  | some j =>
    have selected : row.offer = .applicable (some j) := offer.trans (congrArg Offer.applicable ch)
    obtain ⟨rg,d,cl,b,childRole,loc,atD,src,role,clause,actual,packet,req,_,childVisible,childMarks,
      leaf,lg,leafSrc,leafAt,leafLoc,leafSource,leafId,leafRole⟩ :=
      selected_enum_child_carries_every_literal_role_mark sc es enumAt rowExact selected
    rw [ord] at loc atD
    let just : SelectedReport := ⟨p.call.callSpan,.node (key rg.source) [.node (key lg.source) []],
      ⟨rg.source,sel.rootOrdinal,rg.rhs⟩,some (0,cl.span,⟨lg.source,j,lg.rhs⟩),[]⟩
    have canon : enumBodiesAt587 p st sel = some just := by
      simp [enumBodiesAt587,loc,clause,ch,leafLoc,just]
    have eq := Option.some.inj (readBody.symm.trans canon)
    subst rep
    have readWire : enumWireAt587 st out sel = some (w (b.rows.map enumChildMark587)) := by
      simp [enumWireAt587,ch,found,packet,w]
    refine ⟨just,w (b.rows.map enumChildMark587),canon,readWire,original,?_,?_⟩
    · refine ⟨first,raw,visible,rg.declaration,actual_registry_read_is_full_problem_read587 es loc,?_,role,rfl,?_⟩
      · exact (es.exactRegistry sel.rootOrdinal rg loc).choose_spec.2.1.1
      · simp only [just,w,ch]
        refine ⟨_,lg.declaration,req,rfl,actual_registry_read_is_full_problem_read587 es leafLoc,leafRole,?_,by trivial,childVisible⟩
        simpa only [leafSource] using leafId
    · refine ⟨root,rn,.inl out.item.enumSource,rt,sourceItem,rootMarks,?_⟩
      simp only [ch,w]
      exact ⟨row.source,d,cl,atD,actual,childMarks⟩

end EnumRoster586
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.NominalWhere579.Snapshot581
