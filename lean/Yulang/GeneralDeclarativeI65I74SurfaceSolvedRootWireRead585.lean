import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootWireSupport585

/-! Read the finite positive wire fields from an actual stage and route.
This is a typed-stage lemma, not the next frozen checker from raw File. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583
open RawHandoff578 (atWrittenRoot)
open InputCoordinates475 (rawAt registryAt)

def readPositiveWire (st : Stage) (out : Routing) (j : Nat) : SurfaceWire :=
  ⟨j,none,0,st.equationSeeds.map RawEquationSeed.ordinal,out.rows.map readPositiveMark,[],[]⟩

theorem the_actual_selected_receipt_reads_the_same_stage_and_root
    {f : File} {q root j : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {st : Stage} {a : ValueComponent} {s : Scheme}
    {out : Routing} {rep : SelectedReport}
    (sc : SyntaxScope f) (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (es : ExactStage f q c p st)
    (addrs : out.rows.map rowAddress = registryAddresses root st)
    (orig : ∀ x ∈ out.rows, OriginalRow f q c root p st a s x)
    (fits : OutcomeFits out.outcome out.rows) (pos : out.outcome = .uniqueWhereFree j)
    (get : positiveReportAt p st j = some rep) :
    ReadsProblem (atWrittenRoot p st root) q rep (readPositiveWire st out j) ∧
      ReadsMarks f c ⟨j,none⟩ (readPositiveWire st out j) := by
  have first := (NominalWhere579.Complete580.first_receiver_of_actual_prefix raw.tape raw.executablePrefix).1
  have rawAddresses := physical_raw_addresses_of_original_equation_seeds_are_valid (root := root) es
  have markers := positive_rows_satisfy_the_independent_root_mark_meaning (i := r.owner) sc rt es orig fits pos
  have item : SourceItem f c.item.value (.inr r.owner) := by
    unfold SourceItem
    rw [only_written_recursive_operand_is_the_same_original_owner sc raw]
    exact List.mem_cons_self
  have keys : (out.rows.map readPositiveMark).map Prod.fst =
      VisibleOrdinals (atWrittenRoot p st root) (key root) := by
    have h : (out.rows.map readPositiveMark).map Prod.fst = (out.rows.map rowAddress).map Prod.fst := by
      simp only [List.map_map]
      rfl
    rw [h,addrs]
    exact original_addresses_project_to_all_visible_source_ordinals es
  refine ⟨⟨first,rawAddresses,keys,?_⟩,⟨root,name,.inr r.owner,rt,item,markers,rfl⟩⟩
  unfold positiveReportAt at get
  cases found : st.registry[j]? with
  | none => simp [found] at get
  | some row =>
    have confirmedRow : ∃ x ∈ out.rows, ready x = some j := by
      rw [pos] at fits
      exact List.mem_filterMap.mp (fits.2.1.symm ▸ List.mem_cons_self)
    obtain ⟨x,hx,hj⟩ := confirmedRow
    have xOrig := orig x hx
    cases x with
    | mk index src role recv point m =>
      cases m <;> try contradiction
      case captureReady =>
        have qj : index = j := Option.some.inj hj
        subst index
        obtain ⟨rr,d,rrSlot,loc,atSrc,hasRole,_,_,_,_,_,wc,_⟩ := xOrig
        have same : rr = row := Option.some.inj (rrSlot.symm.trans found)
        subst rr
        obtain ⟨other,origD,decl,_,clause⟩ := es.exactRegistry j row found
        have identity : other = d := by
          rw [atSrc] at origD
          exact (Prod.mk.inj (Option.some.inj (origD.symm.trans loc))).1
        subst other
        have noneWhere := clause.trans wc
        have produced := Option.some.inj (by simpa [found,noneWhere] using get)
        subst rep
        have body := decl.2.2.2.1
        unfold RequirementsOf at body
        rw [wc] at body
        have registry : (registryAt (atWrittenRoot p st root))[j]? = some row.declaration := by
          change st.bundle.declarations[j]? = some row.declaration
          simp [es.bundleDeclarations,found]
        exact ⟨row.declaration,registry,decl.1,hasRole,rfl,body,rfl⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
