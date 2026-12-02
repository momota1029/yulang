import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCompleteness585
import Yulang.GeneralDeclarativeI65I74SurfaceS3RawHandoff578

/-! Source-order and independent root-mark input for a later finite
positive wire. No final checker or supplied report is trusted here. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583
open RawHandoff578 (atWrittenRoot)
open InputCoordinates475 (rawAt registryAt)

theorem original_addresses_project_to_all_visible_source_ordinals
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    (exact : ExactStage f q c p st) :
    (registryAddresses root st).map Prod.fst =
      VisibleOrdinals (atWrittenRoot p st root) (key root) := by
  unfold registryAddresses VisibleOrdinals
  change _ = (st.bundle.declarations.zipIdx.filterMap
    (fun (decl,j) => if decl.role = key root then some j else none))
  rw [exact.bundleDeclarations,List.zipIdx_map,List.filterMap_map,List.map_filterMap]
  congr 1
  funext cell
  obtain ⟨r,j⟩ := cell
  by_cases h : r.declaration.role = key root <;> simp [h]

theorem independent_offer_at_one_ordinal_is_functional
    {f : File} {i ord src : Nat} {name : String} {d : Impl} {o : Offer}
    (atD : LookupImpl f ord src d) (named : d.roleName = name) :
    (ord,o) ∈ rootOffers f name (.inr i) ↔ o = sourceOffer f (.inr i) d := by
  constructor
  · intro mem
    obtain ⟨⟨⟨a,j⟩,k⟩,loc,out⟩ := List.mem_filterMap.mp mem
    have atA := List.mem_zipIdx_iff_getElem?.mp loc
    by_cases eq : a.roleName = name
    · have e : (k,sourceOffer f (.inr i) a) = (ord,o) :=
        Option.some.inj (by simpa only [rootOffers,eq,ite_true] using out)
      obtain ⟨rfl,offer⟩ := Prod.mk.inj e
      have same : a = d := (Prod.mk.inj (Option.some.inj (atA.symm.trans atD))).1
      subst a
      exact offer.symm
    · simp [eq] at out
  · intro e
    subst o
    exact List.mem_filterMap.mpr ⟨((d,src),ord),List.mem_zipIdx_iff_getElem?.mpr atD,by simp [named]⟩

def readPositiveMark (row : Row) : Nat × CandidateMark :=
  (row.ordinal,match row.mark with
    | .captureReady => .matched
    | .namedMismatch => .mismatch
    | _ => .blocked)

theorem positive_rows_satisfy_the_independent_root_mark_meaning
    {f : File} {q root i : Nat} {name : String} {c : Call} {p : TypedPrefix}
    {st : Stage} {a : ValueComponent} {s : Scheme} {out : Routing} {j : Nat}
    (sc : SyntaxScope f) (rt : RootRole f c root name)
    (es : ExactStage f q c p st)
    (orig : ∀ x ∈ out.rows, OriginalRow f q c root p st a s x)
    (fits : OutcomeFits out.outcome out.rows) (pos : out.outcome = .uniqueWhereFree j) :
    ∀ m ∈ out.rows.map readPositiveMark, RootMarkMeaning f name (.inr i) m.1 m.2 := by
  rw [pos] at fits
  intro m h
  obtain ⟨row,mem,rfl⟩ := List.mem_map.mp h
  have cert := fits.2.2 row mem
  have notReached := List.filterMap_eq_nil_iff.mp fits.1 row mem
  obtain ⟨rg,d,atRow,atFile,src,role,_,_,_,mark⟩ := orig row mem
  obtain ⟨other,atOther,actual,_,_⟩ := es.exactRegistry row.ordinal rg atRow
  rw [src] at atOther
  have eq : other = d := (Prod.mk.inj (Option.some.inj (atOther.symm.trans atFile))).1
  subst other
  have roleName := (registry_role_key_iff_written_role_name sc rt actual).mp role
  have lookup := fun o => independent_offer_at_one_ordinal_is_functional (i := i) (o := o) atFile roleName
  cases tag : row.mark with
  | unconfirmed => simp [tag,confirmed] at cert
  | reachedK2 b => cases row; cases tag; contradiction
  | namedMismatch =>
    rw [tag] at mark
    obtain ⟨_,n,head⟩ := mark
    simp only [readPositiveMark,tag,RootMarkMeaning,ReadRootSeat,ListCandidate]
    refine ⟨fun bad => ?_,?_⟩
    · have impossible := (lookup .unsettled).mp bad
      simp [sourceOffer,head] at impossible
    · rintro ⟨ch,bad⟩
      have impossible := (lookup (.applicable ch)).mp bad
      simp [sourceOffer,head] at impossible
  | captureReady =>
    rw [tag] at mark
    obtain ⟨_,⟨v,head⟩,wc,_⟩ := mark
    simp only [readPositiveMark,tag,RootMarkMeaning,ListCandidate]
    exact ⟨none,(lookup (.applicable none)).mpr (by simp [sourceOffer,head,wc])⟩

theorem physical_raw_addresses_of_original_equation_seeds_are_valid
    {f : File} {q root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    (exact : ExactStage f q c p st) :
    ∀ k ∈ st.equationSeeds.map RawEquationSeed.ordinal,
      k < (rawAt (atWrittenRoot p st root)).equations.length := by
  intro k mem
  obtain ⟨seed,atSeed,rfl⟩ := List.mem_map.mp mem
  have h := (exact.exactEquationSources seed atSeed).1
  exact (List.getElem?_eq_some_iff.mp h).choose

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
