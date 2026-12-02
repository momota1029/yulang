import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootCompleteness585
import Yulang.GeneralDeclarativeI65I74SurfaceS3NominalWhereFrame580

/-! Membership in the *complete* reached list is equivalent to a
solved observation from an independently written source where. Two
parents sharing a child may not mask one another or coalesce their
original locations. This is still a local ordinary route. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583
open S3.NominalWhere579 (written_method_role_exact)

theorem reached_inventory_contains_exactly_all_original_solved_wheres
    {f : File} {q root : Nat} {c : Call} {n : String} {p : TypedPrefix}
    {st : Stage} {a : ValueComponent} {s : Scheme} {rows : List Row}
    (sc : SyntaxScope f) (rt : RootRole f c root n) (es : ExactStage f q c p st)
    (order : rows.map rowAddress = registryAddresses root st)
    (original : ∀ x ∈ rows, OriginalRow f q c root p st a s x) (b : Probe) :
    b ∈ rows.filterMap reached ↔ WrittenProbe f q c a s b := by
  constructor
  · intro h
    obtain ⟨x,atX,found⟩ := List.mem_filterMap.mp h
    obtain ⟨_,_,_,_,_,_,_,_,_,mark⟩ := original x atX
    cases x with
    | mk j src role recv point m =>
      cases m with
      | unconfirmed => contradiction
      | namedMismatch => contradiction
      | captureReady => contradiction
      | reachedK2 v =>
        have hEq : v = b := Option.some.inj found
        subst v
        exact mark.2.2.2.1
  · intro bproof
    let w := b.receipt.parent
    obtain ⟨d,cl,loc,wc,_,_,hd,_⟩ := bproof.1.1
    obtain ⟨rg,atRow,src,_,_,_⟩ := Boundary577.original_ordinal_is_covered es loc
    obtain ⟨rg',atRow',_,roleKey,_,_,_⟩ :=
      S3.NominalWhere579.Frame580.exact_registry_shape_of_receipt sc es bproof.1
    have same : rg' = rg := Option.some.inj (atRow'.symm.trans atRow)
    subst rg'
    obtain ⟨d',k,_,roleAt,_,parentKey⟩ := bproof.1.2.1
    have hm := written_method_role_exact.mpr roleAt
    rw [rt] at hm
    have kRoot : k = root := congrArg Prod.fst (List.mem_singleton.mp hm)
    have rRole : rg.declaration.role = key root :=
      roleKey.trans (parentKey.trans (congrArg key kRoot))
    have address : (w.registryOrdinal,w.source) ∈ registryAddresses root st := by
      unfold registryAddresses
      exact List.mem_filterMap.mpr
        ⟨(rg,w.registryOrdinal),List.mem_zipIdx_iff_getElem?.mpr atRow,by simp [rRole,src,w]⟩
    rw [←order] at address
    obtain ⟨x,atX,addr⟩ := List.mem_map.mp address
    have j : x.ordinal = w.registryOrdinal := congrArg Prod.fst addr
    have i : x.source = w.source := congrArg Prod.snd addr
    have xProof := original x atX
    have cert := every_original_routed_row_is_confirmed sc es xProof
    obtain ⟨_,actual,_,actualAt,_,_,_,_,_,mark⟩ := xProof
    rw [j,i] at actualAt
    have identities : actual = d := (Prod.mk.inj (Option.some.inj (actualAt.symm.trans loc))).1
    subst actual
    refine List.mem_filterMap.mpr ⟨x,atX,?_⟩
    cases hx : x.mark with
    | unconfirmed => simp [hx,confirmed] at cert
    | namedMismatch =>
      rw [hx] at mark
      obtain ⟨_,_,namedHead⟩ := mark
      rw [hd] at namedHead
      contradiction
    | captureReady =>
      rw [hx] at mark
      rw [wc] at mark
      exact False.elim (by have v := mark.2.2.1; contradiction)
    | reachedK2 candidate =>
      rw [hx] at mark
      have cproof := mark.2.2.2.1
      have cOrd := mark.2.2.2.2.1
      have sameProbe := probes_with_the_same_original_parent_ordinal_are_equal sc cproof bproof
        (cOrd.trans j)
      subst candidate
      cases x
      cases hx
      rfl

theorem every_written_probe_occurs_in_the_reported_local_reached_list
    {f : File} {q root : Nat} {c : Call} {n : String} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (sc : SyntaxScope f) (ca : CallAt f q c) (emit : Emit574.emit f q = some t)
    (rt : RootRole f c root n) (raw : WrittenPayload f q c t p r)
    {b : Probe} (bproof : WrittenProbe f q c (componentOfPrefix p r) (fromKnownCache (componentOfPrefix p r)) b) :
    ∃ (out : Routing) (probes : List Probe), routeWrittenSolvedRoot t = some out ∧
      out.outcome = .reachedK2 probes ∧ b ∈ probes := by
  obtain ⟨a,s,st,_,out,route,infer,_,es,_,_,_,order,rows,fits⟩ :=
    actual_written_root_routes_exactly sc ca emit rt raw
  have exactSol := Option.some.inj (infer.symm.trans (written_source_executes_the_real_solver raw))
  cases exactSol
  have found := (reached_inventory_contains_exactly_all_original_solved_wheres sc rt es order rows b).mpr bproof
  cases h : out.outcome with
  | reachedK2 bs =>
    rw [h] at fits
    exact ⟨out,bs,route,h,fits.1.symm ▸ found⟩
  | uniqueWhereFree j =>
    rw [h] at fits
    rw [fits.1] at found
    exact False.elim (List.not_mem_nil found)
  | noPositiveVerdict =>
    rw [h] at fits
    rw [fits.1] at found
    exact False.elim (List.not_mem_nil found)

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
