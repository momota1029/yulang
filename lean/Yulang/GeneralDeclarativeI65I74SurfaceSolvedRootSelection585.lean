import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootSeatAlignment585

/-! Relate the solved recursive router to the fixed independent
positive-selection judgment. Old "unsettled" is not a K2 certificate.
A positive output supplies the exact source election without a caller
certificate. The converse below is conditional on all marks confirmed. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583 Raw576

theorem only_written_recursive_operand_is_the_same_original_owner
    {f : File} {q : Nat} {c : Call} {t : Tape} {p : TypedPrefix} {r : RecTyping}
    (sc : SyntaxScope f) (raw : WrittenPayload f q c t p r) :
    sourceItems f c.item.value = [.inr r.owner] := by
  obtain ⟨n,k,op,bind⟩ := raw.sourceOperand
  have h := raw.prefixExact.exactOccurrence.itemOrigin
  rw [bind] at h
  simp only [WrittenItem,op] at h
  obtain ⟨_,_,_,_,rb,atR,nm,_⟩ := h
  obtain ⟨s,get,tag⟩ := original_get_row atR
  have current : (r.owner,s,rb) ∈ recursiveRows f := recursiveRows_exact.mpr ⟨get,tag⟩
  have all : ∀ a ∈ recursiveRows f, a = (r.owner,s,rb) := by
    rintro ⟨j,ss,b⟩ mem
    have written := (original_rec_row.mpr ⟨ss,mem⟩ : RecAt f j b)
    have same := Coherence576.written_recursive_owner_unique sc written atR
    subst j
    obtain ⟨get',tag'⟩ := recursiveRows_exact.mp mem
    have e := Option.some.inj (get'.symm.trans get)
    subst ss
    have e' := Statement.recursive.inj (tag'.symm.trans tag)
    subst b
    rfl
  have only : recursiveRows f = [(r.owner,s,rb)] := by
    cases z : recursiveRows f with
    | nil => simp [z] at current
    | cons a as =>
      have head := all _ (z.symm ▸ List.mem_cons_self)
      subst a
      cases as with
      | nil => rfl
      | cons a allOthers =>
        have second := all _ (z.symm ▸ List.mem_cons_of_mem _ List.mem_cons_self)
        subst a
        have nodup := recursiveReceipts_nodup f
        simp [recursiveReceipts,z] at nodup
  have eq : sourceItems f (.recCall n k) =
      (recursiveRows f).filterMap (fun (i,_,b) => if b.name = n then some (.inr i) else none) := by
    unfold sourceItems recursiveRows
    rw [List.filterMap_filterMap]
    congr 1
    funext x
    obtain ⟨z,j⟩ := x
    cases h : z.value <;> simp [recursiveRowAt,h]
  rw [op,eq,only]
  simp [nm]

def electionOfOffer : Nat × Offer → Option Election := fun (j,a) =>
  match a with
  | .applicable child => some ⟨j,child⟩
  | _ => none

private theorem all_confirmed_without_reached_iff_no_unsettled
    (rows : List Row) (cert : ∀ x ∈ rows, confirmed x.mark = true) :
    ((rows.map asIndependentOffer).all
      (fun (_,a) => decide (a ≠ .unsettled))) = true ↔ rows.filterMap reached = [] := by
  rw [List.all_eq_true,List.filterMap_eq_nil_iff]
  constructor
  · intro h row mem
    have keep := h _ (List.mem_map.mpr ⟨row,mem,rfl⟩)
    cases row with
    | mk ord src role receiver point mark =>
      cases mark <;> simp [asIndependentOffer,reached] at keep ⊢
  · intro empty row mem
    obtain ⟨r,has,rfl⟩ := List.mem_map.mp mem
    have h := empty r has
    have good := cert r has
    cases r with
    | mk j src role receiver point mark =>
      cases mark <;> simp [asIndependentOffer,confirmed,reached] at good h ⊢

private theorem ready_ordinals_are_exactly_the_independent_positive_elections
    (rows : List Row) :
    (rows.map asIndependentOffer).filterMap electionOfOffer =
      (rows.filterMap ready).map (fun i => (⟨i,none⟩ : Election)) := by
  rw [List.filterMap_map,List.map_filterMap]
  congr 1
  funext x
  cases x with
  | mk j src role receiver point mark =>
    cases mark <;> rfl

theorem selected_source_iff_actual_unique_where_free_when_confirmed
    {f : File} {q root : Nat} {name : String} {c : Call} {t : Tape} {p : TypedPrefix}
    {r : RecTyping} {a : ValueComponent} {s : Scheme} {st : Stage}
    {out : Routing} {sel : Election}
    (sc : SyntaxScope f) (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (es : ExactStage f q c p st) (addrs : out.rows.map rowAddress = registryAddresses root st)
    (orig : ∀ x ∈ out.rows, OriginalRow f q c root p st a s x)
    (fits : OutcomeFits out.outcome out.rows)
    (cert : ∀ x ∈ out.rows, confirmed x.mark = true) :
    Selects f c sel ↔ ∃ j, sel = ⟨j,none⟩ ∧ out.outcome = .uniqueWhereFree j := by
  have offers := confirmed_ordered_rows_are_exactly_the_written_offers (i := r.owner) sc rt es addrs orig cert
  have items := only_written_recursive_operand_is_the_same_original_owner sc raw
  unfold Selects
  rw [rt,items]
  change ((rootOffers f name (.inr r.owner)).all (fun (_,a) => decide (a ≠ .unsettled))) = true ∧
    (rootOffers f name (.inr r.owner)).filterMap electionOfOffer = [sel] ↔ _
  rw [←offers,all_confirmed_without_reached_iff_no_unsettled out.rows cert,
    ready_ordinals_are_exactly_the_independent_positive_elections]
  constructor
  · rintro ⟨noHits,one⟩
    obtain ⟨j,readyOne,last⟩ := List.map_eq_singleton_iff.mp one
    refine ⟨j,last.symm,?_⟩
    cases h : out.outcome with
    | reachedK2 ps =>
      rw [h] at fits
      exact False.elim (fits.2 (fits.1.trans noHits))
    | uniqueWhereFree k =>
      rw [h] at fits
      have eq := List.cons.inj (fits.2.1.symm.trans readyOne)
      exact congrArg Outcome.uniqueWhereFree eq.1
    | noPositiveVerdict =>
      rw [h] at fits
      exact False.elim (fits.2 ⟨j,readyOne,cert⟩)
  · rintro ⟨j,rfl,h⟩
    rw [h] at fits
    exact ⟨fits.1,by simp [fits.2.1]⟩

/-- This direction does not assume any external confirmation. It
recovers every confirmation from the computed positive outcome. -/
theorem actual_positive_route_implies_independent_source_selection
    {f : File} {q root j : Nat} {name : String} {c : Call} {t : Tape}
    {p : TypedPrefix} {r : RecTyping} {out : Routing}
    (sc : SyntaxScope f) (ca : CallAt f q c) (em : Emit574.emit f q = some t)
    (rt : RootRole f c root name) (raw : WrittenPayload f q c t p r)
    (run : routeWrittenSolvedRoot t = some out) (pos : out.outcome = .uniqueWhereFree j) :
    Selects f c ⟨j,none⟩ := by
  obtain ⟨a,s,st,_,out0,r0,_,_,es,_,_,_,addrs,orig,fits⟩ :=
    actual_written_root_routes_exactly sc ca em rt raw
  have eq := Option.some.inj (run.symm.trans r0)
  subst out0
  have cert : ∀ x ∈ out.rows, confirmed x.mark = true := by
    rw [pos] at fits
    exact fits.2.2
  exact (selected_source_iff_actual_unique_where_free_when_confirmed sc rt raw es addrs orig fits cert).mpr
    ⟨j,rfl,pos⟩

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
