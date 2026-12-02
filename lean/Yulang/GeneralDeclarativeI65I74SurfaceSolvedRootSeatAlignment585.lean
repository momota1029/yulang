import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootRoute585

/-! Recover the independent source roster, not just the candidate
names or an unordered set. This is an infrastructure lemma for the
later selection and selected-body boundary. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3 SolvedWhere583
open S3.NominalWhere579 (written_method_role_exact)

theorem registry_role_key_iff_written_role_name
    {f : File} {c : Call} {root src : Nat} {name : String} {d : Impl} {rg : RegistryReceipt}
    (sc : SyntaxScope f) (rt : RootRole f c root name)
    (row : RegistryRow f src d rg.declaration) :
    rg.declaration.role = key root ↔ d.roleName = name := by
  obtain ⟨k,loc,tag⟩ := row.2.1
  have orig : RoleAt f root name c.method := by
    apply written_method_role_exact.mp
    rw [rt]
    exact List.mem_cons_self
  constructor
  · intro matchKey
    have e : k = root := by
      have z := tag.symm.trans matchKey
      unfold key at z
      omega
    subst k
    obtain ⟨b,r,m,x⟩ := loc
    obtain ⟨b',r',m',y⟩ := orig
    exact (Statement.role.inj (Option.some.inj (x.symm.trans y))).1
  · intro nm
    have atK : DeclRoleAt f k name := ⟨d.method,nm ▸ loc⟩
    have same := Shell578.original_role_owner_unique sc atK ⟨c.method,orig⟩
    exact tag.trans (congrArg key same)

def offerAtAddress (f : File) (i : Nat) (address : Nat × Nat) : Option (Nat × Offer) :=
  ((registryOrigins f)[address.1]?).map (fun (d,_) => (address.1,sourceOffer f (.inr i) d))

theorem read_registry_addresses_is_the_exact_independent_offer_list
    {f : File} {q root i : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {name : String}
    (sc : SyntaxScope f) (rt : RootRole f c root name) (es : ExactStage f q c p st) :
    (registryAddresses root st).filterMap (offerAtAddress f i) = rootOffers f name (.inr i) := by
  let fromStage := fun (x : RegistryReceipt × Nat) =>
    if x.1.declaration.role = key root then offerAtAddress f i (x.2,x.1.source) else none
  let fromFile := fun (x : (Impl × Nat) × Nat) =>
    if x.1.1.roleName = name then some (x.2,sourceOffer f (.inr i) x.1.1) else none
  have eq : st.registry.zipIdx.map fromStage = (registryOrigins f).zipIdx.map fromFile := by
    apply List.ext_getElem?
    intro n
    simp only [List.getElem?_map,List.getElem?_zipIdx,Nat.zero_add]
    cases h : st.registry[n]? with
    | none =>
      have le := List.getElem?_eq_none_iff.mp h
      rw [es.registryLength] at le
      rw [List.getElem?_eq_none_iff.mpr le]
      rfl
    | some rg =>
      obtain ⟨d,loc,decl,_,_⟩ := es.exactRegistry n rg h
      have role := registry_role_key_iff_written_role_name sc rt decl
      change (registryOrigins f)[n]? = some (d,rg.source) at loc
      rw [loc]
      simp only [Option.map_some,fromStage,fromFile]
      by_cases k : rg.declaration.role = key root
      · simp [k,role.mp k,offerAtAddress,loc]
      · have ne : d.roleName ≠ name := fun e => k (role.mpr e)
        simp [k,ne]
  have joined := congrArg (List.filterMap id) eq
  simp only [List.filterMap_map] at joined
  change st.registry.zipIdx.filterMap fromStage = (registryOrigins f).zipIdx.filterMap fromFile at joined
  rw [registryAddresses,List.filterMap_filterMap]
  change _ = (registryOrigins f).zipIdx.filterMap fromFile
  rw [←joined]
  congr 1
  funext x
  obtain ⟨rg,j⟩ := x
  by_cases h : rg.declaration.role = key root <;> simp [fromStage,h]

def asIndependentOffer (r : Row) : Nat × Offer :=
  (r.ordinal,match r.mark with
    | .namedMismatch => .mismatch
    | .captureReady => .applicable none
    | _ => .unsettled)

theorem a_confirmed_row_reads_its_independent_offer
    {f : File} {q i root : Nat} {c : Call} {p : TypedPrefix} {st : Stage}
    {a : ValueComponent} {s : Scheme} {row : Row}
    (orig : OriginalRow f q c root p st a s row)
    (cert : confirmed row.mark = true) :
    offerAtAddress f i (rowAddress row) = some (asIndependentOffer row) := by
  obtain ⟨rg,d,_,loc,_,_,_,_,_,m⟩ := orig
  change (registryOrigins f)[row.ordinal]? = some (d,row.source) at loc
  cases tag : row.mark with
  | unconfirmed => simp [tag,confirmed] at cert
  | namedMismatch =>
    rw [tag] at m
    obtain ⟨_,n,h⟩ := m
    simp [offerAtAddress,rowAddress,asIndependentOffer,loc,sourceOffer,h,tag]
  | captureReady =>
    rw [tag] at m
    obtain ⟨_,⟨v,h⟩,wc,_⟩ := m
    simp [offerAtAddress,rowAddress,asIndependentOffer,loc,sourceOffer,h,wc,tag]
  | reachedK2 b =>
    rw [tag] at m
    obtain ⟨_,⟨v,h⟩,_,proof,ord,src,_,_⟩ := m
    obtain ⟨other,cl,at',wc,_,_,_,_⟩ := proof.1.1
    rw [ord,src] at at'
    change (registryOrigins f)[row.ordinal]? = some (other,row.source) at at'
    have equal : other = d := congrArg Prod.fst (Option.some.inj (at'.symm.trans loc))
    subst other
    simp [offerAtAddress,rowAddress,asIndependentOffer,loc,sourceOffer,h,wc,tag]

theorem confirmed_ordered_rows_are_exactly_the_written_offers
    {f : File} {q root i : Nat} {c : Call} {p : TypedPrefix} {st : Stage} {name : String}
    {a : ValueComponent} {s : Scheme} {rows : List Row}
    (sc : SyntaxScope f) (rt : RootRole f c root name) (es : ExactStage f q c p st)
    (order : rows.map rowAddress = registryAddresses root st)
    (orig : ∀ x ∈ rows, OriginalRow f q c root p st a s x)
    (cert : ∀ x ∈ rows, confirmed x.mark = true) :
    rows.map asIndependentOffer = rootOffers f name (.inr i) := by
  rw [← read_registry_addresses_is_the_exact_independent_offer_list sc rt es,←order,
    List.filterMap_map]
  have eq : rows.map (offerAtAddress f i ∘ rowAddress) =
      rows.map (fun x => some (asIndependentOffer x)) :=
    List.map_congr_left fun row mem => a_confirmed_row_reads_its_independent_offer (orig row mem) (cert row mem)
  have v := congrArg (List.filterMap id) eq
  simpa [List.filterMap_map] using v.symm

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
