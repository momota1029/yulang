import Yulang.GeneralDeclarativeI65I74G13ExactChecker527

namespace Yulang.GeneralDeclarativeI65.I72.OriginalCenters527

variable {Arg : Type}

def AllFirstCenterAgreements527 (center : Arg → Nat) (bs : List Nat) (args : List Arg)
    (eqv : Nat → Nat → Prop) : Prop :=
  ∀ (n i j : Nat) (a b : Arg),
    firstOriginalIndex527 bs n = some i →
    bs[j]? = some n →
    args[i]? = some a →
    args[j]? = some b →
    eqv (center b) (center a)

theorem exactly_the_receipts_force_every_source_center_to_its_own_first_equivalence_class527
    {center : Arg → Nat} {bs : List Nat} {args : List Arg} {rows : List CenterReceipt527}
    (exactRows : ExactCenterTape527 center bs args rows) (eqv : Nat → Nat → Prop)
    (refl : ∀ a, eqv a a) :
    (∀ r ∈ rows, eqv r.laterCenter r.firstCenter) ↔ AllFirstCenterAgreements527 center bs args eqv := by
  constructor
  · intro all n i j a b first named ca cb
    obtain ⟨ni,prior⟩ := (first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mp first
    by_cases same : center a = center b
    · rw [same]; exact refl _
    · have lt : i < j := by
        apply Nat.lt_of_le_of_ne
        · apply Nat.le_of_not_gt
          exact fun early => prior j early named
        · intro ij
          subst j
          cases Option.some.inj (ca.symm.trans cb)
          exact same rfl
      let receipt : CenterReceipt527 := ⟨n,i,j,center a,center b⟩
      exact all receipt ((exactRows.2 receipt).mpr
        ⟨lt,ni,named,prior,a,b,ca,cb,rfl,rfl,same⟩)
  · intro all r present
    obtain ⟨_,ni,nj,prior,a,b,ca,cb,za,zb,_⟩ := (exactRows.2 r).mp present
    rw [←za,←zb]
    exact all r.binder r.first r.later a b
      ((first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mpr ⟨ni,prior⟩) nj ca cb

theorem original_first_exists_inside_the_actual_arguments527
    (bs : List Nat) (args : List Arg) (arity : bs.length = args.length)
    (n j : Nat) (named : bs[j]? = some n) :
    ∃ i a, firstOriginalIndex527 bs n = some i ∧ args[i]? = some a := by
  have nIn := List.mem_of_getElem? named
  let i := bs.findIdx (· == n)
  have first : firstOriginalIndex527 bs n = some i :=
    List.findIdx?_eq_some_of_exists (xs := bs) (p := (· == n)) ⟨n,nIn,by simp⟩
  have original := ((first_index_reads_an_actual_source_name_and_checks_every_earlier_position527 ..).mp first).1
  obtain ⟨before,_⟩ := List.getElem?_eq_some_iff.mp original
  have b : i < args.length := arity ▸ before
  exact ⟨i,args[i],first,List.getElem?_eq_getElem b⟩

theorem every_two_original_occurrences_with_the_same_binder_have_equivalent_actual_centers527
    {center : Arg → Nat} {bs : List Nat} {args : List Arg} (arity : bs.length = args.length)
    {eqv : Nat → Nat → Prop} (symmetric : ∀ a b, eqv a b → eqv b a)
    (transitive : ∀ a b c, eqv a b → eqv b c → eqv a c)
    (all : AllFirstCenterAgreements527 center bs args eqv)
    {j k n : Nat} {x y : Arg}
    (nj : bs[j]? = some n) (nk : bs[k]? = some n)
    (xj : args[j]? = some x) (yk : args[k]? = some y) :
    eqv (center x) (center y) := by
  obtain ⟨i,a,first,actual⟩ := original_first_exists_inside_the_actual_arguments527 bs args arity n j nj
  exact transitive _ _ _ (all n i j a x first nj actual xj)
    (symmetric _ _ (all n i k a y first nk actual yk))

end Yulang.GeneralDeclarativeI65.I72.OriginalCenters527
