import Yulang.I145LedgerEliminateC697

/-! Exact inverse for semantic subtraction and the fixed-arity limitation of
replacing its left adjoint's additive constant by a single authored name.
A failure of this replacement is not a proof of global non-principality. -/
namespace Yulang.I145.C697.Tail

open Common CommonSignedRows

def allHandled (keys : List Nat) : Row := Capturable keys

theorem residual_iff_join (keys : List Nat) (source upper : Row) :
    rowLe (commonResidual keys source) upper ↔ rowLe source (rowJoin (allHandled keys) upper) := by
  constructor
  · intro bound p found
    by_cases removes : Capturable keys p
    · exact .inl removes
    · exact .inr (bound p ⟨found,removes⟩)
  · intro bound p found
    exact (bound p found.1).elim (fun cap => False.elim (found.2 cap)) id

def fixedArity (n : Nat) (r : Row) : Prop :=
  ∀ p, r p → p.2.length = n

theorem replicate_of_all_equivalent {α : Type} (l : List α) (x : α)
    (uniform : ∀ a ∈ l, a = x) : l = List.replicate l.length x := by
  induction l with
  | nil => rfl
  | cons a as ih =>
    have hd := uniform a List.mem_cons_self
    have tl := ih (fun v h => uniform v (.tail _ h))
    conv => lhs; rw [hd,tl]
    rfl

theorem raw_length (n key : Nat) :
    (encodeOccurrence (Directed.raw (n := n) key)).2 = List.replicate n 0 := by
  have e : (encodeOccurrence (Directed.raw (n := n) key)).2 =
      List.replicate (encodeOccurrence (Directed.raw (n := n) key)).2.length 0 :=
    replicate_of_all_equivalent _ _ (by
      intro a mem
      change a ∈ List.ofFn (Directed.raw (n := n) key).weights at mem
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp mem
      rfl)
  simpa only [encodeOccurrence,List.length_ofFn] using e

theorem capturable_at_fixed_arity (n key : Nat) (p : Occurrence) (size : p.2.length = n) :
    Capturable [key] p ↔ embedRow [Directed.raw (n := n) key] p := by
  constructor
  · intro hit
    refine ⟨_,List.mem_cons_self,?_⟩
    apply Prod.ext
    · exact (List.mem_singleton.mp hit.1).symm
    · rw [raw_length,← size]
      exact (replicate_of_all_equivalent p.2 0 hit.2).symm
  · rintro ⟨raw,present,rfl⟩
    obtain rfl := List.mem_singleton.mp present
    exact (Yulang.I145.C697.Named.raw_captures [key] n key).mpr List.mem_cons_self

theorem finite_name_exact (n op : Nat) (r upper : Row) (rank : fixedArity n r) :
    rowLe (commonResidual [op] r) upper ↔ rowLe r (rowJoin (embedRow [Directed.raw (n := n) op]) upper) := by
  rw [residual_iff_join]
  exact ⟨fun le p h => (le p h).imp (fun hc => (capturable_at_fixed_arity n op p (rank p h)).mp hc) id,
    fun le p h => (le p h).imp (fun hc => (capturable_at_fixed_arity n op p (rank p h)).mpr hc) id⟩

def extraRank (arity key : Nat) : Occurrence :=
  (key,List.replicate (arity+1) 0)

def singleton (p : Occurrence) : Row := fun x => x = p

theorem extraRank_removed (arity key : Nat) :
    rowLe (commonResidual [key] (singleton (extraRank arity key))) rowEmpty := by
  rintro p ⟨eq,denied⟩
  change p = extraRank arity key at eq
  subst p
  apply denied
  exact ⟨List.mem_cons_self,fun w hw => List.eq_of_mem_replicate hw⟩

theorem extraRank_not_raw_name (arity key : Nat) :
    ¬ rowLe (singleton (extraRank arity key)) (rowJoin (embedRow [Directed.raw (n := arity) key]) rowEmpty) := by
  intro wrong
  have hit : embedRow [Directed.raw (n := arity) key] (extraRank arity key) :=
    (wrong _ rfl).elim id False.elim
  have same := embedRow_coordinate_length _ _ hit
  simp [extraRank] at same

theorem one_raw_name_not_general (arity key : Nat) :
    ¬ ∀ r upper, rowLe (commonResidual [key] r) upper ↔
      rowLe r (rowJoin (embedRow [Directed.raw (n := arity) key]) upper) :=
  fun all => extraRank_not_raw_name arity key
    ((all _ _).mp (extraRank_removed arity key))

end Yulang.I145.C697.Tail
