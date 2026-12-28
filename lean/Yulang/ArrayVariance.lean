import Yulang.CommonDeclaredNominalVariance
import Yulang.CommonBoundCoalescing

/-! §4b.1. Transport along an authorized constructor edge. An unobserved
argument of a known phantom and an unknown variance have different meanings. -/
namespace Yulang.ArrayVariance
open CommonDeclaredNominalVariance CommonNominalHeads

def check (mode : Option Variance) := mode.getD .invariant

/-- Exactly the comparisons that work for every possible completion. -/
theorem unknown_iff (a b : Argument) :
    (check none).Rel a b ↔ ∀ v : Variance, v.Rel a b := by
  constructor
  · intro h v
    change a.Equivalent b at h
    cases v
    · exact h.1
    · exact h.2
    · exact h
    · trivial
  · exact fun h => h .invariant

structure Parameter where
  row : Bool
  mode : Variance
  deriving DecidableEq

abbrev Signature := List Parameter

/-- Metadata of a rule carrying the same parameters in the same order.
An ordinary cast with its own body does not use this gate. -/
def permits (edge : Bool) (src dst : Signature) : Bool := edge && decide (src = dst)

theorem permits_iff (edge : Bool) (src dst : Signature) :
    permits edge src dst = true ↔ edge = true ∧ src = dst := by
  simp [permits]

def modes (s : Signature) := s.map Parameter.mode

/-- After changing only the authorized outer name, use the ordinary demand
semantics for the target. No assumption about the actual type/row arguments. -/
def Transfer (edge : Bool) (src dst : Signature) (x y : Head) : Prop :=
  permits edge src dst ∧ x.arguments.length = src.length ∧
  Subtype (modes dst) { x with name := y.name } y

theorem transfer_iff (edge : Bool) (src dst : Signature) (x y : Head) :
    Transfer edge src dst x y ↔
      edge = true ∧ src = dst ∧ x.arguments.length = src.length ∧
      x.arguments.length = y.arguments.length ∧
      ∀ (i : Nat) (a b : Argument), x.arguments[i]? = some a → y.arguments[i]? = some b →
        (modeAt (modes src) i).Rel a b := by
  unfold Transfer
  rw [permits_iff, nominal_head_variance_exact]
  constructor
  · rintro ⟨⟨e,rfl⟩,n,_,k,r⟩
    exact ⟨e,rfl,n,k,r⟩
  · rintro ⟨e,rfl,n,k,r⟩
    exact ⟨⟨e,rfl⟩,n,rfl,k,r⟩

inductive Kind where
  | array | list
  deriving DecidableEq

def allows (s t : Kind) := decide (s = t ∨ t = .list)
def join (s t : Kind) : Kind := if s = .array ∧ t = .array then .array else .list

theorem join_le (s t u : Kind) :
    allows (join s t) u = true ↔ allows s u = true ∧ allows t u = true := by
  cases s <;> cases t <;> cases u <;> decide

def sequence : Signature := [⟨false,.invariant⟩]

theorem sequence_iff (s t : Kind) (a b : Common.Ty) :
    Transfer (allows s t) sequence sequence ⟨s.ctorIdx,[.value a]⟩ ⟨t.ctorIdx,[.value b]⟩ ↔
      (s = t ∨ t = .list) ∧ Common.Equivalent a b := by
  unfold Transfer
  rw [permits_iff]
  change ((_ ∧ _) ∧ _ ∧ Subtype [.invariant] ⟨t.ctorIdx,[.value a]⟩ ⟨t.ctorIdx,[.value b]⟩) ↔ _
  rw [singleton_variance_exact]
  simp [allows, sequence, Variance.Rel]

/-- §4b.1. Concatenation reads both established operands at one
list type. Forgetting their constructor heads never forgets a fixed
element type, including when the result has no later consumers. -/
theorem append_iff (s t : Kind) (a b : Common.Ty) :
    (∃ c, Transfer (allows s .list) sequence sequence
        ⟨s.ctorIdx,[.value a]⟩ ⟨Kind.list.ctorIdx,[.value c]⟩ ∧
      Transfer (allows t .list) sequence sequence
        ⟨t.ctorIdx,[.value b]⟩ ⟨Kind.list.ctorIdx,[.value c]⟩) ↔ Common.Equivalent a b := by
  simp only [sequence_iff, or_true, true_and]
  constructor
  · rintro ⟨c, left, right⟩
    exact Common.equivalent_trans left (Common.equivalent_symm right)
  · intro same
    exact ⟨b, same, Common.equivalent_refl b⟩

open CommonBoundCoalescing in
/-- §6.5. A pair of open constructions can instead supply their
lower bounds together, preserving every element on both sides. -/
theorem append_bounds_iff (xs ys : List Common.Ty) (a : Common.Ty) :
    Common.Subtype (joinTypes (xs ++ ys)) a ↔
      Common.Subtype (joinTypes xs) a ∧ Common.Subtype (joinTypes ys) a := by
  rw [joinTypes_le_iff, joinTypes_le_iff, joinTypes_le_iff, List.forall_mem_append]

/-- Join the producer heads, starting from a literal's lower bound. -/
def lower (sources : List Kind) := sources.foldr join .array

theorem lower_le (sources : List Kind) (k : Kind) :
    allows (lower sources) k = true ↔ ∀ s ∈ sources, allows s k = true := by
  induction sources with
  | nil => cases k <;> simp [lower, allows]
  | cons s ss ih =>
    change allows (join s (lower ss)) k = true ↔ _
    rw [join_le, ih]
    simp

/-- §6.5. An outer construction may share one sequence type for
established inner values exactly when their fixed element types
are pairwise equivalent. The head may forget array to list. -/
theorem shared_sequence_iff (xs : List (Kind × Common.Ty)) :
    (∃ k : Kind, ∃ c : Common.Ty, ∀ x ∈ xs,
      Transfer (allows x.1 k) sequence sequence
        ⟨x.1.ctorIdx,[.value x.2]⟩ ⟨k.ctorIdx,[.value c]⟩) ↔
      ∀ x ∈ xs, ∀ y ∈ xs, Common.Equivalent x.2 y.2 := by
  simp only [sequence_iff]
  constructor
  · rintro ⟨k, c, h⟩ x hx y hy
    exact Common.equivalent_trans (h x hx).2 (Common.equivalent_symm (h y hy).2)
  · intro h
    cases xs with
    | nil => exact ⟨.array, .bottom, by simp⟩
    | cons x xs =>
      exact ⟨.list, x.2, fun y hy => ⟨.inr rfl, h y hy x (by simp)⟩⟩

/-- A sequence head can reach another through hidden ports. The invariant
element obligations are checked separately, as in `sequence_iff`. -/
inductive HeadPath {ι : Type} (edge : ι → ι → Prop) : ι → ι → Prop where
  | refl (i) : HeadPath edge i i
  | step {i j k} : HeadPath edge i j → edge j k → HeadPath edge i k

/-- An index consumes either head. On a component with no other fixed
internal heads, retaining the directed paths between visible ports is
exact for all assignments of the visible heads. -/
theorem indexed_projection {ι : Type} (edge : ι → ι → Prop)
    (visible : ι → Prop) (heads : ι → Kind) :
    (∃ assign : ι → Kind, (∀ i, visible i → assign i = heads i) ∧
      (∀ i j, edge i j → allows (assign i) (assign j) = true)) ↔
    ∀ i j, visible i → visible j → HeadPath edge i j →
      allows (heads i) (heads j) = true := by
  constructor
  · rintro ⟨assign, agrees, respects⟩ i j vi vj path
    rw [← agrees i vi, ← agrees j vj]
    clear vi vj
    induction path with
    | refl => simp [allows]
    | @step j k _ e ih =>
      have next := respects j k e
      simp only [allows, decide_eq_true_eq] at ih next ⊢
      rcases next with h | h
      · rw [← h]
        exact ih
      · exact .inr h
  · intro projected
    classical
    let forced (j : ι) := ∃ i, visible i ∧ HeadPath edge i j ∧ heads i = .list
    refine ⟨fun j => if forced j then .list else .array, ?_, ?_⟩
    · intro j vj
      dsimp only
      split
      · next h =>
        obtain ⟨i,vi,path,hi⟩ := h
        have ok := projected i j vi vj path
        cases hj : heads j <;> simp_all [allows]
      · next h =>
        cases hj : heads j with
        | array => rfl
        | list => exact False.elim (h ⟨j, vj, .refl j, hj⟩)
    · intro i j e
      have forward : forced i → forced j := by
        rintro ⟨k,vk,path,hk⟩
        exact ⟨k,vk,.step path e,hk⟩
      by_cases h : forced i
      · simp [h, forward h, allows]
      · by_cases k : forced j <;> simp [h, k, allows]

/-- The element predicate includes the invariant demands and construction
boundaries. It may depend on the sources and uses, but not on the head
chosen for their shared center. -/
def Solution (sources uses : List Kind) (elem : Common.Ty → Prop)
    (k : Kind) (a : Common.Ty) : Prop :=
  (∀ s ∈ sources, allows s k = true) ∧ (∀ u ∈ uses, allows k u = true) ∧ elem a

theorem literal_iff (sources uses : List Kind) (elem : Common.Ty → Prop) (a : Common.Ty) :
    (∃ k, Solution sources uses elem k a) ↔
      (∀ u ∈ uses, allows (lower sources) u = true) ∧ elem a := by
  constructor
  · rintro ⟨k,lo,hi,ok⟩
    refine ⟨fun u hu => (lower_le sources u).mpr ?_,ok⟩
    intro s hs
    have l := lo s hs
    have h := hi u hu
    cases s <;> cases k <;> cases u <;> simp_all [allows]
  · rintro ⟨hi,ok⟩
    refine ⟨lower sources,(lower_le sources _).mp ?_,hi,ok⟩
    simp [allows]

/-- Reopen the head inferred from earlier producers as a lower bound.
Later producers can still widen it. A fixed head also has a consumer
constraint, which stays in `uses` throughout. -/
theorem reopen (seen more uses : List Kind) (elem : Common.Ty → Prop) (k : Kind) (a : Common.Ty) :
    Solution (seen ++ more) uses elem k a ↔ Solution (lower seen :: more) uses elem k a := by
  have heads : (∀ s ∈ seen ++ more, allows s k = true) ↔
      (∀ s ∈ lower seen :: more, allows s k = true) := by
    rw [List.forall_mem_append, List.forall_mem_cons, lower_le]
  exact and_congr_left' heads

/-- §3c.6, §4b.1. Copying a sequence into a new location allows
independent choices of the two heads. The element obligations of the
source and of every later use of the location need one common solution.
The destination predicate is assumed to respect type equivalence. -/
theorem copy_iff (seen reads writes uses : List Kind) (src dst : Common.Ty → Prop)
    (respect : ∀ {a b}, Common.Equivalent a b → dst b → dst a) :
    (∃ k j a b, Solution seen reads src k a ∧ Solution writes uses dst j b ∧
      Transfer (allows k j) sequence sequence ⟨k.ctorIdx,[.value a]⟩ ⟨j.ctorIdx,[.value b]⟩) ↔
    (∀ r ∈ reads, allows (lower seen) r = true) ∧
    (∀ u ∈ uses, allows (lower (lower seen :: writes)) u = true) ∧
    ∃ a, src a ∧ dst a := by
  constructor
  · rintro ⟨k,j,a,b,first,second,copy⟩
    obtain ⟨head,same⟩ := (sequence_iff k j a b).mp copy
    have fromSource : allows (lower seen) j = true := by
      rcases head with rfl | rfl
      · exact (lower_le seen k).mpr first.1
      · simp [allows]
    have next : Solution (lower seen :: writes) uses dst j a :=
      ⟨List.forall_mem_cons.mpr ⟨fromSource,second.1⟩,second.2.1,respect same second.2.2⟩
    exact ⟨((literal_iff _ _ _ _).mp ⟨k,first⟩).1,
      ((literal_iff _ _ _ _).mp ⟨j,next⟩).1,a,first.2.2,next.2.2⟩
  · rintro ⟨read,write,a,first,second⟩
    let j := lower (lower seen :: writes)
    have inputs := (lower_le (lower seen :: writes) j).mp (by simp [j, allows])
    obtain ⟨edge,rest⟩ := List.forall_mem_cons.mp inputs
    exact ⟨lower seen,j,a,a,
      ⟨(lower_le seen _).mp (by simp [allows]),read,first⟩, ⟨rest,write,second⟩,
      (sequence_iff _ _ _ _).mpr ⟨by simpa [allows] using edge,Common.equivalent_refl _⟩⟩

open CommonBoundCoalescing in
/-- §4b.1, §6.5. An indexed replacement contributes one lower bound
to an open element. Checking that bound together with the original
elements is exact for a shared type covering both snapshots. This is
a statement about types at a valid index, prior to representation. -/
theorem indexed_write_iff (xs : List Common.Ty) (i : Nat) (valid : i < xs.length)
    (v a : Common.Ty) :
    Common.Subtype (joinTypes (v :: xs)) a ↔
      Common.Subtype (joinTypes xs) a ∧ Common.Subtype (joinTypes (xs.set i v)) a := by
  rw [joinTypes_le_iff, joinTypes_le_iff, joinTypes_le_iff, List.forall_mem_cons]
  constructor
  · rintro ⟨new, old⟩
    refine ⟨old, fun x hx => ?_⟩
    rcases List.mem_or_eq_of_mem_set hx with prior | rfl
    · exact old x prior
    · exact new
  · exact fun h => ⟨h.2 _ (List.mem_set valid _), h.1⟩

end Yulang.ArrayVariance
