import Yulang.CommonDeclaredNominalVariance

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

end Yulang.ArrayVariance
