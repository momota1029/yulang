import Goal.AtomicCoherence

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.AtomicBoundedChecksC710

open AtomicCoherence GroundCheck TypeRelabel FiniteModelSearch

private theorem nodes_positive {p : Polarity} (t : Ty Empty p) : 0 < nodeCount t := by
  cases t <;> simp [nodeCount] <;> omega

private theorem rows_positive {p : Polarity} (r : RecordTy Empty p) : 0 < fieldCount r := by
  cases r <;> simp [fieldCount] <;> omega

theorem supported_at_size_one (t : MonoTy) (small : nodeCount t ≤ 1) :
    supported t = true := by
  cases t <;> try rfl
  case param i => exact nomatch i
  case union l r =>
    have positive := nodes_positive l
    simp [nodeCount] at small
    omega
  case arrow a b =>
    have positive := nodes_positive a
    simp [nodeCount] at small
    omega
  case record r =>
    have positive := rows_positive r
    simp [nodeCount] at small
    omega

def probeSearch (s : Scheme) : Bool :=
  search s 1 (verify s)

theorem exact_for_accepts_packets (s : Scheme)
    (noSubtyping : ∀ b ∈ s.bounds, ∃ p d, b = .accepts p d) :
    probeSearch s = true ↔ ∃ a : Lexical.Assignment s.parameters, Model s a ∧ Small a 1 := by
  apply bounded_model_iff
  intro a small _
  apply verify_exact
  · intro i
    exact supported_at_size_one _ (small .producer i)
  · intro edge member
    obtain ⟨p,d,rfl⟩ := noSubtyping edge member
    exact True.intro

def publicCompatible : Scheme := ⟨1,[.accepts .unit (.param 0),.accepts (.param 0) .unit],.param 0⟩
def impossibleFixedHead : Scheme := ⟨1,[.accepts .unit .bool],.param 0⟩

private theorem positive_accepts (b : Bound (Fin 1)) (member : b ∈ publicCompatible.bounds) :
    ∃ p d, b = .accepts p d := by
  rcases List.mem_cons.mp member with rfl | rest
  · exact ⟨_,_,rfl⟩
  · rcases List.mem_cons.mp rest with rfl | absent
    · exact ⟨_,_,rfl⟩
    · contradiction

private theorem negative_accepts (b : Bound (Fin 1)) (member : b ∈ impossibleFixedHead.bounds) :
    ∃ p d, b = .accepts p d := by
  rcases List.mem_cons.mp member with rfl | absent
  · exact ⟨_,_,rfl⟩
  · contradiction

theorem verified_yes : ∃ a, Model publicCompatible a ∧ Small a 1 := by
  let unit : Lexical.Assignment 1 := fun _ _ => .unit
  have valid : Model publicCompatible unit := by
    refine ⟨fun _ => PolarView.demandView_guarantees (.unit : MonoTy),?_⟩
    intro b member
    rcases List.mem_cons.mp member with rfl | rest
    · exact (GroundCheck.accepts_iff (.unit : MonoTy) (.unit : Demand)).mp rfl
    · rcases List.mem_cons.mp rest with rfl | absent
      · exact (GroundCheck.accepts_iff (.unit : MonoTy) (.unit : Demand)).mp rfl
      · contradiction
  exact ⟨unit,valid,by intro p i; exact Nat.le_refl 1⟩

theorem verified_no : ¬ ∃ a, Model impossibleFixedHead a ∧ Small a 1 := by
  rintro ⟨a,model,_⟩
  have checks : Accepts CastTable.empty (.unit : MonoTy) (.bool : Demand) :=
    model.2 (.accepts .unit .bool) List.mem_cons_self
  have fail := (GroundCheck.accepts_iff (.unit : MonoTy) (.bool : Demand)).mpr checks
  cases fail

theorem yes_computation_from_model : probeSearch publicCompatible = true :=
  (exact_for_accepts_packets publicCompatible positive_accepts).mpr verified_yes

theorem no_computation_from_obstruction : probeSearch impossibleFixedHead = false := by
  cases read : probeSearch impossibleFixedHead with
  | false => rfl
  | true =>
    exact False.elim
      (verified_no ((exact_for_accepts_packets impossibleFixedHead negative_accepts).mp read))

/-- At the empty table int|bool probes observe no head, but a fresh common
cast can make that union observable. The exact checker rejects Any as the
corresponding demand view. -/
theorem apparently_trivial_union_is_not_coherent :
    ¬ Guarantee .any (.union .int .bool) := by
  intro valid
  have passed := (check_exact (.any : Demand) (.union .int .bool) rfl).mpr valid
  cases passed

theorem a_matching_arm_can_guarantee_the_union :
    Guarantee (.inter (.nominal 99) .bool) (.union .int .bool) :=
  check_sound _ _ rfl

#guard probeSearch publicCompatible
#guard !probeSearch impossibleFixedHead

#print axioms exact_for_accepts_packets
#print axioms verified_yes
#print axioms verified_no
#print axioms apparently_trivial_union_is_not_coherent
end Yulang.Goal.AtomicBoundedChecksC710
