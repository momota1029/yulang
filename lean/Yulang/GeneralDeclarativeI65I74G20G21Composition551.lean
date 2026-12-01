import Yulang.GeneralDeclarativeI65I74G21CheckWholeInput550
import Yulang.GeneralDeclarativeI65I74G20FiniteTreeAvailability550
import Init.Omega

set_option maxHeartbeats 800000

-- G21WholeDeclared

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request visible)
open GeneralDeclarativeI65.I72 (SourcePrimitives)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceSupply522)
open GeneralDeclarations (Declaration)

def checkG21Whole551 (rules : SourcePrimitives) : G21FiniteChecker rules :=
  fun p r K U old candidate tape =>
    old.accepts p r candidate &&
      match (visible p.state.core p.root)[candidate]? with
      | none => false
      | some d =>
        decide (d.head.length = p.root.demand.arguments.length) &&
        decide (tape.map (fun c => c.physical.ordinal) = declaredWindowOrdinals p.state.core d) &&
        decide (tape ≠ []) &&
        tape.all (checkWholeActualInput21 p.state.core p.root candidate U K)

theorem checkG21Whole551_exact (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G21SlotSupply) (old : OldElectionBoundary rules)
    (candidate : Nat) (tape : List G21Cell) :
    checkG21Whole551 rules p r K U old candidate tape = true ↔
    G21AuthenticSelected rules p r K U candidate tape := by
  unfold checkG21Whole551 G21AuthenticSelected
  rw [Bool.and_eq_true, old.exactSelection]
  apply and_congr_right
  intro _
  cases ready : (visible p.state.core p.root)[candidate]? with
  | none =>
    simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    simp only [one_actual_original_input_checks_its_full_mixed_position_boundary_exactly, and_assoc]

theorem fixed_G21_goal_for_all_original_declared_inputs551 : G21Goal := by
  intro _ rules
  exact ⟨checkG21Whole551 rules, checkG21Whole551_exact rules⟩

end Yulang.I107FixedGoals550

-- G20ComputedBudget

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State)
open CommonRecursiveNominalIntervals
open Yulang.G21OriginalKind535 (Site declaredAt_exact)

mutual
def treeFuel551 : G20Tree → Nat
  | .valueLeaf _ => 1
  | .rowLeaf _ => 1
  | .nominal _ tape => 1 + slotFuel551 tape
termination_by x => sizeOf x
decreasing_by simp_wf; omega

def slotFuel551 : List (Site × List G20Tree) → Nat
  | [] => 1
  | (_,proofs)::tail => 1 + childFuel551 proofs + slotFuel551 tail
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; omega)

def childFuel551 : List G20Tree → Nat
  | [] => 1
  | tr::tail => 1 + treeFuel551 tr + childFuel551 tail
termination_by x => sizeOf x
decreasing_by all_goals (simp_wf; omega)
end

theorem explicit_certificate_size_bounds_every_nested_checker_branch
    {s : State} {U : G20OrdinarySupply} {c ob tree} (h : G20TreeMeaning s U c ob tree) :
    ∀ f, treeFuel551 tree ≤ f → inspectG20Tree s U f c ob tree = true := by
  refine G20TreeMeaning.rec
    (motive_1 := fun c ob tr _ => ∀ f, treeFuel551 tr ≤ f → inspectG20Tree s U f c ob tr = true)
    (motive_2 := fun c key arity i ps xs ys t _ => ∀ f, slotFuel551 t ≤ f →
      inspectG20Slots s U f c key arity i ps xs ys t = true)
    (motive_3 := fun c obs ts _ => ∀ f, childFuel551 ts ≤ f → inspectG20Children s U f c obs ts = true)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro c a b wire pf f hf
    rw [treeFuel551] at hf
    cases f with
    | zero => omega
    | succ f => exact (U.exact _ _ _).mpr pf
  · intro c a b wire pf f hf
    rw [treeFuel551] at hf
    cases f with
    | zero => omega
    | succ f => exact (U.exact _ _ _).mpr pf
  · intro c key ps xs ys t reg slot ih f hf
    rw [treeFuel551] at hf
    cases f with
    | zero => omega
    | succ f =>
      have bound : slotFuel551 t ≤ f := by omega
      simp [inspectG20Tree,reg,ih f bound]
  · intro c key arity i f hf
    rw [slotFuel551] at hf
    cases f with
    | zero => omega
    | succ f => rfl
  · intro c key arity i p ps a b xs ys crosses proofs tail mode allocation children rest childReady tailReady f hf
    rw [slotFuel551] at hf
    cases f with
    | zero => omega
    | succ f =>
      have sizeP : childFuel551 proofs ≤ f := by omega
      have sizeT : slotFuel551 tail ≤ f := by omega
      have registry := declaredAt_exact.mpr mode
      simp [inspectG20Slots,registry,allocation,childReady f sizeP,tailReady f sizeT]
  · intro c f hf
    rw [childFuel551] at hf
    cases f with
    | zero => omega
    | succ f => rfl
  · intro c ob rest tree trees hd tl headReady tailReady f hf
    rw [childFuel551] at hf
    cases f with
    | zero => omega
    | succ f =>
      have sizeH : treeFuel551 tree ≤ f := by omega
      have sizeT : childFuel551 trees ≤ f := by omega
      exact Bool.and_eq_true_iff.mpr ⟨headReady f sizeH,tailReady f sizeT⟩

def inspectFiniteG20 (s : State) (U : G20OrdinarySupply) (c : Bool) (ob : Obligation Nat) (tree : G20Tree) : Bool :=
  inspectG20Tree s U (treeFuel551 tree) c ob tree

theorem finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate
    (s : State) (U : G20OrdinarySupply) (c : Bool) (ob : Obligation Nat) (tree : G20Tree) :
    inspectFiniteG20 s U c ob tree = true ↔ G20TreeMeaning s U c ob tree := by
  constructor
  · exact (a_fuel_bounded_nested_check_never_accepts_a_missing_crossing_or_fabricated_mode
      s U (treeFuel551 tree)).1 _ _ _
  · intro h
    exact explicit_certificate_size_bounds_every_nested_checker_branch h _ (Nat.le_refl _)

end Yulang.I107FixedGoals550

-- G20OriginalWindow

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request)
open CommonRecursiveNominalIntervals (Endpoint Obligation)
open GeneralDeclarationPatterns (Pattern)
open Yulang.G21OriginalKind535

abbrev G20FiniteTreeTest551 :=
  State → G20OrdinarySupply → Bool → Obligation Nat → G20Tree → Bool

def G20ExactFiniteTreeTest551 (test : G20FiniteTreeTest551) : Prop :=
  ∀ s U context ob tr, test s U context ob tr = true ↔ G20TreeMeaning s U context ob tr

def checkG20AtEndpoints551 (s : State) (U : G20OrdinarySupply) (K : PositiveK2Boundary s)
    (test : G20FiniteTreeTest551) (written : Pattern) (l r : Endpoint Nat) (tree : G20Tree) : Bool :=
  match written, l, r with
  | .app key kids, .nominal kl xs, .nominal kr ys =>
    decide (kl = key) && decide (kr = key) &&
    decide (xs.length = kids.length) && decide (ys.length = kids.length) &&
    K.check l && K.check r && test s U false (.value l r) tree
  | _,_,_ => false

theorem checkG20AtEndpoints551_exact (s : State) (U : G20OrdinarySupply) (K : PositiveK2Boundary s)
    (test : G20FiniteTreeTest551) (exactTest : G20ExactFiniteTreeTest551 test)
    (written : Pattern) (l r : Endpoint Nat) (tree : G20Tree) :
    checkG20AtEndpoints551 s U K test written l r tree = true ↔
      ∃ key children argsL argsR,
        written = .app key children ∧ argsL.length = children.length ∧ argsR.length = children.length ∧
        l = .nominal key argsL ∧ r = .nominal key argsR ∧
        K.check l = true ∧ K.check r = true ∧
        G20TreeMeaning s U false (.value l r) tree := by
  constructor
  · intro ok
    unfold checkG20AtEndpoints551 at ok
    split at ok
    next key kids kl xs kr ys =>
      simp only [Bool.and_eq_true,decide_eq_true_eq] at ok
      rcases ok with ⟨⟨⟨⟨⟨⟨klEq,krEq⟩,sl⟩,sr⟩,hl⟩,hr⟩,code⟩
      subst kl; subst kr
      exact ⟨key,kids,xs,ys,rfl,sl,sr,rfl,rfl,hl,hr,(exactTest _ _ _ _ _).mp code⟩
    next => contradiction
  · rintro ⟨key,kids,xs,ys,rfl,sl,sr,rfl,rfl,hl,hr,code⟩
    simp [checkG20AtEndpoints551,sl,sr,hl,hr,(exactTest _ _ _ _ _).mpr code]

def checkActualNestedWindow551 (s : State) (q : Request) (candidate : Nat)
    (K : PositiveK2Boundary s) (U : G20OrdinarySupply) (test : G20FiniteTreeTest551)
    (cell : G20WindowCell) : Bool :=
  match readOriginalKindInput s q (cell.wire candidate) with
  | none => false
  | some a => checkG20AtEndpoints551 s U K test a.written a.left.endpoint a.right.endpoint cell.root

theorem checkActualNestedWindow551_exact (s : State) (q : Request) (candidate : Nat)
    (K : PositiveK2Boundary s) (U : G20OrdinarySupply) (test : G20FiniteTreeTest551)
    (exactTest : G20ExactFiniteTreeTest551 test) (cell : G20WindowCell) :
    checkActualNestedWindow551 s q candidate K U test cell = true ↔
    ActualNestedWindow20 s q candidate K U cell := by
  constructor
  · intro ok
    unfold checkActualNestedWindow551 at ok
    split at ok
    next => contradiction
    next a _ =>
      obtain ⟨key,kids,xs,ys,hw,sl,sr,hl,hr,kl,kr,tree⟩ :=
        (checkG20AtEndpoints551_exact s U K test exactTest a.written a.left.endpoint a.right.endpoint cell.root).mp ok
      exact ⟨a,key,kids,xs,ys,hw,sl,sr,hl,hr,kl,kr,tree⟩
  · rintro ⟨a,key,kids,xs,ys,hw,sl,sr,hl,hr,kl,kr,tree⟩
    unfold checkActualNestedWindow551
    rw [every_independent_original_kind_receipt_is_read_by_the_original_reader a]
    exact (checkG20AtEndpoints551_exact s U K test exactTest a.written a.left.endpoint a.right.endpoint cell.root).mpr
      ⟨key,kids,xs,ys,hw,sl,sr,hl,hr,kl,kr,tree⟩

end Yulang.I107FixedGoals550

-- G20WholeDeclared

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Request visible)
open GeneralDeclarativeI65.I72 (SourcePrimitives)
open GeneralDeclarativeI65.I72.Checker408 (Problem Result)
open GeneralDeclarativeI65.I72.SourceSupport502 (SourceSupply522)
open GeneralDeclarations (Declaration)

def checkG20Whole551 (test : G20FiniteTreeTest551) (rules : SourcePrimitives) : G20FiniteChecker rules :=
  fun p r K U old candidate tape =>
    old.accepts p r candidate &&
      match (visible p.state.core p.root)[candidate]? with
      | none => false
      | some d =>
        decide (d.head.length = p.root.demand.arguments.length) &&
        decide (tape.map G20WindowCell.ordinal = declaredWindowOrdinals p.state.core d) &&
        decide (tape ≠ []) &&
        tape.all (checkActualNestedWindow551 p.state.core p.root candidate K U test)

theorem checkG20Whole551_exact (test : G20FiniteTreeTest551)
    (exactTest : G20ExactFiniteTreeTest551 test) (rules : SourcePrimitives) (p : Problem) (r : Result)
    (K : PositiveK2Boundary p.state.core) (U : G20OrdinarySupply) (old : OldElectionBoundary rules)
    (candidate : Nat) (tape : List G20WindowCell) :
    checkG20Whole551 test rules p r K U old candidate tape = true ↔
    G20AuthenticSelected rules p r K U candidate tape := by
  unfold checkG20Whole551 G20AuthenticSelected
  rw [Bool.and_eq_true, old.exactSelection]
  apply and_congr_right
  intro _
  cases ready : (visible p.state.core p.root)[candidate]? with
  | none => simp
  | some d =>
    simp only [Option.some.injEq, exists_eq_left', Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
    simp only [checkActualNestedWindow551_exact _ _ _ _ _ _ exactTest, and_assoc]

def G20FiniteCertificatesExact551 : Prop :=
  ∃ test : G20FiniteTreeTest551, G20ExactFiniteTreeTest551 test

theorem fixed_G20_goal_follows_from_executable_finite_certificates551
    (cert : G20FiniteCertificatesExact551) : G20Goal := by
  intro _ rules
  obtain ⟨test,exactTest⟩ := cert
  refine ⟨checkG20Whole551 test rules,?_⟩
  intro p r K U old candidate tape
  have exactWhole := checkG20Whole551_exact test exactTest rules p r K U old candidate tape
  refine ⟨exactWhole,?_⟩
  intro ok c mem m fit
  obtain ⟨_,d,_,_,_,_,every⟩ := exactWhole.mp ok
  exact the_fixed_nested_window_judgment_has_the_exact_original_meaning_in_every_fitting_model (every c mem) m fit

end Yulang.I107FixedGoals550

-- G20FixedComposition

namespace Yulang.I107FixedGoals550

theorem the_computed_budget_supplies_an_executable_test_of_every_finite_certificate551 :
    G20FiniteCertificatesExact551 :=
  ⟨inspectFiniteG20,finite_nested_tree_check_is_exact_with_budget_computed_from_the_explicit_certificate⟩

theorem fixed_G20_goal_for_all_original_declared_windows551 : G20Goal :=
  fixed_G20_goal_follows_from_executable_finite_certificates551
    the_computed_budget_supplies_an_executable_test_of_every_finite_certificate551

end Yulang.I107FixedGoals550
