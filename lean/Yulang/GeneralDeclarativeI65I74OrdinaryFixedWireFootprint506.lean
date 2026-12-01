import Yulang.GeneralDeclarativeI65I74OrdinaryLogicalFootprint506

namespace Yulang.GeneralDeclarativeI65.I72.G06Scope498
open GeneralDeclarativeHead320 (State byMode)
open GeneralDeclarativeWhere319 (Capture)
open GeneralNominalMaterialization (Mode)
open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeSubstitution320 (logical)
open GeneralDeclarationPatterns (Constructors Pattern)
open GeneralNominalInspection (Interpretation)
open GeneralNominalExpressionIntervals237 (reads)

mutual
/-- The structural wire only reads a capture in its matching variable branch. -/
def structuralLookups506 (m : Mode) (code : Expr) : G06ReadWire499 → List G06CaptureLookup506
  | .capture _ _ => match code with
    | .variable n => [(n,m)]
    | _ => []
  | .unary _ _ child => match code with
    | .variant _ e => structuralLookups506 m e child
    | _ => []
  | .binary _ _ _ a b => match code with
    | .record _ e f | .join e f => structuralLookups506 m e a ++ structuralLookups506 m f b
    | _ => []
  | .app _ forest => match code with
    | .primitive _ es => structuralForestLookups506 m es forest
    | .nominal _ es => structuralForestLookups506 .actual es forest
    | _ => []
termination_by structural w => w

def structuralForestLookups506 (m : Mode) (codes : List Expr) :
    G06ReadForest499 → List G06CaptureLookup506
  | .cons _ w ws => match codes with
    | e::es => structuralLookups506 m e w ++ structuralForestLookups506 m es ws
    | [] => []
  | .nil => []
termination_by structural ws => ws
end

mutual
theorem original_structural_check_depends_on_fixed_wire_projection506
    (s : GeneralDeclarativeHead320.State) (a b : Nat → Capture) (m : Mode) (name : Nat) (code : Expr)
    (w : G06ReadWire499) (h : CaptureAgree506 a b (structuralLookups506 m code w)) :
    checkG06Read499 s a m name code w = checkG06Read499 s b m name code w := by
  cases w with
  | capture there back =>
    cases code <;> try rfl
    rename_i n
    simp only [checkG06Read499, h (n,m) (List.mem_singleton_self _)]
  | unary ix name child =>
    cases code <;> try rfl
    rename_i label e
    simp only [checkG06Read499,
      original_structural_check_depends_on_fixed_wire_projection506 s a b m name e child h]
  | binary ix left right x y =>
    cases code <;> try rfl
    all_goals
      have hs := capture_agree_parts506 h
      simp only [checkG06Read499,
        original_structural_check_depends_on_fixed_wire_projection506 s a b m left _ x hs.1,
        original_structural_check_depends_on_fixed_wire_projection506 s a b m right _ y hs.2]
  | app ix forest =>
    cases code <;> try rfl
    · rename_i ctor es
      simp only [checkG06Read499,
        original_structural_forest_check_depends_on_fixed_wire_projection506 s a b m es forest h]
    · rename_i ctor es
      simp only [checkG06Read499,
        original_structural_forest_check_depends_on_fixed_wire_projection506 s a b .actual es forest h]
termination_by structural w

theorem original_structural_forest_check_depends_on_fixed_wire_projection506
    (s : GeneralDeclarativeHead320.State) (a b : Nat → Capture) (m : Mode) (codes : List Expr)
    (forest : G06ReadForest499) (h : CaptureAgree506 a b (structuralForestLookups506 m codes forest)) :
    checkG06ReadForest499 s a m codes forest = checkG06ReadForest499 s b m codes forest := by
  cases forest with
  | nil => cases codes <;> rfl
  | cons n w ws =>
    cases codes with
    | nil => rfl
    | cons e es =>
      have hs := capture_agree_parts506 h
      simp only [checkG06ReadForest499,
        original_structural_check_depends_on_fixed_wire_projection506 s a b m n e w hs.1,
        original_structural_forest_check_depends_on_fixed_wire_projection506 s a b m es ws hs.2]
termination_by structural forest
end

def equationLookups506 (m : Mode) (code : Expr) : G06EquationWire499 → List G06CaptureLookup506
  | .particular _ => logicalLookups506 m code
  | .structural w => structuralLookups506 m code w

theorem original_equation_check_depends_on_fixed_wire_projection506
    (s : GeneralDeclarativeHead320.State) (a b : Nat → Capture) (m : Mode) (name : Nat) (code : Expr)
    (w : G06EquationWire499) (h : CaptureAgree506 a b (equationLookups506 m code w)) :
    checkG06Equation499 s a m name code w = checkG06Equation499 s b m name code w := by
  cases w with
  | particular ix =>
    simp only [checkG06Equation499,original_logical_syntax_depends_on_projected_lookups506 a b m code h]
  | structural w =>
    exact original_structural_check_depends_on_fixed_wire_projection506 s a b m name code w h

def frozenLookups506 (code : Expr) : List G06CaptureLookup506 :=
  (reads code).flatMap (fun n => [(n,.lower),(n,.actual),(n,.upper)])

theorem original_frozen_checker_depends_on_three_projections506
    (s : GeneralDeclarativeHead320.State) (a b : Nat → Capture) (code : Expr)
    (h : CaptureAgree506 a b (frozenLookups506 code)) :
    checkG06FrozenReads499 s a code = checkG06FrozenReads499 s b code := by
  unfold checkG06FrozenReads499
  have point : ∀ n ∈ reads code, checkG06FrozenArgument499 s (a n) =
      checkG06FrozenArgument499 s (b n) := by
    intro n seen
    have part (m : Mode) : (n,m) ∈ frozenLookups506 code := by
      apply List.mem_flatMap.mpr
      refine ⟨n,seen,?_⟩
      cases m <;> simp
    have eq : a n = b n := by
      have hl := h (n,.lower) (part .lower)
      have hc := h (n,.actual) (part .actual)
      have hu := h (n,.upper) (part .upper)
      generalize h₁ : a n = aa at hl hc hu ⊢
      generalize h₂ : b n = bb at hl hc hu ⊢
      cases aa <;> cases bb
      simp only [byMode] at hl hc hu
      cases hl; cases hc; cases hu; rfl
    rw [eq]
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun h n seen => (point n seen).symm.trans (h n seen),
    fun h n seen => (point n seen).trans (h n seen)⟩

def ordinaryCodeLookups506 (code : Expr) : G06CenterWire499 → List G06CaptureLookup506
  | .direct actual => equationLookups506 .actual code actual
  | .endpoints low high => frozenLookups506 code ++
      (equationLookups506 .lower code low ++ equationLookups506 .upper code high)

def ordinaryHeadLookups506 (cat : Constructors) (interp : Interpretation)
    (p : Pattern) (w : G06CenterWire499) : List G06CaptureLookup506 :=
  match translate cat interp p with
  | none => []
  | some code => ordinaryCodeLookups506 code w

theorem original_ordinary_head_bool_is_fixed_by_its_projected_lookups506
    (s : GeneralDeclarativeHead320.State) (cat : Constructors) (interp : Interpretation)
    (a b : Nat → Capture) (arg : Capture) (p : Pattern) (w : G06CenterWire499)
    (h : CaptureAgree506 a b (ordinaryHeadLookups506 cat interp p w)) :
    checkG06OrdinaryHead499 s cat interp a arg p w = checkG06OrdinaryHead499 s cat interp b arg p w := by
  cases compiled : translate cat interp p with
  | none => simp [checkG06OrdinaryHead499,compiled]
  | some code =>
    simp only [ordinaryHeadLookups506,compiled] at h
    cases w with
    | direct w =>
      simp only [checkG06OrdinaryHead499,compiled,
        original_equation_check_depends_on_fixed_wire_projection506 s a b .actual arg.center code w h]
    | endpoints low high =>
      have fs := capture_agree_parts506 h
      have hs := capture_agree_parts506 fs.2
      simp only [checkG06OrdinaryHead499,compiled,
        original_frozen_checker_depends_on_three_projections506 s a b code fs.1,
        original_equation_check_depends_on_fixed_wire_projection506 s a b .lower arg.lower code low hs.1,
        original_equation_check_depends_on_fixed_wire_projection506 s a b .upper arg.upper code high hs.2]

end Yulang.GeneralDeclarativeI65.I72.G06Scope498
