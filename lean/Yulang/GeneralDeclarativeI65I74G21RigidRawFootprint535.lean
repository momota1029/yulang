import Yulang.GeneralDeclarativeI65I74G21TapeFidelity535

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
namespace Yulang.G21OriginalKind535

open GeneralNominalCenteredHeadMatExpressions (Expr translate)
open GeneralDeclarativeK2Graph321 (View)
open GeneralDeclarativeInspect321 (Visit PatternK2 variable_has_no_visit)
open GeneralDeclarativeGraphRows321 (structural observed literal_head)

theorem old_nullary_scalar_never_visits_a_descendant {view : View} {a b : Nat} {base}
    (hand : Visit view a (.primitive (.scalar base) []) b) : b = a := by
  cases hand with
  | here => rfl
  | primitive _ index _ _ => simp at index

/-- Finite raw footprint for an explicitly *supplied* aligned mixed
projection. A variable term never gains a raw visit merely because its
number equals the scalar's physical slot. This is no translator. -/
theorem exact_one_rigid_raw_footprint
    {view : View} {root parent rigid i : Nat} {code : List Expr} {base : Inference.Base}
    (written : code[i]? = some (.primitive (.scalar base) []))
    (others : ∀ j p, j ≠ i → code[j]? = some p → ∃ n, p = .variable n)
    (positive : ∃ raw, view root (.nominal parent raw) ∧ raw[i]? = some rigid)
    (cover : ∀ raw, view root (.nominal parent raw) → ∀ n, raw[i]? = some n → n = rigid)
    (site : Nat) :
    Visit view root (.nominal parent code) site ↔ site = root ∨ site = rigid := by
  constructor
  · intro seen
    cases seen with
    | here => exact Or.inl rfl
    | nominal event typed atRaw visited =>
      rename_i raw query child j
      by_cases same : j = i
      · subst j
        have eq := Option.some.inj (typed.symm.trans written)
        subst query
        exact Or.inr ((old_nullary_scalar_never_visits_a_descendant visited).trans
          (cover _ event _ atRaw))
      · obtain ⟨n,h⟩ := others j _ same typed
        subst query
        exact False.elim (variable_has_no_visit visited)
  · rintro (rfl|rfl)
    · exact .here .nominal
    · obtain ⟨raw,source,shape⟩ := positive
      exact .nominal source written shape (.here .primitive)

namespace Actual
open GeneralDeclarationPatterns (Pattern normalize)
open GeneralDeclarativeWitnessDeclaredState357 (authoredRegistry)
open GeneralSourceMetadataRows291 (interpretation)
open GeneralDeclarativeHead320 (Equation)
open GeneralDeclarativeI65 (State)

def fullPattern : Pattern := .app 9 [.var 6,.var 10,.var 11,.app 20 []]
def cat := (authoredRegistry withRows.current).constructors
def interp := interpretation env.source.snapshot

theorem old_centered_translation_accepts_the_scalar_but_not_its_mixed_parent535 :
    translate cat interp (normalize (.app 20 [])) = some (.primitive (.scalar .int) []) ∧
    translate cat interp (normalize fullPattern) = none := by
  exact ⟨rfl,rfl⟩

def projected : Expr :=
  .nominal 9 [.variable 6,.variable 10,.variable 11,.primitive (.scalar .int) []]
def rawParent : Equation := ⟨1,.nominal 9 [.variable 5,.variable 11,.variable 12,.variable 15]⟩
def rawLeaf : Equation := ⟨15,.primitive (.scalar .int) []⟩
def rawProjectionState : State := {withRows with current := {withRows.current with ordinary :=
  {withRows.current.ordinary with equations := [rawParent,rawLeaf]}}}

theorem actual_separately_pinned_raw_projection_visits_original_rigid_position535 :
    checkOriginalScalar rawProjectionState q ok selected .int = true ∧
    Visit (structural rawProjectionState.current.ordinary) 1 projected 15 := by
  refine ⟨by decide +kernel,?_⟩
  exact .nominal (i := 3)
    (literal_head (s := rawProjectionState.current.ordinary)
      (exp := .nominal 9 [.variable 5,.variable 11,.variable 12,.variable 15])
      (show rawParent ∈ rawProjectionState.current.ordinary.equations from List.mem_cons_self) rfl)
    rfl rfl (.here .primitive)

end Actual
end Yulang.G21OriginalKind535
