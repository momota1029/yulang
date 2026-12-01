import Yulang.GeneralDeclarativeI65I74G21CertifiedVisibleFrame544

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535
open GeneralDeclarativeWitnessDeclaredState357 (AuthoredNominal)
open Core.PresenceGeneration (TyTerm)

def originalMaxVisibleArity544 (vs : List AuthoredNominal) : Nat :=
  vs.foldl (fun n v => max n v.arguments.length) 0

def originalCoordinatesForVisibleAnchors544 (vs : List AuthoredNominal) : List OriginalAnchorCoordinates544 :=
  let upto := List.range vs.length
  let args := List.range (originalMaxVisibleArity544 vs)
  upto.flatMap fun i => upto.flatMap fun j => args.map (fun k => ⟨i,j,k⟩)

/-- Orient bare variable aliases by name only for this finite substitution
schedule. This does not assert that any particular original value is chosen. -/
def chooseUsableOriginalVisibleAnchor544 (vs : List AuthoredNominal) (p : OriginalAnchorCoordinates544) : Bool :=
  if p.first = p.second then false else
    match readOriginalValueAnchor544 vs p.first p.second p.argument with
    | none => false
    | some (n,.var m) => decide (n < m)
    | some (_,_) => true

def deriveOriginalVisibleAnchorCoordinates544 (vs : List AuthoredNominal) : List OriginalAnchorCoordinates544 :=
  (originalCoordinatesForVisibleAnchors544 vs).filter (chooseUsableOriginalVisibleAnchor544 vs)

theorem every_discovered_coordinate_reads_an_actual_authored_anchor544
    (vs : List AuthoredNominal) (p : OriginalAnchorCoordinates544)
    (found : p ∈ deriveOriginalVisibleAnchorCoordinates544 vs) :
    ∃ a, readOriginalValueAnchor544 vs p.first p.second p.argument = some a := by
  have check := (List.mem_filter.mp found).2
  unfold chooseUsableOriginalVisibleAnchor544 at check
  by_cases same : p.first = p.second
  · simp [same] at check
  · simp only [ite_eq_right same] at check
    cases r : readOriginalValueAnchor544 vs p.first p.second p.argument with
    | none => simp [r] at check
    | some a => exact ⟨a,rfl⟩

def deriveOriginalVisibleCompiler544 : ExactOriginalVisibleCompiler544 where
  read := fun vs => compileManyAnchoredOriginalVisible544 vs (deriveOriginalVisibleAnchorCoordinates544 vs)
  exact := multi_anchor_compilation_is_exact_for_the_unmodified_original_view_list544

theorem derived_visible_compiler_does_not_supply_extra_equations_or_assume_seed_existence544
    {vs : List AuthoredNominal} {d : MixedVisibleData544}
    (compiled : deriveOriginalVisibleCompiler544.read vs = some d) :
    (∀ m, MixedVisibleMeaning544 m d ↔ AuthoredViewAgreement540 m vs) ∧
      ∀ p ∈ d.2, visibleValueEqRowIndependent544 p :=
  deriveOriginalVisibleCompiler544.exact compiled

end Yulang.G21OriginalKind535
