import Yulang.GeneralDeclarativeI65I74SurfaceRecursivePositiveWire586
import Yulang.GeneralDeclarativeI65I74SurfaceSolvedRootDomain585

/-! This source checker is intentionally one of the two lanes. A real
enum or a non-unique written signature does not become a positive
recursive result, even for a proposed well-formed report and wire. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
namespace RootRouting584

open S3

private theorem no_recursive_route_means_no_made_packet
    {f : File} {q : Nat} {t : Tape} (sc : SyntaxScope f)
    (em : Emit574.emit f q = some t) (noneRoute : routeWrittenSolvedRoot t = none) :
    makeRecursivePositiveWire f q = none := by
  simp [makeRecursivePositiveWire,sc,em,noneRoute]

theorem enum_source_is_left_for_its_separate_positive_lane
    {f : File} {q : Nat} {c : Call} {name tag : String}
    (sc : SyntaxScope f) (ca : CallAt f q c) (item : c.item.value = .variant name tag) :
    makeRecursivePositiveWire f q = none ∧
      ∀ rep wire, checkRecursivePositiveWire f q rep wire = false := by
  let t := Emit574.emittedTape f q
  have tape := Emit574.executable_tape_has_every_original_field sc ca
  have emit : Emit574.emit f q = some t := rfl
  have no := no_recursive_route_means_no_made_packet sc emit
    (a_genuine_written_enum_does_not_run_this_recursive_lane sc ca tape item)
  exact ⟨no,fun rep wire => by rw [checkRecursivePositiveWire,no]⟩

theorem absent_unique_written_method_cannot_make_a_positive_recursive_packet
    {f : File} {q : Nat} {c : Call} (sc : SyntaxScope f) (ca : CallAt f q c)
    (ambiguous : ∀ i n, ¬ RootRole f c i n) :
    makeRecursivePositiveWire f q = none := by
  let t := Emit574.emittedTape f q
  have tape := Emit574.executable_tape_has_every_original_field sc ca
  have emit : Emit574.emit f q = some t := rfl
  exact no_recursive_route_means_no_made_packet sc emit
    (multiple_written_method_roles_do_not_choose_one_to_route sc ca tape ambiguous)

end RootRouting584
end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.RecursivePrincipal582
