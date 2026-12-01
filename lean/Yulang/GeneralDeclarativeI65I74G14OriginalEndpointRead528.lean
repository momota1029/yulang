import Yulang.GeneralDeclarativeI65I74G14SameModel528
import Yulang.GeneralDeclarativeI65I74RepeatedCentersPost421

set_option backward.isDefEq.respectTransparency false
namespace Yulang.GeneralDeclarativeI65.I72.OriginalProjection528

open GeneralDeclarativeI65 (Origin)
open GeneralDeclarativeWhere319 (Capture)
open GeneralDeclarativeDemand320 (Bounds)
open GeneralDeclarativeHead320 (Equation)
open RepeatedCenters421 (eqRow eq_row421)

structure EndpointAddresses528 where
  origin : Nat
  equation : Nat
  deriving DecidableEq, Repr

def expectedEndpointRow528 (slot label field tail : Nat) : Equation :=
  ⟨slot,.record label (.variable field) (.variable tail)⟩

/-- The two physical ordinals must name exact existing source records.
There is no read of the current center here. -/
def readOriginalEndpoint528 (s : GeneralDeclarativeI65.State) (slot label : Nat)
    (w : EndpointAddresses528) : Option (EndpointHead423.Original s slot label) :=
  match found : s.origins[w.origin]? with
  | none => none
  | some o =>
    match spelling : o.endpoint with
    | .ordinary (.record l (.var field) (.var tail)) =>
      if atSlot : o.slot = slot then
        if atLabel : l = label then
          match atEq : s.current.ordinary.equations[w.equation]? with
          | none => none
          | some row =>
            if equal : eqRow row (expectedEndpointRow528 slot label field tail) = true then
              let keep := List.mem_of_getElem? atEq
              let shape := (eq_row421 row (expectedEndpointRow528 slot label field tail)).mp equal
              some ⟨field,tail,o,List.mem_of_getElem? found,atSlot,
                by simpa [atLabel] using spelling,by simpa [shape, expectedEndpointRow528] using keep⟩
            else none
        else none
      else none
    | _ => none

theorem original_endpoint_and_retained_row_can_be_replayed_at_their_exact_original_addresses528
    {s : GeneralDeclarativeI65.State} {slot label : Nat} (given : EndpointHead423.Original s slot label)
    (w : EndpointAddresses528)
    (original : s.origins[w.origin]? = some given.origin)
    (equation : s.current.ordinary.equations[w.equation]? =
      some (expectedEndpointRow528 slot label given.field given.residual)) :
    readOriginalEndpoint528 s slot label w = some given := by
  unfold readOriginalEndpoint528
  split
  · rename_i noneFound
    rw [original] at noneFound
    cases noneFound
  · rename_i o seen
    have same := Option.some.inj (seen.symm.trans original)
    subst o
    split
    · rename_i l field tail spelled
      have rhs := spelled.symm.trans given.correctSyntax
      cases rhs
      rw [dite_eq_left given.correctSlot,dite_eq_left rfl]
      split
      · rename_i no; rw [equation] at no; cases no
      · rename_i actual seen
        have eq := Option.some.inj (seen.symm.trans equation)
        subst actual
        rw [dite_eq_left ((eq_row421 _ _).mpr rfl)]
    · rename_i mismatch
      exact (mismatch label given.field given.residual given.correctSyntax).elim

def readOriginalProjectionEndpoints528 (s : GeneralDeclarativeI65.State) (arg : Capture) (label : Nat)
    (bounds : Bounds s.current.ordinary arg) (lo hi : EndpointAddresses528) :
    Option (EndpointHead423.Inputs s arg label) := do
  let low ← readOriginalEndpoint528 s arg.lower label lo
  let high ← readOriginalEndpoint528 s arg.upper label hi
  pure ⟨low,high,bounds⟩

theorem two_original_endpoint_reads_reconstruct_the_exact_pair_without_a_center_origin528
    {s : GeneralDeclarativeI65.State} {a : Capture} {label : Nat}
    (input : EndpointHead423.Inputs s a label) (lo hi : EndpointAddresses528)
    (low : readOriginalEndpoint528 s a.lower label lo = some input.lower)
    (high : readOriginalEndpoint528 s a.upper label hi = some input.upper) :
    readOriginalProjectionEndpoints528 s a label input.bounds lo hi = some input := by
  simp [readOriginalProjectionEndpoints528,low,high]

end Yulang.GeneralDeclarativeI65.I72.OriginalProjection528
