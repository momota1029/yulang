import Yulang.GeneralDeclarativeI65I74G21TaggedEndpoints536
import Yulang.GeneralDeclarativeI65I74G21OpenGeometryBoundary536

set_option backward.isDefEq.respectTransparency false
namespace Yulang.G21OriginalKind535

open GeneralDeclarativeI65 (State Request)
open GeneralNominalCenteredHeadMatExpressions (Expr)
open GeneralDeclarativeI65.I72.ObservationAlternatives473 (Positions oldPosition readTermAt)

structure NativeFrontier536 where
  key : Nat
  projected : List Expr
  actual : List Expr

/-- A narrow address/shape handoff. It reads the actual old lower
position, never the center or a manufactured name. This is not an
interpretation of variable names, an alias decision, or a signed bit. -/
def readFlatNativeFrontier536 (s : State) (q : Request) (w : OriginalKindWire) (tape : List Site)
    {n : Nat} (pos : Positions n) (root : Fin n) : Option NativeFrontier536 := do
  let input ← readOriginalKindInput s q w
  if oldPosition pos root = .logical input.input.lower then
    match projectOriginalMixedHead s q w tape, readTermAt s pos root with
    | some (.nominal key qs), some (.nominal raw as) =>
      if raw = key ∧ as.length = qs.length then some ⟨key,qs,as⟩ else none
    | _,_ => none
  else none

def ExactFlatNativeFrontier536 (s : State) (q : Request) (w : OriginalKindWire) (tape : List Site)
    {n : Nat} (pos : Positions n) (root : Fin n) (out : NativeFrontier536) : Prop :=
  (∃ source : OriginalKindInput s q w, readOriginalKindInput s q w = some source ∧
    oldPosition pos root = .logical source.input.lower) ∧
  AuthoredFlatProjection s q w tape (.nominal out.key out.projected) ∧
  readTermAt s pos root = some (.nominal out.key out.actual) ∧
  out.actual.length = out.projected.length

theorem flat_native_frontier_exactly_pairs_the_original_lower_carrier_and_query536
    {s q w tape} {n : Nat} {pos : Positions n} {j : Fin n} {out : NativeFrontier536} :
    readFlatNativeFrontier536 s q w tape pos j = some out ↔
      ExactFlatNativeFrontier536 s q w tape pos j out := by
  constructor
  · intro run
    unfold readFlatNativeFrontier536 at run
    obtain ⟨input,source,rest⟩ := Option.bind_eq_some_iff.mp run
    split at rest
    · rename_i atLower
      split at rest
      · rename_i key qs raw actual projected original
        split at rest
        · rename_i align
          cases Option.some.inj rest
          exact ⟨⟨input,source,atLower⟩,
            the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mp projected,
            align.1 ▸ original,align.2⟩
        · cases rest
      · cases rest
    · cases rest
  · rcases out with ⟨key,qs,actual⟩
    rintro ⟨⟨input,source,atLower⟩,typed,raw,len⟩
    have projected := the_checked_projection_is_sound_and_complete_on_the_independent_flat_rule.mpr typed
    simp [readFlatNativeFrontier536,source,atLower,projected,raw,len]

theorem a_read_rigid_frontier_slot_has_its_actual_raw_child_at_the_same_ordinal536
    {s q w tape} {n : Nat} {pos : Positions n} {j : Fin n} {out : NativeFrontier536}
    (full : readFlatNativeFrontier536 s q w tape pos j = some out)
    {i : Nat} {base : Inference.Base}
    (rigid : out.projected[i]? = some (.primitive (.scalar base) [])) :
    ∃ raw : Expr, out.actual[i]? = some raw ∧
      readTermAt s pos j = some (.nominal out.key out.actual) ∧
      AuthoredFlatProjection s q w tape (.nominal out.key out.projected) := by
  have valid := flat_native_frontier_exactly_pairs_the_original_lower_carrier_and_query536.mp full
  have inside := (List.getElem?_eq_some_iff.mp rigid).1
  have child : i < out.actual.length := by simpa only [valid.2.2.2] using inside
  exact ⟨out.actual[i],List.getElem?_eq_getElem child,valid.2.2.1,valid.2.1⟩

end Yulang.G21OriginalKind535
