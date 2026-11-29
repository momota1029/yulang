import Yulang.GeneralDeclarativeI65I74G07MaterializeTape509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508
open GeneralDeclarativeI65 (MixedRhs401 MixedArg401 MixedArgs401 NamedMixedTree401 NamedSlot401
  evaluateMixedRhs401 evaluateMixedArg401 evaluateMixedArgs401 actualNamedMixedRead401)
open GeneralNominalCenteredHeadMatExpressions (primitiveValue)
open CommonNominalFullCarrier (Ty Row record variant nominal)
open Check408 (TypeWire encodeRhs encodeArg encodeArgs baseCode nameTriple paramCode)

private def fromBase509 : Nat → Option Inference.Base
  | 0 => some .int
  | 1 => some .str
  | 2 => some .bool
  | 3 => some .unit
  | _ => none

mutual
/-- Interpreter for the payload of a known, typed write. This function
does not authorize any wire, allocate a name, or choose a source row. -/
def actualWriteType509 (m : I72.Model) : TypeWire → Option Ty
  | .node 0 [_,_,center,_] [] => some (m.assignment center).1
  | .node 1 [l] [a,b] => do
    pure (record l (← actualWriteType509 m a) (← actualWriteType509 m b))
  | .node 2 [tag] [a] => (actualWriteType509 m a).map (variant tag)
  | .node 3 [] [a,b] => do
    pure (.union (← actualWriteType509 m a) (← actualWriteType509 m b))
  | .node 4 [n] args => (actualWriteArgs509 m args).map (nominal n)
  | .node 5 [_,b] [] => (fromBase509 b).map (fun x => primitiveValue (.scalar x) [])
  | .node 6 [_] [] => some (primitiveValue .emptyRecord [])
  | .node 7 [_] [] => some (primitiveValue .exactEmpty [])
  | .node 8 [_] [a,b] => do
    pure (primitiveValue .pair [← actualWriteType509 m a,← actualWriteType509 m b])
  | _ => none

def actualWriteArg509 (m : I72.Model) : TypeWire → Option (Ty ⊕ Row)
  | .node 9 [_,_,_,_,center,_] [] | .node 10 [_,_,_,_,center,_] [] =>
    some (.inl (m.assignment center).1)
  | .node 11 [_,_,_,_,center,_] [] | .node 12 [_,_,_,_,center,_] [] =>
    some (.inr (m.assignment center).2)
  | .node 13 [_,_] [sub] => (actualWriteType509 m sub).map Sum.inl
  | _ => none

def actualWriteArgs509 (m : I72.Model) : List TypeWire → Option (List (Ty ⊕ Row))
  | [] => some []
  | x::xs => do pure ((← actualWriteArg509 m x)::(← actualWriteArgs509 m xs))
end


theorem typed_rhs_code_preserves_actual_model_value509 {s slots c pat}
    (m : I72.Model) (t : NamedMixedTree401 s slots c pat) :
    actualWriteType509 m (encodeRhs t) = evaluateMixedRhs401 (actualNamedMixedRead401 m) t := by
  refine MixedRhs401.rec
    (motive_1 := fun _ _ x => actualWriteType509 m (encodeRhs x) = evaluateMixedRhs401 (actualNamedMixedRead401 m) x)
    (motive_2 := fun _ _ _ x => actualWriteArg509 m (encodeArg x) = evaluateMixedArg401 (actualNamedMixedRead401 m) x)
    (motive_3 := fun _ _ _ x => actualWriteArgs509 m (encodeArgs x) = evaluateMixedArgs401 (actualNamedMixedRead401 m) x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    first
    | rfl
    | cases ‹Inference.Base› <;> rfl
    | simp [encodeRhs,encodeArg,encodeArgs,actualWriteType509,actualWriteArg509,actualWriteArgs509,
        evaluateMixedRhs401,evaluateMixedArg401,evaluateMixedArgs401,paramCode, *]

theorem typed_arg_code_preserves_actual_model_value509 {s slots c param pat}
    (m : I72.Model) (t : MixedArg401 s (NamedSlot401 slots) c param pat) :
    actualWriteArg509 m (encodeArg t) = evaluateMixedArg401 (actualNamedMixedRead401 m) t := by
  refine MixedArg401.rec
    (motive_1 := fun _ _ x => actualWriteType509 m (encodeRhs x) = evaluateMixedRhs401 (actualNamedMixedRead401 m) x)
    (motive_2 := fun _ _ _ x => actualWriteArg509 m (encodeArg x) = evaluateMixedArg401 (actualNamedMixedRead401 m) x)
    (motive_3 := fun _ _ _ x => actualWriteArgs509 m (encodeArgs x) = evaluateMixedArgs401 (actualNamedMixedRead401 m) x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    first
    | rfl
    | cases ‹Inference.Base› <;> rfl
    | simp [encodeRhs,encodeArg,encodeArgs,actualWriteType509,actualWriteArg509,actualWriteArgs509,
        evaluateMixedRhs401,evaluateMixedArg401,evaluateMixedArgs401,paramCode, *]

theorem typed_args_code_preserves_actual_model_value509 {s slots c params pats}
    (m : I72.Model) (t : MixedArgs401 s (NamedSlot401 slots) c params pats) :
    actualWriteArgs509 m (encodeArgs t) = evaluateMixedArgs401 (actualNamedMixedRead401 m) t := by
  refine MixedArgs401.rec
    (motive_1 := fun _ _ x => actualWriteType509 m (encodeRhs x) = evaluateMixedRhs401 (actualNamedMixedRead401 m) x)
    (motive_2 := fun _ _ _ x => actualWriteArg509 m (encodeArg x) = evaluateMixedArg401 (actualNamedMixedRead401 m) x)
    (motive_3 := fun _ _ _ x => actualWriteArgs509 m (encodeArgs x) = evaluateMixedArgs401 (actualNamedMixedRead401 m) x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ t
  all_goals
    intros
    first
    | rfl
    | cases ‹Inference.Base› <;> rfl
    | simp [encodeRhs,encodeArg,encodeArgs,actualWriteType509,actualWriteArg509,actualWriteArgs509,
        evaluateMixedRhs401,evaluateMixedArg401,evaluateMixedArgs401,paramCode, *]

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
