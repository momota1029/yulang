import Yulang.GeneralDeclarativeI65I74G07ScopedRetainedEnvelope509

namespace Yulang.GeneralDeclarativeI65.I72.ResidualScope508

mutual
def packVisitTree509 : TreeCode509 → List Nat
  | .node i kids => i :: packVisitForest509 kids

def packVisitForest509 : ForestCode509 → List Nat
  | .nil => [0]
  | .cons hd tl => 1 :: (packVisitTree509 hd ++ packVisitForest509 tl)
end

mutual
def parseVisitTree509 : Nat → List Nat → Option (TreeCode509 × List Nat)
  | 0,_ | _,[] => none
  | n+1,i::bits => do
    let (kids,rest) ← parseVisitForest509 n bits
    pure (.node i kids,rest)

def parseVisitForest509 : Nat → List Nat → Option (ForestCode509 × List Nat)
  | 0,_ => none
  | _+1,0::bits => some (.nil,bits)
  | n+1,1::bits => do
    let (head,rest) ← parseVisitTree509 n bits
    let (others,endBits) ← parseVisitForest509 n rest
    pure (.cons head others,endBits)
  | _,_ => none
end

mutual
theorem original_visit_tree_roundtrips_with_an_unchanged_suffix509
    (t : TreeCode509) (rest : List Nat) (fuel : Nat) (adequate : (packVisitTree509 t).length ≤ fuel) :
    parseVisitTree509 fuel (packVisitTree509 t ++ rest) = some (t,rest) := by
  cases t with
  | node i kids =>
    cases fuel with
    | zero => simp [packVisitTree509] at adequate
    | succ fuel =>
      have need : (packVisitForest509 kids).length ≤ fuel := by
        simp only [packVisitTree509,List.length_cons] at adequate
        omega
      simp [packVisitTree509,parseVisitTree509,
        original_visit_forest_roundtrips_with_an_unchanged_suffix509 kids rest fuel need]

theorem original_visit_forest_roundtrips_with_an_unchanged_suffix509
    (t : ForestCode509) (rest : List Nat) (fuel : Nat) (adequate : (packVisitForest509 t).length ≤ fuel) :
    parseVisitForest509 fuel (packVisitForest509 t ++ rest) = some (t,rest) := by
  cases t with
  | nil =>
    cases fuel with
    | zero => simp [packVisitForest509] at adequate
    | succ => rfl
  | cons h t =>
    cases fuel with
    | zero => simp [packVisitForest509] at adequate
    | succ fuel =>
      simp only [packVisitForest509,List.length_cons,List.length_append] at adequate
      have first : (packVisitTree509 h).length ≤ fuel := by omega
      have tail : (packVisitForest509 t).length ≤ fuel := by omega
      have hd := original_visit_tree_roundtrips_with_an_unchanged_suffix509 h
        (packVisitForest509 t ++ rest) fuel first
      have td := original_visit_forest_roundtrips_with_an_unchanged_suffix509 t rest fuel tail
      simp [packVisitForest509,List.append_assoc,parseVisitForest509,hd,td]
end

def decodeCompleteVisitTree509 (bits : List Nat) : Option TreeCode509 := do
  let (tree,remainder) ← parseVisitTree509 bits.length bits
  if remainder.isEmpty then some tree else none

theorem visit_tree_flat_code_roundtrips509 (t : TreeCode509) :
    decodeCompleteVisitTree509 (packVisitTree509 t) = some t := by
  have eq := original_visit_tree_roundtrips_with_an_unchanged_suffix509 t [] (packVisitTree509 t).length (Nat.le_refl _)
  simpa [decodeCompleteVisitTree509] using congrArg
    (fun o : Option (TreeCode509 × List Nat) => o.bind fun (tree,bits) =>
      if bits.isEmpty then some tree else none) eq

end Yulang.GeneralDeclarativeI65.I72.ResidualScope508
