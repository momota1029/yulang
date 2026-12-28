import Fresh.UnionSpecialize

/-! Once the initializer is solved, the dummy input is unrestricted
    and never forwarded. Retain just its lower mask. -/
open Fresh.Interval.UnionFlow
open Fresh.Interval.UnionFlow.Specialize

namespace InitializerMasks

def signature (m : Mask) : Scheme Fresh.Base := ⟨m, fun _ => true, false⟩

theorem offers (m : Mask) (arg out : Ty Fresh.Base) :
    (signature m).Offers arg out ↔ Sub (den m) out := by
  simp [Scheme.Offers, signature, Fresh.Interval.UnionFlow.Sub, den]

theorem apply_lower (ms : List Mask) (i : Nat) (input : Mask) :
    Specialize.apply (fun j => (ms[j]?).map signature) i input =
      (ms[i]?).getD (fun _ => false) := by
  cases eq : ms[i]? with
  | none => simp [Specialize.apply, eq]
  | some m => simp [Specialize.apply, eq, signature]

theorem private_lookup (entry : Mask) (ms : List Mask) (i : Nat) :
    ((entry :: ms).map signature)[i + 1]?.map (·.lower) = ms[i]? := by
  simp [List.getElem?_map, Option.map_map, Function.comp_def, signature]

#print axioms offers
#print axioms apply_lower
#print axioms private_lookup

end InitializerMasks
