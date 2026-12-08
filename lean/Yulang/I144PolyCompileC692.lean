import Yulang.I144PolyBodyC692

namespace Yulang.I144.C692.PolyBody
open C691
open C691.ScopeSupport (bounded)
open Yulang.I141.C675 (Resolved)
open Yulang.I143.C688

/-- These cases are driven by source constructors and binder kinds, not
by a fixture, an inferred scheme, or an expected output. -/
def compile (q : OpenBody.Packet table (m+1) e) (mask : Fin k → Bool) :
    (t : Resolved 1) → Option (Packet q mask t)
  | .var j => if bound : j < k then
      if plain : mask ⟨j,bound⟩ = false then some (monoPacket q ⟨j,bound⟩ plain) else none
    else none
  | .app (.var j) a => if bound : j < k then
      if general : mask ⟨j,bound⟩ = true then (compile q mask a).map (usePacket q ⟨j,bound⟩ general)
      else none
    else none
  | .app f a => if closed : bounded 0 f = true then do
      let fn ← C690.FamilyComposition.compile table f
      let arg ← compile q mask a
      match showCode : fn.code with
      | .imported cap => some (callPacket fn closed cap showCode arg)
      | _ => none
    else none
  | .pair a b => do return pairPacket (← compile q mask a) (← compile q mask b)
  | .variant tag a => do return variant tag (← compile q mask a)
  | .branch g a b => do return branch (← compile q mask g) (← compile q mask a) (← compile q mask b)
  | .record tag a b => do return record tag (← compile q mask a) (← compile q mask b)
  | .field tag a => do return field tag (← compile q mask a)
  | term => if closed : bounded 0 term = true then
      (Composed.compile table term).map (fun p => closedPacket q p closed)
    else none

end Yulang.I144.C692.PolyBody
