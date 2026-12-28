import Yulang.RegisterCalls

/-! Each body keeps its code while its unresolved entry is replaced.
    Resolution is indexed in the order of the original bodies. -/
namespace InitializerTable
variable {Code Entry : Type}

def finish (entry : Nat → Entry) (i : Nat) (body : Code × Entry) : Code × Entry :=
  (body.1, entry i)

theorem project (entry : Nat → Entry) (bodies : List (Code × Entry)) (start : Nat) :
    bodies.zipIdx.map (fun (b, i) => finish entry (start + i) b) =
    (bodies.map Prod.fst).zipIdx.map (fun (c, i) => (c, entry (start+i))) := by
  apply List.ext_getElem
  · simp
  · intro i _ _
    simp [finish]

#print axioms project
end InitializerTable
