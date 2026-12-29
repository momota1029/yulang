import Std

/-! Within one iteration, the prefix of a selected branch has
    already performed the first read. No write can intervene. -/
namespace RepeatedIndex

def read (columns : Nat → Nat → Option Int) (bank : Nat → Int)
    (array index : Nat) : Option Int :=
  if bank index < 0 then none else columns array (bank index).toNat

variable {cols cols' : Nat → Nat → Option Int} {bank bank' : Nat → Int}
    {a i : Nat}

theorem unchanged (same : cols' a = cols a) (stable : bank' i = bank i) :
    read cols' bank' a i = read cols bank a i := by
  simp only [read, stable, same]

theorem shared (same : cols' a = cols a) (stable : bank' i = bank i)
    (between : Int → Option α) (finish : Int → α → Option β) :
    (do let x ← read cols bank a i
        let b ← between x
        let y ← read cols' bank' a i
        finish y b) =
    (do let x ← read cols bank a i
        let b ← between x
        finish x b) := by
  rw [unchanged same stable]
  cases read cols bank a i with
  | none => rfl
  | some x =>
    change (between x >>= fun b => some x >>= fun y => finish y b) =
      (between x >>= fun b => finish x b)
    rfl

#print axioms unchanged
#print axioms shared
end RepeatedIndex
