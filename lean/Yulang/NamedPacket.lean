import Std

/-!
# A single evaluated record packet (§4.4)

As in ArmState.restore, a layout determines how many slots to consume.
Here the reconstructed value also contains each nominal owner and the
ordered field keys. The input is a finite tree of already evaluated
fields in declaration order. Type checking, conversions, field lookup
and selection of a common layout for different rows are outside the claim.
-/
namespace Yulang.NamedPacket

mutual
  inductive Value (Key A : Type) where
    | leaf (x : A)
    | record (owner : Nat) (fields : Fields Key A)
  inductive Fields (Key A : Type) where
    | nil
    | cons (name : Key) (value : Value Key A) (rest : Fields Key A)
end

variable {Key A : Type}

-- Erase only the leaf values. The same layout can store other values.
mutual
  def layout : Value Key A → Value Key Unit
    | .leaf _ => .leaf ()
    | .record k fs => .record k (fieldLayout fs)
  def fieldLayout : Fields Key A → Fields Key Unit
    | .nil => .nil
    | .cons name v rest => .cons name (layout v) (fieldLayout rest)
end

mutual
  def stage : Value Key A → List A → List A
    | .leaf x, tail => x :: tail
    | .record _ fs, tail => stageFields fs tail
  def stageFields : Fields Key A → List A → List A
    | .nil, tail => tail
    | .cons _ v rest, tail => stage v (stageFields rest tail)
end

mutual
  def read : Value Key Unit → List A → Option (Value Key A × List A)
    | .leaf _, [] => none
    | .leaf _, x :: tail => some (.leaf x, tail)
    | .record k fs, slots => do
      let (fields, tail) ← readFields fs slots
      return (.record k fields, tail)
  def readFields : Fields Key Unit → List A → Option (Fields Key A × List A)
    | .nil, slots => some (.nil, slots)
    | .cons name v rest, slots => do
      let (x, more) ← read v slots
      let (xs, tail) ← readFields rest more
      return (.cons name x xs, tail)
end

mutual
  /-- No uniqueness or sorting assumption on names or leaf contents.
  The remaining slots belong to the enclosing packet or the next value. -/
  theorem restore (v : Value Key A) (tail : List A) :
      read (layout v) (stage v tail) = some (v, tail) := by
    cases v with
    | leaf => rfl
    | record k fs => rw [layout, stage, read, restoreFields fs tail]; rfl

  theorem restoreFields (fs : Fields Key A) (tail : List A) :
      readFields (fieldLayout fs) (stageFields fs tail) = some (fs, tail) := by
    cases fs with
    | nil => rfl
    | cons name v rest =>
      rw [fieldLayout, stageFields, readFields, restore]
      simp only [Option.bind_eq_bind, Option.bind_some, restoreFields rest tail]
      rfl
end

end Yulang.NamedPacket
