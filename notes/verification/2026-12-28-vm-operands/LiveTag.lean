import Fresh.UnionReturnRun

/-! A checked tag indexes a field of its owner's layout. Reserve zero for
    plain values. The owner itself has no reserved value. -/
namespace Fresh.Interval.UnionFlow.Returns.LiveTag

def encode : Datum → Nat × Nat × Value
  | .scalar x => (0, 0, x)
  | .tagged o t x => (o, t + 1, x)

def decode : Nat × Nat × Value → Datum
  | (_, 0, x) => .scalar x
  | (o, t + 1, x) => .tagged o t x

theorem roundtrip (d : Datum) : decode (encode d) = d := by
  cases d <;> rfl

theorem bounded {ds : Catalog} {k : Kind} {r : Row} {d : Datum} {limit : Nat}
    (capacity : ∀ o, (ds o).fields.size ≤ limit) (ok : Matches ds k r d) :
    (encode d).2.1 ≤ limit := by
  cases d with
  | scalar _ => exact Nat.zero_le _
  | tagged o t x =>
    obtain ⟨_, j, field, _⟩ := ok
    simp only [Layout.field, Option.filter_eq_some_iff] at field
    obtain ⟨lt, _⟩ := Array.getElem?_eq_some_iff.mp field.1
    exact Nat.le_trans lt (capacity o)

theorem dispatch_exact (d : Datum) (f : Exec) (owner : Nat) (arms : Array Nat) :
    dispatch f owner arms (decode (encode d)) = dispatch f owner arms d := by
  rw [roundtrip]

#print axioms roundtrip
#print axioms bounded
#print axioms dispatch_exact

end Fresh.Interval.UnionFlow.Returns.LiveTag
