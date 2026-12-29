import Fresh.UnionReturnRun

/-! Store the owner and variant in two 32-bit fields when both fit.
    In every other case keep the entire original key. -/
namespace Fresh.Interval.UnionFlow.Returns.TagPair

inductive Key where
  | small (owner tag : Fin (2^32))
  | large (owner tag : Nat)

def encode : Datum → Option Key × Value
  | .scalar x => (none, x)
  | .tagged o t x =>
    if h : o < 2^32 ∧ t < 2^32 then (some (.small ⟨o,h.1⟩ ⟨t,h.2⟩), x)
    else (some (.large o t), x)

def decode : Option Key × Value → Datum
  | (none, x) => .scalar x
  | (some (.small o t), x) => .tagged o.val t.val x
  | (some (.large o t), x) => .tagged o t x

theorem roundtrip (d : Datum) : decode (encode d) = d := by
  cases d with
  | scalar _ => rfl
  | tagged o t x =>
    simp only [encode]
    split <;> rfl

theorem dispatch_exact (d : Datum) (f : Exec) (owner : Nat) (arms : Array Nat) :
    dispatch f owner arms (decode (encode d)) = dispatch f owner arms d := by
  rw [roundtrip]

#print axioms roundtrip
#print axioms dispatch_exact

end Fresh.Interval.UnionFlow.Returns.TagPair
