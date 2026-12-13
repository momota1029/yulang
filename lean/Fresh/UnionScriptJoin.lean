import Fresh.UnionSafe

/-! §6.5. Script control has already executed a single branch. Its
    selected result is live. The other slot can still contain an old
    value and need not have its static type at this point. -/
namespace Fresh.Interval.UnionFlow.ScriptJoin

def read (out test left right : Nat) : Expr :=
  .branch out (.read test) (.read left) (.read right)

theorem typed (use s ns out test left right) :
    Typed use s ns (read out test left right) ↔
      test ∈ ns ∧ Sub (s test) (atom .bool) ∧ left ∈ ns ∧ right ∈ ns ∧
        Sub (join (s left) (s right)) (s out) := by
  rfl

/-- Principal result in a fresh slot, even when the two tags differ.
    Demand flows to both producers independently of the runtime test. -/
theorem demand (a b u : Ty Base) :
    (∃ t, Sub (join a b) t ∧ Sub t u) ↔ Sub a u ∧ Sub b u := by
  constructor
  · rintro ⟨t,l,h⟩
    exact ⟨fun k x => h k (l k (.inl x)),fun k x => h k (l k (.inr x))⟩
  · rintro ⟨l,r⟩
    exact ⟨join a b,fun _ x => x,fun k x => Or.elim x (l k) (r k)⟩

theorem selected (f s out test left right) (b : Bool) (h : s test = Value.bit b) :
    eval f s (read out test left right) = .ok (s (if b then left else right)) := by
  cases b <;> simp only [read,eval,Outcome.bind,h] <;> rfl

theorem live (f s out test left right) (b : Bool) (h : s test = Value.bit b)
    (a c : Ty Base) (v : Value) (ok : s (if b then left else right) = v)
    (fits : (if b then a else c) v.kind) :
    eval f s (read out test left right) = .ok v ∧ join a c v.kind := by
  rw [selected f s out test left right b h,ok]
  cases b
  · exact ⟨rfl,.inr fits⟩
  · exact ⟨rfl,.inl fits⟩

end Fresh.Interval.UnionFlow.ScriptJoin
