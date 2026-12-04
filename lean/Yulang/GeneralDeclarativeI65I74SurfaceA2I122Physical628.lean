import Yulang.GeneralDeclarativeI65I74SurfaceA2I122Goal628

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
open SurfaceA1Goal570 (receiverType itemType)

def before628 (f : Document) (seed : Nat) : Assignment :=
  [(receiverType f.producerAt,.singletonList seed),(itemType f.producerAt,.nominal seed)]

def afterChild628 (f : Document) (i seed v : Nat) : Assignment :=
  before628 f seed ++ [(generatedAt f i,.nominal v)]

def afterProducer628 (f : Document) (i seed v : Nat) : Assignment :=
  afterChild628 f i seed v ++ [(parentAt f i,.singletonList v)]

theorem parent_band (f : Document) (i : Nat) :
    parentAt f i = 4*f.size + 2*i := by
  rfl

theorem projection_cells_separate (f : Document) {i : Nat} (p : i < f.size) :
    receiverType f.producerAt < parentAt f i ∧ itemType f.producerAt < parentAt f i ∧
    receiverType f.consumerAt < parentAt f i ∧ parentAt f i < generatedAt f i ∧
    receiverType f.producerAt < receiverType f.consumerAt ∧
    itemType f.producerAt < receiverType f.consumerAt := by
  rw [parent_band]
  unfold receiverType itemType Document.producerAt Document.consumerAt Document.size at *
  unfold generatedAt Document.size
  omega

theorem projection_addresses_are_source_separated (f : Document) {i j : Nat}
    (hi : i < f.size) (hj : j < f.size) :
    generatedAt f i ≠ parentAt f j ∧
    (generatedAt f i = generatedAt f j ↔ i = j) := by
  rw [parent_band]
  unfold generatedAt
  omega

/-- The ambient release binder is absent before the two writes, and
the generated variable and new argument are actually read from their
own locations. No guessed type is given to the ordinary solve. -/
theorem fresh_local_projection_and_release (f : Document) (i seed v : Nat) (hi : i < f.size) :
    known (before628 f seed) (receiverType f.consumerAt) = none ∧
    known (afterChild628 f i seed v) (generatedAt f i) = some (.nominal v) ∧
    ∃ state, solveSingleGround (afterProducer628 f i seed v)
        ⟨parentAt f i,receiverType f.consumerAt,.equal⟩ = some state ∧
      known state (receiverType f.consumerAt) = some (.singletonList v) := by
  obtain ⟨p1,p2,q,sep,h1,h2⟩ := projection_cells_separate f hi
  have g1 := Nat.ne_of_lt (Nat.lt_trans p1 sep)
  have g2 := Nat.ne_of_lt (Nat.lt_trans p2 sep)
  have gq := Nat.ne_of_lt (Nat.lt_trans q sep)
  have np := Nat.ne_of_lt sep
  have old : known (before628 f seed) (receiverType f.consumerAt) = none := by
    simp [before628,known,List.find?,beq_false_of_ne (Nat.ne_of_lt h1),beq_false_of_ne (Nat.ne_of_lt h2)]
  have child : known (afterChild628 f i seed v) (generatedAt f i) = some (.nominal v) := by
    simp [afterChild628,before628,known,List.find?,beq_false_of_ne g1,beq_false_of_ne g2]
  have no : known (afterProducer628 f i seed v) (receiverType f.consumerAt) = none := by
    simp [afterProducer628,afterChild628,before628,known,List.find?,beq_false_of_ne (Nat.ne_of_lt h1),
      beq_false_of_ne (Nat.ne_of_lt h2),beq_false_of_ne (Ne.symm gq),beq_false_of_ne (Ne.symm (Nat.ne_of_lt q))]
  have assigned : known (afterProducer628 f i seed v) (parentAt f i) = some (.singletonList v) := by
    simp [afterProducer628,afterChild628,before628,known,List.find?,beq_false_of_ne (Nat.ne_of_lt p1),
      beq_false_of_ne (Nat.ne_of_lt p2),beq_false_of_ne (Ne.symm np)]
  let state : Assignment := (receiverType f.consumerAt,.singletonList v) :: afterProducer628 f i seed v
  refine ⟨old,child,state,?_,?_⟩
  · simp [solveSingleGround,no,assigned,state]
  · simp [known,state,List.find?]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I122
