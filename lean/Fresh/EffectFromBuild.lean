import Fresh.EffectArgsResume

/-! A writer for structural inequalities. Failure here is a static
    source error, e.g. an unbound name. Solve only after all siblings
    (including hidden fields and unevaluated defaults) have contributed. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

abbrev Build (k : Nat) (A : Type) := Option (A × List (Edge k))

namespace Build
variable {k : Nat} {A B : Type}

def pure (x : A) : Build k A := some (x,[])
def bind (m : Build k A) (f : A → Build k B) : Build k B :=
  Option.bind m fun x => (f x.1).map fun y => (y.1,x.2 ++ y.2)

def emit (x y : Ref k) : Build k Unit := some ((),[(x,y)])
def read (x : Option A) : Build k A := x.map (·,[])

def Yields (le : Order k) (m : Build k A) (x : A) :=
  ∃ cs, m = some (x,cs) ∧ SatisfiesEdges le cs

theorem some_iff (le : Order k) (x y : A) (xs) :
    Yields le (some (x,xs)) y ↔ y = x ∧ SatisfiesEdges le xs := by
  constructor
  · rintro ⟨_,eq,h⟩
    cases eq
    exact ⟨rfl,h⟩
  · rintro ⟨rfl,h⟩
    exact ⟨_,rfl,h⟩

theorem pure_iff (le : Order k) (x y : A) :
    Yields le (pure x) y ↔ y = x := by
  simp [pure,some_iff,SatisfiesEdges]

theorem Yields_none (le : Order k) (x : A) : ¬ Yields le none x := by simp [Yields]

theorem read_iff (le : Order k) (x : Option A) (y) :
    Yields le (read x) y ↔ x = some y := by
  cases x <;> simp [read,some_iff,SatisfiesEdges,Yields_none,eq_comm]

theorem emit_iff (le : Order k) (a b u) : Yields le (emit a b) u ↔ le a b := by
  simp [Yields,emit,SatisfiesEdges]

theorem bind_iff (le : Order k) (m : Build k A) (f : A → Build k B) (y : B) :
    Yields le (bind m f) y ↔ ∃ x, Yields le m x ∧ Yields le (f x) y := by
  cases m with
  | none => simp [Yields,bind]
  | some z =>
    obtain ⟨x,xs⟩ := z
    simp only [bind,Option.bind_some,some_iff,and_assoc,exists_eq_left]
    cases f x with
    | none => simp [Yields_none]
    | some p =>
      obtain ⟨b,bs⟩ := p
      simp only [Option.map_some,some_iff,SatisfiesEdges,List.forall_mem_append,and_left_comm]

end Build
end Fresh.Effect.Branch.Regular.Nested.Args.Source
