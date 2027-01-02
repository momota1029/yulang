/-! Record projection for the private math layout pass.
    The result also carries the state left by the chosen drawing operation. -/
namespace Kerning

structure Box where
  id : Int
  width : Int
  up : Int
  down : Int
  slot : Int
  rise : Int
  depth : Int
  advance : Int

def edges (b : Box) (id width slot : Int) : Box :=
  { b with id, width, slot, advance := b.advance + (width - b.width) * 1000 }

def fields (b : Box) := (b.id, b.width, b.slot, b.advance)

def restore (b : Box) (r : Int × Int × Int × Int) : Box :=
  let (id, width, slot, advance) := r
  { b with id, width, slot, advance }

variable {S : Type}

-- A failed arm, an unchanged box, and every use of with_edges.
def applyKern (b : Box) : Option (Int × Int × Int) → Box
  | none => b
  | some (id, width, slot) => edges b id width slot

theorem projection (b : Box) (r : Option (S × Option (Int × Int × Int))) :
    r.map (fun (s, k) => (s, restore b (fields (applyKern b k)))) =
      r.map (fun (s, k) => (s, applyKern b k)) := by
  cases r with
  | none => rfl
  | some pair =>
    obtain ⟨s, change⟩ := pair
    cases change <;> rfl

-- A paired or binary wrapper takes priority over the transparent
-- operator case. Only a plain close can forward an operator.
inductive Closing (A : Type) where
  | paired (a : A)
  | binary (a : A)
  | plain (a : A)

variable {A B : Type}

def oldClose (ordinary : A → B) (op : A → B) (test : A → Bool) : Closing A → B
  | .paired a | .binary a => ordinary a
  | .plain a => if test a then op a else ordinary a

theorem priority (ordinary op : A → B) (test : A → Bool)
    (paired binary : Bool) (p b a : A) :
    oldClose ordinary op test
      (if paired then .paired p else if binary then .binary b else .plain a) =
    (if paired then ordinary p else if binary then ordinary b
      else if test a then op a else ordinary a) := by
  cases paired <;> cases binary <;> rfl

#print axioms projection
#print axioms priority
end Kerning
