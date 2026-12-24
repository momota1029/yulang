/-! A resolved constructor has a finite sequence of fields. The caller
holds child handles outside the recipe's scratch slots. A later child
may use the same recipe, overwriting the entire scratch area. Only
after all children have returned do we copy into the parent recipe. -/
namespace Yulang.UnifiedInference.QualifiedExecution.RecursiveProducts

variable {A R : Type}

inductive Kind where
  | scalar | child | slice

inductive Field (A R : Type) where
  | scalar (v : A)
  | child (root : R)
  | slice (array : R) (lo hi : Nat)

inductive Cell (A R : Type) where
  | scalar (v : A)
  | handle (root : R)
  | offset (i : Nat)

def kind : Field A R → Kind
  | .scalar _ => .scalar
  | .child _ => .child
  | .slice .. => .slice

def stage : List (Field A R) → List (Cell A R) → List (Cell A R)
  | [], tail => tail
  | .scalar v :: fs, tail => .scalar v :: stage fs tail
  | .child r :: fs, tail => .handle r :: stage fs tail
  | .slice a l h :: fs, tail => .handle a :: .offset l :: .offset h :: stage fs tail

def read : List Kind → List (Cell A R) → Option (List (Field A R) × List (Cell A R))
  | [], tail => some ([], tail)
  | .scalar :: ks, .scalar v :: xs =>
    (read ks xs).map fun (fs, rest) => (.scalar v :: fs, rest)
  | .child :: ks, .handle r :: xs =>
    (read ks xs).map fun (fs, rest) => (.child r :: fs, rest)
  | .slice :: ks, .handle a :: .offset l :: .offset h :: xs =>
    (read ks xs).map fun (fs, rest) => (.slice a l h :: fs, rest)
  | _, _ => none

theorem restore (fields : List (Field A R)) (tail : List (Cell A R)) :
    read (fields.map kind) (stage fields tail) = some (fields, tail) := by
  induction fields with
  | nil => rfl
  | cons f fs ih => cases f <;> simp [stage, read, kind, ih]

abbrev Build (A R : Type) :=
  List (Cell A R) → Field A R × List (Cell A R)

def prepare : List (Build A R) → List (Cell A R) → List (Field A R)
  | [], _ => []
  | f :: fs, scratch =>
    let (v, next) := f scratch
    v :: prepare fs next

inductive Stable : List (Build A R) → List (Field A R) → Prop where
  | nil : Stable [] []
  | cons {f : Build A R} {v fs vs} (head : ∀ scratch, (f scratch).1 = v)
      (rest : Stable fs vs) : Stable (f :: fs) (v :: vs)

/-- The hypothesis concerns each child's returned value only. There
is no restriction on its writes to the shared recipe. -/
theorem siblings (builds : List (Build A R)) (fields : List (Field A R))
    (ok : Stable builds fields)
    (scratch : List (Cell A R)) :
    prepare builds scratch = fields := by
  induction ok generalizing scratch with
  | nil => rfl
  | cons head _ ih => simp only [prepare, head, ih]

theorem capture (builds : List (Build A R)) (fields : List (Field A R))
    (ok : Stable builds fields)
    (scratch tail : List (Cell A R)) :
    read (fields.map kind) (stage (prepare builds scratch) tail) = some (fields, tail) := by
  rw [siblings builds fields ok, restore]

/- A slice and its backing store may both be shared. Only the visible
part contributes to the new order. R can also be a key/handle pair. -/
def window (xs : List R) (lo hi : Nat) : List R :=
  (xs.drop lo).take (hi - lo)

theorem leftPart (xs ys : List R) (i : Nat) (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? :=
  List.getElem?_append_left h

theorem rightPart (xs ys : List R) (i : Nat) (h : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? :=
  List.getElem?_append_right h

theorem selected (xs ys : List R) (a b c d : Nat)
    (hab : a ≤ b) (hb : b ≤ xs.length) (hcd : c ≤ d) (hd : d ≤ ys.length) :
    (window xs a b ++ window ys c d).length = b - a + (d - c) := by
  simp only [window, List.length_append, List.length_take, List.length_drop]
  omega

/-- The callback has already produced each value in traversal order.
The claim is about storage, independent of how these values arose. -/
theorem gather (xs : List R) (seed : List R) :
    xs.foldl (fun acc x => acc ++ [x]) seed = seed ++ xs := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih => simp [ih]

end Yulang.UnifiedInference.QualifiedExecution.RecursiveProducts
