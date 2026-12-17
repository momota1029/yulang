import Yulang.ReverseFill
import Yulang.SccKosaraju

/-!
# The concrete transpose has exactly the reference adjacency lists

Each row is read as a half-open interval of the single sources buffer.
The decoding function below is a proof device. Rust walks the interval
directly. `exact` gives list equality, not just equality of reachability.
-/
namespace Yulang.UnifiedInference.SccProjection.CSR

open Components (Edge edges)

def transpose (g : Graph) := make g.size (edges g)

def Buffer.read (s : Buffer) (i : Nat) : List Nat :=
  let first := get s.starts i
  let last := get s.starts (i+1)
  (List.range (last-first)).map fun k => get s.sources (first+k)

def Buffer.decode (n : Nat) (s : Buffer) : Graph := Array.ofFn fun i : Fin n => s.read i

variable {g : Graph} {es : List Edge} {i n : Nat}

theorem start (valid : BoundedBy n es) (h : i ≤ n) :
    get (make n es).starts i = beginAt es i := by
  rw [(complete valid).cursor _ h]
  simp [point]

theorem read_eq (valid : BoundedBy n es) (h : i < n) :
    (make n es).read i = row es i := by
  dsimp only [Buffer.read]
  rw [start valid (Nat.le_of_lt h),start valid h,begin_next,Nat.add_sub_cancel_left]
  apply List.ext_getElem (by simp)
  intro k _ ok
  have saved := (complete valid).stored i h k ok
  rw [List.getElem_map,List.getElem_range]
  simpa [point,List.getElem?_eq_getElem ok] using saved

theorem sizes (valid : Bounded g) :
    let r := transpose g
    r.starts.size = g.size+1 ∧ r.sources.size = Local.arcCount g ∧
    get r.starts 0 = 0 ∧ get r.starts g.size = r.sources.size ∧
    ∀ i, i < g.size → get r.starts i ≤ get r.starts (i+1) ∧
      get r.starts (i+1) ≤ r.sources.size := by
  have ok := bounded _ valid
  have filled := complete ok
  dsimp only [transpose]
  rw [filled.capacity,← Local.edge_count,start ok (Nat.zero_le _),begin_zero,
    start ok (Nat.le_refl _),sentinel ok]
  refine ⟨filled.offsets,rfl,rfl,rfl,?_⟩
  intro i hi
  rw [start ok (Nat.le_of_lt hi),start ok hi]
  exact ⟨monotone _ (by omega),begin_le _ _⟩

private def add (a : Graph) (e : Edge) := a.modify e.1 (e.2 :: ·)

private theorem scatter (a : Graph) (h : i < a.size) (es : List Edge) :
    next ((es.map Prod.swap).foldl add a) i = (row es i).reverse ++ next a i := by
  induction es generalizing a with
  | nil => simp
  | cons e es ih =>
    rw [List.map_cons,List.foldl_cons,ih _ (by simpa [add] using h),row_cons]
    by_cases same : e.2 = i
    · have eq : next (add a e.swap) i = e.1 :: next a i := by
        simp [next,add,same,Array.getElem?_modify] <;> simp [h]
      simp [eq,same]
    · simp [add,next,same,Array.getElem?_modify]

theorem stable (h : i < g.size) :
    next (Kosaraju.reverse g) i = row (edges g) i := by
  let initial : Graph := Array.replicate g.size []
  have h' := scatter initial (i := i) (by simpa [initial] using h) (edges g)
  have empty : next initial i = [] := by simp [next,initial,h]
  rw [empty,List.append_nil] at h'
  have eq : next (Components.transpose g) i = (row (edges g) i).reverse := h'
  rw [Kosaraju.reverse,next,Array.getElem?_map]
  unfold next at eq
  cases q : (Components.transpose g)[i]? <;> rw [q] at eq <;> simpa using congrArg List.reverse eq

theorem exact (valid : Bounded g) : (transpose g).decode g.size = Kosaraju.reverse g := by
  apply Array.ext (by simp [Buffer.decode])
  intro i _ right
  have hi : i < g.size := by simpa using right
  simp only [Buffer.decode,Array.getElem_ofFn]
  have h := stable hi
  rw [next,Array.getElem?_eq_getElem right,Option.getD_some] at h
  exact (read_eq (bounded g valid) hi).trans h.symm

theorem work (valid : Bounded g) :
    (transpose g).starts.size + (transpose g).sources.size =
      g.size + 1 + Local.arcCount g := by
  rw [(sizes valid).1,(sizes valid).2.1]

theorem finish (valid : Bounded g) :
    Kosaraju.finish ((transpose g).decode g.size) = Kosaraju.finish (Kosaraju.reverse g) := by
  rw [exact valid]

end Yulang.UnifiedInference.SccProjection.CSR
