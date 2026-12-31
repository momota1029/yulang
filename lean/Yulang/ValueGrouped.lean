import Yulang.ValueBounds

/-!
# One upper comparison per constrained unknown

A single scan checks independent ground comparisons and collects upper bounds
in reverse encounter order. Folding each bucket from the left then puts the
first upper bound first in the resulting intersection. The map visits only
constrained indices and stops at the first failed group. Its traversal uses
no list of all variables or intermediate list of key-value pairs.

The least valuation already satisfies lowers and flows, including cyclic
flows. Its construction is separate from validation so a different evaluator
of the same valuation can be substituted.
-/
namespace Yulang.ValueBounds.Grouped

open SignedStructural
open StructuralDecisions (checkSigned checkSigned_exact)
variable {n d : Nat} {K : Type u}

local notation "T" => Ty d K
local notation "R" => Directed.Row d K
local notation "V" => Valuation n R
local notation "P" => Problem n R
local notation "Index" => Std.TreeMap (Fin n) (List T)

def meet : List T → T
  | [] => .top
  | x :: xs => xs.foldl (fun rest t => .inter t rest) x

private theorem fold_iff (v x : T) (xs : List T) :
    Subtype v (xs.foldl (fun rest t => .inter t rest) x) ↔
      Subtype v x ∧ ∀ t ∈ xs, Subtype v t := by
  induction xs generalizing x with
  | nil => simp
  | cons y ys ih =>
    rw [List.foldl_cons, ih, List.forall_mem_cons]
    simp only [SignedStructural.Subtype, StructuralBase.inter_is_meet]
    exact ⟨fun ⟨⟨hy,hx⟩,hs⟩ => ⟨hx,hy,hs⟩, fun ⟨hx,hy,hs⟩ => ⟨⟨hy,hx⟩,hs⟩⟩

theorem meet_iff (x : T) (xs : List T) :
    Subtype x (meet xs) ↔ ∀ y ∈ xs, Subtype x y := by
  cases xs with
  | nil => exact iff_of_true (.top x) (by simp)
  | cons y ys => rw [meet, fold_iff, List.forall_mem_cons]

private def add (m : Index) (i : Fin n) (x : T) : Index :=
  m.alter i fun prior => some (x :: prior.getD [])

private def Valid (m : Index) (v : V) : Prop :=
  ∀ i xs, m[i]? = some xs → ∀ t ∈ xs, Subtype (v i) t

private theorem add_valid (m : Index) (i : Fin n) (x : T) (v : V) :
    Valid (add m i x) v ↔ Subtype (v i) x ∧ Valid m v := by
  have atKey : (add m i x)[i]? = some (x :: m[i]?.getD []) := by
    simp [add]
  have elsewhere (j : Fin n) (h : i ≠ j) : (add m i x)[j]? = m[j]? := by
    simp [add, Std.TreeMap.getElem?_alter, h]
  constructor
  · intro ok
    have head := List.forall_mem_cons.mp (ok _ _ atKey)
    refine ⟨head.1, ?_⟩
    intro j ys hit
    by_cases eq : i = j
    · subst j
      simpa [hit] using head.2
    · exact ok j ys ((elsewhere j eq).trans hit)
  · rintro ⟨hx, ok⟩ j ys hit
    by_cases eq : i = j
    · subst j
      rw [atKey] at hit
      cases hit
      refine List.forall_mem_cons.mpr ⟨hx, ?_⟩
      cases e : m[i]? with
      | none => simp
      | some zs => exact ok _ _ e
    · exact ok j ys ((elsewhere j eq).symm.trans hit)

variable [DecidableEq K]

private def collect : P → Index → Option Index
  | [], m => some m
  | .upper i x :: p, m => collect p (add m i x)
  | .check x y :: p, m => if checkSigned x y then collect p m else none
  | .lower .. :: p, m | .flow .. :: p, m => collect p m

private def test (v : V) (_ : Unit) (i : Fin n) (xs : List T) : Option Unit :=
  if checkSigned (v i) (meet xs) then some () else none

private def verify (v : V) (m : Index) : Option Unit :=
  m.foldlM (test v) ()

private theorem verify_iff (v : V) (m : Index) : verify v m = some () ↔ Valid m v := by
  have aux (entries : List (Fin n × List T)) :
      entries.foldlM (fun u e => test v u e.1 e.2) () = some () ↔
        ∀ e ∈ entries, ∀ t ∈ e.2, Subtype (v e.1) t := by
    induction entries with
    | nil => simp
    | cons e es ih =>
      rw [List.foldlM_cons, List.forall_mem_cons]
      unfold test at *
      split
      · rename_i hit
        have yes := (meet_iff _ _).mp ((checkSigned_exact _ _).mp hit)
        rw [and_iff_right yes]
        exact ih
      · rename_i miss
        have no := mt ((checkSigned_exact _ _).trans (meet_iff _ _)).mpr miss
        exact iff_of_false (by simp) (fun ok => no ok.1)
  rw [verify, Std.TreeMap.foldlM_eq_foldlM_toList, aux]
  simp only [Valid, Prod.forall, Std.TreeMap.mem_toList_iff_getElem?_eq_some]

private theorem collect_iff (p : P) (v : V) (forward : LowerModels RowLe p v) (m : Index) :
    (collect p m).bind (verify v) = some () ↔ Valid m v ∧ Models RowLe p v := by
  induction p generalizing m with
  | nil => simp [collect, verify_iff, Models]
  | cons c p ih =>
    rw [LowerModels, List.forall_mem_cons] at forward
    specialize ih forward.2
    rw [Models, List.forall_mem_cons]
    cases c with
    | lower | flow =>
      rw [collect, ih]
      exact and_congr_right fun _ => (and_iff_right forward.1).symm
    | upper i x =>
      rw [collect, ih, add_valid, Constraint.Holds]
      exact ⟨fun ⟨⟨hx,ok⟩,hp⟩ => ⟨ok,hx,hp⟩, fun ⟨ok,hx,hp⟩ => ⟨⟨hx,ok⟩,hp⟩⟩
    | check x y =>
      rw [collect, Constraint.Holds]
      split
      · rename_i hit
        rw [ih, and_iff_right ((checkSigned_exact _ _).mp hit)]
        rfl
      · rename_i miss
        exact iff_of_false (by simp) (fun h => miss ((checkSigned_exact _ _).mpr h.2.1))

/-- Validate only the remaining obligations of a valuation obtained by
forward propagation. The equality theorem requires that it computes least. -/
def solveWith (p : P) (v : V) : Option V :=
  ((collect p ∅).bind (verify v)).map (fun _ => v)

theorem solveWith_eq (p : P) (v : V) (h : v = least p) :
    solveWith p v = ValueBounds.solve checkSigned p := by
  subst v
  have empty : Valid ∅ (least p) := by simp [Valid]
  have same := (collect_iff p _ (least_lowerModels RowLe p) ∅).trans
    ((and_iff_right empty).trans (accepts_exact checkSigned checkSigned_exact p _).symm)
  unfold solveWith ValueBounds.solve
  cases e : (collect p ∅).bind (verify (least p)) with
  | none =>
    have no := mt same.mpr (show (collect p ∅).bind (verify (least p)) ≠ some () by simp [e])
    simp [no]
  | some u => cases u; simp [same.mp e]

def solve (p : P) : Option V := solveWith p (least p)

theorem solve_eq (p : P) : solve p = ValueBounds.solve checkSigned p :=
  solveWith_eq p _ rfl

end Yulang.ValueBounds.Grouped
