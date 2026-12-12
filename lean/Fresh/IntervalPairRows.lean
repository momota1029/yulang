import Fresh.IntervalPairDepthCost

/-! Split the product of lower and upper rows. Rows are keyed by an
    optional lower source and one concrete upper. Two tasks that refer
    to the same row can share its expansion. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def via (g : Graph) (l : Option I) (u : I) : List Task :=
  (g.span u).hi.map fun b => (l,b)

def rows (v : Labels) (g : Graph) (t : Task) : List Task :=
  match t.2 with
  | .field k a => via g (if v k then some a else t.1.map (child false)) a
  | .arr a b =>
    (match t.1 with
      | none => []
      | some l => via g (some a) (child true l)) ++ via g (t.1.map (child false)) b
  | _ => []

def expand (g : Graph) (r : Task) : List Task :=
  (none,r.2) :: (r.1.toList.flatMap (fun a => (g.span a).lo)).map (fun x => (some x,r.2))

private theorem product (g l u) :
    (via g l u).flatMap (expand g) =
      tasks ⟨l.toList.flatMap (fun a => (g.span a).lo),(g.span u).hi⟩ := by
  simp [via,expand,tasks,List.flatMap_map]

theorem rows_exact (v g t) :
    (rows v g t).flatMap (expand g) = next v g t := by
  have empty (xs : List I) : xs.filter (fun _ => false) = [] := by
    induction xs with
    | nil => rfl
    | cons a xs ih => exact ih
  obtain ⟨_|x,y⟩ := t <;> cases y <;>
    simp only [rows,next,List.flatMap_append,product] <;> try rfl
  all_goals try split
  all_goals simp [fragment,Graph.step,Graph.span,child,tasks,empty]

theorem expand_bound (g r) : (expand g r).length ≤ g.ns.length + 1 := by
  obtain ⟨_|x,y⟩ := r <;> simp [expand,Graph.span]
  exact List.length_filter_le _ _

theorem rows_bound (v g t) : (rows v g t).length ≤ 2 * g.ns.length := by
  have one (l u) : (via g l u).length ≤ g.ns.length := by
    rw [via,List.length_map]
    exact List.length_filter_le _ _
  unfold rows
  split
  · exact Nat.le_trans (one _ _) (by omega)
  · rw [List.length_append,Nat.two_mul]
    apply Nat.add_le_add _ (one _ _)
    split
    · simp
    · exact one _ _
  · simp

end Fresh.Interval.Rigid.Pair
