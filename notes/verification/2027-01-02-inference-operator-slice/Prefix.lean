import Std

/-!
As in OperatorFold, edges point from a consumer to its suppliers.
The relation must include every temporary division edge. A terminal
supplier has no edges of either kind. The caller establishes closure
of completed vertices and the correctness of their answers. This file
does not verify Tarjan's algorithm, stack bookkeeping or Rust code.
-/
namespace Yuami.OperatorPrefix

variable {V L A B : Type} {edge : V → V → Prop} {done : V → Prop}

inductive Path (edge : V → V → Prop) : V → V → Prop where
  | here {v} : Path edge v v
  | step {u v w} : Path edge u v → edge v w → Path edge u w

def Same (edge : V → V → Prop) (x y : V) := Path edge x y ∧ Path edge y x

def Closed (edge : V → V → Prop) (done : V → Prop) :=
  ∀ {u v}, done u → edge u v → done v

def Ready (edge : V → V → Prop) (done : V → Prop) (s : V) :=
  done s ∨ ∀ v, ¬ edge s v

theorem Closed.follow (closed : Closed edge done) {s t : V}
    (start : done s) (p : Path edge s t) : done t := by
  induction p with
  | here => exact start
  | step _ e ih => exact closed ih e

/-- A terminal supplier forms a closed singleton. The edge from the
current vertex rules out mistaking a self-loop for such a supplier. -/
theorem ready_exit (closed : Closed edge done) {x s : V} (current : ¬ done x)
    (e : edge x s) (ready : Ready edge done s) : ¬ Same edge x s := by
  intro same
  rcases ready with completed | terminal
  · exact current (closed.follow completed same.2)
  · have singleton : Closed edge (fun v => v = s) := by
      intro u v eq uv
      subst u
      exact (terminal v uv).elim
    have eq : x = s := singleton.follow rfl same.2
    exact terminal s (eq ▸ e)

/-- The ordinary step may handle internal edges differently. On exits it
uses the whole supplier answer. Labels, duplicates and order are retained.
No commutativity, monotonicity or associativity is assumed. -/
theorem fold_prefix (closed : Closed edge done) {x : V} (current : ¬ done x)
    (front rest : List (L × V)) (initial : A)
    (step : A → L × V → A) (transfer : A → L × V → B → A)
    (immediate answer : V → B)
    (exits : ∀ a (e : L × V), ¬ Same edge x e.2 → step a e = transfer a e (answer e.2))
    (ready : ∀ e ∈ front, edge x e.2 ∧ Ready edge done e.2 ∧ immediate e.2 = answer e.2) :
    rest.foldl step (front.foldl (fun a e => transfer a e (immediate e.2)) initial) =
      (front ++ rest).foldl step initial := by
  induction front generalizing initial with
  | nil => rfl
  | cons e tail ih =>
    obtain ⟨link, ok, eq⟩ := ready e List.mem_cons_self
    have same := exits initial e (@ready_exit V edge done closed x e.2 current link ok)
    simp only [List.cons_append, List.foldl_cons, eq, same]
    exact ih _ (fun f hf => ready f (List.mem_cons_of_mem _ hf))

#print axioms Closed.follow
#print axioms ready_exit
#print axioms fold_prefix
end Yuami.OperatorPrefix
