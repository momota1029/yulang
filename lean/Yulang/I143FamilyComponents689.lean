import Yulang.I143PlanGround689

/-! Finite closure of family-center equality obligations. The labels
are opaque component representatives used only to test equivalence.
Their numeric values are not operation keys or chosen family types. -/
namespace Yulang.I143.C689.FamilyComponents
abbrev Edge (n : Nat) := Fin n × Fin n

inductive Reach (edges : List (Edge n)) : Fin n → Fin n → Prop
  | refl : Reach edges x x
  | step : (x,y) ∈ edges → Reach edges x y
  | symm : Reach edges x y → Reach edges y x
  | trans : Reach edges x y → Reach edges y z → Reach edges x z

def collapse (e : Edge n) (old : Fin n → Nat) (x : Fin n) : Nat :=
  if old x = old e.2 then old e.1 else old x

def labels : List (Edge n) → Fin n → Nat
  | [] => Fin.val
  | e::tail => collapse e (labels tail)

theorem retains_equality (e : Edge n) (old : Fin n → Nat) {x y : Fin n}
    (same : old x = old y) : collapse e old x = collapse e old y := by
  simp only [collapse,same]

theorem new_edge (e : Edge n) (old : Fin n → Nat) :
    collapse e old e.1 = collapse e old e.2 := by
  by_cases same : old e.1 = old e.2 <;> simp [collapse,same]

theorem monotone {xs ys : List (Edge n)} (sub : ∀ e ∈ xs, e ∈ ys) {x y : Fin n}
    (path : Reach xs x y) : Reach ys x y := by
  induction path with
  | refl => exact .refl
  | step e => exact .step (sub _ e)
  | symm _ h => exact .symm h
  | trans _ _ h k => exact .trans h k

theorem edges_share (edges : List (Edge n)) (e : Edge n) (h : e ∈ edges) :
    labels edges e.1 = labels edges e.2 := by
  induction edges with
  | nil => cases h
  | cons a tail ih =>
    rcases List.mem_cons.mp h with eq | rest
    · subst a
      exact new_edge e (labels tail)
    · exact retains_equality a (labels tail) (ih rest)

theorem path_to_labels (edges : List (Edge n)) {x y : Fin n} (path : Reach edges x y) :
    labels edges x = labels edges y := by
  induction path with
  | refl => rfl
  | @step x y h => exact edges_share edges (x,y) h
  | symm _ ih => exact ih.symm
  | trans _ _ a b => exact a.trans b

theorem label_sound (edges : List (Edge n)) (x y : Fin n) (same : labels edges x = labels edges y) :
    Reach edges x y := by
  induction edges generalizing x y with
  | nil =>
    have ex : x = y := Fin.ext same
    subst y
    exact .refl
  | cons e rest ih =>
    let old := labels rest
    have sub : ∀ p ∈ rest, p ∈ e::rest := fun _ p => List.mem_cons_of_mem _ p
    have fromOld (s t : Fin n) (h : old s = old t) : Reach (e::rest) s t :=
      monotone sub (ih s t h)
    have connected : Reach (e::rest) e.1 e.2 :=
      Reach.step (show (e.1,e.2) ∈ e::rest from List.mem_cons_self)
    change collapse e old x = collapse e old y at same
    by_cases a : old x = old e.2 <;> by_cases b : old y = old e.2
    · exact fromOld _ _ (a.trans b.symm)
    · have tail : old e.1 = old y := by simpa [collapse,a,b] using same
      exact .trans (fromOld _ _ a) (.trans (.symm connected) (fromOld _ _ tail))
    · have head : old x = old e.1 := by simpa [collapse,a,b] using same
      exact .trans (fromOld _ _ head) (.trans connected (fromOld _ _ b.symm))
    · have stayed : old x = old y := by simpa [collapse,a,b] using same
      exact fromOld _ _ stayed

theorem labels_exact (edges : List (Edge n)) (x y : Fin n) :
    labels edges x = labels edges y ↔ Reach edges x y :=
  ⟨label_sound edges x y,path_to_labels edges⟩

theorem same_class_for_any_order (xs ys : List (Edge n))
    (h : ∀ e, e ∈ xs ↔ e ∈ ys) (x y : Fin n) :
    labels xs x = labels xs y ↔ labels ys x = labels ys y := by
  rw [labels_exact,labels_exact]
  exact ⟨monotone (fun e q => (h e).mp q),monotone (fun e q => (h e).mpr q)⟩

end Yulang.I143.C689.FamilyComponents
