import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphFreeDemand

open Lexical

mutual
  def keys {n : Nat} {p : Polarity} : Ty (Fin n) p → List Nat
    | .param i => [i.val]
    | .arrow d u => keys d ++ keys u
    | .union l r => keys l ++ keys r
    | .inter l r => keys l ++ keys r
    | .record fs => rowKeys fs
    | _ => []
  termination_by structural t => t

  def rowKeys {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List Nat
    | .nil => []
    | .cons _ x tail => keys x ++ rowKeys tail
  termination_by structural fs => fs
end

theorem subs_agree {n : Nat} {p : Polarity} (t : Ty (Fin n) p)
    (a b : Assignment n) (agreement : ∀ i, i.val ∈ keys t → ∀ q, a q i = b q i) :
    t.subst a = t.subst b := by
  revert agreement
  apply Ty.rec (motive_1 := fun _ t =>
    (∀ i, i.val ∈ keys t → ∀ q, a q i = b q i) → t.subst a = t.subst b)
    (motive_2 := fun _ fs =>
    (∀ i, i.val ∈ rowKeys fs → ∀ q, a q i = b q i) → fs.subst a = fs.subst b)
    (t := t)
  case param =>
    intro p i h
    exact h i (by simp [keys]) p
  case arrow =>
    intro p x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case union =>
    intro x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case inter =>
    intro x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case record => intro p fs ih h; exact congrArg Ty.record (ih h)
  case cons =>
    intro p label t rest ih1 ih2 h
    rw [RecordTy.subst,RecordTy.subst,ih1 (fun i seen => h i (List.mem_append_left _ seen)),
      ih2 (fun i seen => h i (List.mem_append_right _ seen))]
  all_goals intros; rfl

/-- Bare demand keys are intentionally not counted here. A reference
to that physical slot anywhere deeper, or in any producer position,
blocks erasure. Separate calls may constrain the bare demand together. -/
def pinnedBy {n : Nat} : Bound (Fin n) → List Nat
  | .subtype p q => keys p ++ keys q
  | .accepts p (.param _) => keys p
  | .accepts p q => keys p ++ keys q

def pinned (s : Scheme) : List Nat := s.bounds.flatMap pinnedBy

def keep {n : Nat} (blocked : List Nat) : Bound (Fin n) → Bool
  | .accepts _ (.param k) => blocked.contains k.val
  | _ => true

def prune (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.filter (keep (pinned s)),s.body⟩

def completeViews {n : Nat} (blocked : List Nat) (a : Assignment n) : Assignment n :=
  fun p i => if blocked.contains i.val then a p i else .any

private theorem agrees {n : Nat} (blocked : List Nat) (a : Assignment n) (i : Fin n)
    (seen : i.val ∈ blocked) (p : Polarity) :
    completeViews blocked a p i = a p i := by
  simp [completeViews,seen]

theorem complete_compatible {n : Nat} (blocked : List Nat) (a : Assignment n)
    (compatible : Intro.Compatible a) : Intro.Compatible (completeViews blocked a) := by
  intro i c depth probe witnesses
  by_cases carries : i.val ∈ blocked
  · simp only [agrees blocked a i carries] at witnesses ⊢
    exact compatible _ _ _ _ witnesses
  · simp only [completeViews,List.contains_iff_mem,carries,ite_false] at witnesses ⊢
    cases depth <;> cases probe <;> exact witnesses

private theorem pinned_bound (s : Scheme) (b : Bound (Fin s.parameters))
    (actual : b ∈ s.bounds) {i : Nat} (marked : i ∈ pinnedBy b) : i ∈ pinned s :=
  List.mem_flatMap.mpr ⟨b,actual,marked⟩

private theorem kept_agreement (s : Scheme) (b : Bound (Fin s.parameters))
    (seen : b ∈ s.bounds) (stay : keep (pinned s) b = true)
    (a : Assignment s.parameters) :
    Apply.Holds a b → Apply.Holds (completeViews (pinned s) a) b := by
  intro holds
  cases b with
  | subtype p q =>
    have left := subs_agree p _ a (fun i used =>
      agrees _ a i (pinned_bound s _ seen (List.mem_append_left _ used)))
    have right := subs_agree q _ a (fun i used =>
      agrees _ a i (pinned_bound s _ seen (List.mem_append_right _ used)))
    simpa only [Apply.Holds,left,right] using holds
  | accepts p d =>
    have left := subs_agree p _ a (fun i used => agrees _ a i
      (pinned_bound s _ seen (by cases d <;> first | exact used | exact List.mem_append_left _ used)))
    have right := subs_agree d _ a (fun i used => by
      apply agrees _ a i
      cases d with
      | param k =>
        have value : i.val = k.val := by simpa [keys] using used
        rw [value]
        simpa [keep,List.contains_iff_mem] using stay
      | _ =>
        exact pinned_bound s _ seen (List.mem_append_right _ used))
    simpa only [Apply.Holds,left,right] using holds

private theorem dropped_trivial (s : Scheme) (b : Bound (Fin s.parameters))
    (gone : ¬ keep (pinned s) b = true) (a : Assignment s.parameters) :
    Apply.Holds (completeViews (pinned s) a) b := by
  cases b with
  | subtype p q => exact False.elim (gone rfl)
  | accepts p d =>
    cases d <;> try exact False.elim (gone rfl)
    rename_i k
    have clear : k.val ∉ pinned s := by simpa [keep,List.contains_iff_mem] using gone
    have top : (Ty.param k : Ty (Fin s.parameters) .demand).subst
        (completeViews (pinned s) a) = .any := by simp [Ty.subst,completeViews,clear]
    rw [Apply.Holds,top]
    exact FunctionOrder.acceptsAny _ _

/-- This transformation preserves *existence*, not all return instances.
The completed assignment may change the body. Decision uses the pruned
constraints, but the original scheme is what inference returns. -/
theorem prune_equisatisfiable (s : Scheme) :
    (∃ t, (prune s).Instance t) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨_,a,coherent,holds,_⟩
    let filled := completeViews (pinned s) a
    refine ⟨s.body.subst filled,filled,complete_compatible _ _ coherent,?_,rfl⟩
    intro b seen
    have valid : Apply.Holds filled b := by
      by_cases stay : keep (pinned s) b = true
      · have inPruned : b ∈ (prune s).bounds := List.mem_filter.mpr ⟨seen,stay⟩
        have valid : Apply.Holds a b := by cases b <;> exact holds _ inPruned
        exact kept_agreement s b seen stay a valid
      · exact dropped_trivial s b stay a
    cases b <;> exact valid
  · rintro ⟨t,a,coherent,holds,body⟩
    refine ⟨t,a,coherent,?_,body⟩
    intro b seen
    have full : b ∈ s.bounds := (List.mem_filter.mp seen).1
    cases b <;> exact holds _ full

#print axioms subs_agree
#print axioms prune_equisatisfiable

end Yulang.Goal.GraphFreeDemand
