import Goal.Apply

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.ProducerBranchBounds

/-- Flatten only the outer producer join. The unchanged substitutions of
its branches are witnessed simultaneously, not chosen disjunctively. -/
def alternatives {α : Type} : Ty α .producer → List (Ty α .producer)
  | .union a b => alternatives a ++ alternatives b
  | p => [p]

def divide {α : Type} : Bound α → List (Bound α)
  | .subtype p q => (alternatives p).map (fun branch => .subtype branch q)
  | .accepts p d => (alternatives p).map (fun branch => .accepts branch d)

theorem subtype_branches {α : Type} (a : (q : Polarity) → α → Ty Empty q)
    (p q : Ty α .producer) :
    Subtype (p.subst a) (q.subst a) ↔
      ∀ x ∈ alternatives p, Subtype (x.subst a) (q.subst a) := by
  cases p with
  | union l r =>
    rw [Ty.subst,Order.union_is_join,subtype_branches a l q,subtype_branches a r q]
    simp only [alternatives,List.mem_append]
    constructor
    · rintro ⟨left,right⟩ x mem
      exact mem.elim (left x) (right x)
    · intro h
      exact ⟨fun x ml => h x (.inl ml),fun x mr => h x (.inr mr)⟩
  | _ => simp [alternatives]
termination_by sizeOf p

theorem demand_branches {α : Type} (a : (q : Polarity) → α → Ty Empty q)
    (p : Ty α .producer) (d : Ty α .demand) :
    Accepts CastTable.empty (p.subst a) (d.subst a) ↔
      ∀ x ∈ alternatives p, Accepts CastTable.empty (x.subst a) (d.subst a) := by
  cases p with
  | union l r =>
    rw [Ty.subst,Order.accepts_union_iff,demand_branches a l d,demand_branches a r d]
    simp only [alternatives,List.mem_append]
    constructor
    · rintro ⟨left,right⟩ x mem
      exact mem.elim (left x) (right x)
    · intro h
      exact ⟨fun x ml => h x (.inl ml),fun x mr => h x (.inr mr)⟩
  | _ => simp [alternatives]
termination_by sizeOf p

theorem equivalent_bound {α : Type} (a : (q : Polarity) → α → Ty Empty q) (b : Bound α) :
    Apply.Holds a b ↔ ∀ row ∈ divide b, Apply.Holds a row := by
  cases b with
  | subtype p q =>
    exact (subtype_branches a p q).trans (by simp [divide,Apply.Holds,List.mem_map])
  | accepts p d =>
    exact (demand_branches a p d).trans (by simp [divide,Apply.Holds,List.mem_map])

def proposalView (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.flatMap divide,s.body⟩

theorem same_instances (s : Scheme) (t : MonoTy) :
    (proposalView s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,good,checks,body⟩
    refine ⟨a,good,?_,body⟩
    intro b used
    have ok := (equivalent_bound a b).mpr (fun r seen => by
      have inside : r ∈ (proposalView s).bounds := List.mem_flatMap.mpr ⟨b,used,seen⟩
      cases r <;> exact checks _ inside)
    cases b <;> exact ok
  · rintro ⟨a,good,checks,body⟩
    refine ⟨a,good,?_,body⟩
    intro row member
    obtain ⟨b,used,seen⟩ := List.mem_flatMap.mp member
    have before : Apply.Holds a b := by cases b <;> exact checks _ used
    have now := (equivalent_bound a b).mp before row seen
    cases row <;> exact now

#print axioms same_instances
end Yulang.Goal.ProducerBranchBounds
