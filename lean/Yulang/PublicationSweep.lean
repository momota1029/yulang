import Yulang.PublicationFlags

/-!
# One bit per component is enough

The already-processed components obey the path specification. The
remaining bits still say only whether a site is in the pending list.
At the boundary between the two parts, a self-edge reads precisely
that local bit. Every other edge reads a final answer.
-/
namespace Yulang.UnifiedInference.SccProjection.Publication

open Sweep (Group Next extend Schedule)

variable {g : Graph} {slot : Slots} {as : List Group} {pending : List Nat}
    {done : Nat → Prop} {t : Array Bool} {a : Group} {id i j : Nat}

def SlotAt (g : Graph) (slot : Slots) (id : Nat) (a : Group) :=
  ∀ i, i < g.size → (slot i = id ↔ i ∈ a.members)

structure Correct (g : Graph) (slot : Slots) (pending : List Nat)
    (done : Nat → Prop) (t : Array Bool) (id : Nat) : Prop where
  cursor : ∀ i, i < g.size → (done i ↔ slot i < id)
  earlier : ∀ i, i < g.size → done i → (safe t (slot i) ↔ Ready g pending i)
  later : ∀ k, id ≤ k → k < t.size → (safe t k ↔ clean slot pending k)

variable (h : Correct g slot pending done t id) (ok : Next g done a)
  (valid : Bounded g) (hp : ∀ j ∈ pending, j < g.size) (atId : SlotAt g slot id a)
  (limit : id < t.size)

theorem eligible (here : i ∈ a.members) (edge : j ∈ next g i)
    (cursor : ∀ x, x < g.size → (done x ↔ slot x < id)) (ok : Next g done a)
    (valid : Bounded g) (atId : SlotAt g slot id a) : slot j ≤ id := by
  by_cases inside : j ∈ a.members
  · exact Nat.le_of_eq ((atId _ (valid edge)).mpr inside)
  · exact Nat.le_of_lt ((cursor _ (valid edge)).mp (ok.dependencies _ here _ edge inside))

include h ok valid hp atId limit in
theorem Correct.group (here : i ∈ a.members) :
    safe (advance g slot t id a.members) id ↔ Ready g pending i := by
  rw [advance_iff,h.later id (Nat.le_refl _) limit]
  constructor
  · rintro ⟨localSite,before⟩ k blocked path
    have walk : k ∈ a.members ∨ Ready g pending k := by
      clear blocked
      induction path with
      | start => exact .inl here
      | @step u v _ edge ih =>
        by_cases inner : v ∈ a.members
        · exact .inl inner
        right
        rcases ih with inside | ready
        · exact (h.earlier _ (valid edge) (ok.dependencies _ inside _ edge inner)).mp
            (before _ inside _ edge)
        · exact fun j site p => ready _ site ((Path.step .start edge).trans p)
    exact walk.elim
      (fun mem => localSite k blocked ((atId k (hp k blocked)).mpr mem))
      (fun ready => ready k blocked .start)
  · intro ready
    have own : clean slot pending id := by
      intro j mem hit
      exact ready j mem (((ok.exact i).mp here).2.trans
        ((ok.exact j).mp ((atId j (hp j mem)).mp hit)).1)
    refine ⟨own,?_⟩
    intro k member j edge
    by_cases inner : j ∈ a.members
    · rw [(atId j (valid edge)).mpr inner,h.later _ (Nat.le_refl _) limit]
      exact own
    · have p := ((ok.exact i).mp here).2.trans ((ok.exact k).mp member).1
      exact (h.earlier _ (valid edge) (ok.dependencies _ member _ edge inner)).mpr
        (fun x site path => ready x site ((p.step edge).trans path))

include h ok valid hp atId limit in
theorem Correct.next : Correct g slot pending (extend done a)
    (advance g slot t id a.members) (id+1) := by
  constructor
  · intro j hj
    rw [extend,h.cursor _ hj,← atId _ hj]
    omega
  · intro j hj prev
    by_cases same : slot j = id
    · rw [same]; exact h.group ok valid hp atId limit ((atId _ hj).mp same)
    · rw [unchanged same]
      exact h.earlier _ hj (prev.resolve_right (mt (atId j hj).mpr same))
  · intro k hk lk
    rw [advance_size] at lk
    rw [unchanged (by omega)]
    exact h.later k (by omega) lk

end Yulang.UnifiedInference.SccProjection.Publication
