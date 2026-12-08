import Goal.Spec

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.Order

theorem subtype_refl (t : MonoTy) : Subtype t t := by
  intro _ _ h
  exact h

theorem subtype_trans {a b c : MonoTy} (ab : Subtype a b) (bc : Subtype b c) :
    Subtype a c := by
  intro casts demand h
  exact ab casts demand (bc casts demand h)

theorem never_accepts_all_demands (casts : CastTable) (demand : Demand) :
    Accepts casts .never demand := by
  intro depth probe _
  cases depth <;> cases probe <;> trivial

theorem never_is_bottom (t : MonoTy) : Subtype .never t := by
  intro casts demand _
  exact never_accepts_all_demands casts demand

theorem accepts_union_iff (casts : CastTable) (a b : MonoTy) (d : Demand) :
    Accepts casts (.union a b) d ↔ Accepts casts a d ∧ Accepts casts b d := by
  constructor
  · intro h
    constructor
    · intro k q test
      have pair := h k q test
      cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]
    · intro k q test
      have pair := h k q test
      cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]
  · rintro ⟨A,B⟩ k q test
    have l := A k q test
    have r := B k q test
    cases k <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

theorem union_is_join (a b c : MonoTy) :
    Subtype (.union a b) c ↔ Subtype a c ∧ Subtype b c := by
  constructor
  · intro h
    exact ⟨fun casts d hC => ((accepts_union_iff casts a b d).mp (h casts d hC)).1,
      fun casts d hC => ((accepts_union_iff casts a b d).mp (h casts d hC)).2⟩
  · rintro ⟨A,B⟩ casts d hC
    exact (accepts_union_iff casts a b d).mpr ⟨A casts d hC,B casts d hC⟩


/-- On a demand, a probe is contributed by either side of an intersection. -/
theorem demand_inter_probes (casts : CastTable) (left right : Demand) (depth : Nat) (probe : Probe) :
    probe.holdsAt casts depth (.inter left right) ↔
      probe.holdsAt casts depth left ∨ probe.holdsAt casts depth right := by
  cases depth <;> cases probe <;> simp [Probe.holdsAt, Probe.step]

/-- Checking a shared argument against two simultaneous requirements does
not require picking the same observation witness in both components. -/
theorem accepts_inter_iff (casts : CastTable) (p : MonoTy) (left right : Demand) :
    Accepts casts p (.inter left right) ↔ Accepts casts p left ∧ Accepts casts p right := by
  constructor
  · intro h
    exact ⟨fun k q obs => h k q ((demand_inter_probes _ _ _ _ _).mpr (.inl obs)),
      fun k q obs => h k q ((demand_inter_probes _ _ _ _ _).mpr (.inr obs))⟩
  · rintro ⟨l,r⟩ k q obs
    rcases (demand_inter_probes _ _ _ _ _).mp obs with h | h
    · exact l k q h
    · exact r k q h

end Yulang.Goal.Order
