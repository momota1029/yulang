import Fresh.IntervalProbe
import Fresh.IntervalIndexed

namespace Fresh.Interval.Probe
open Method LetPoly

structure Analysis where
  lower : Refine.I → List Refine.I
  trials : Nat

def analyze (cs : Constraints) : Analysis :=
  let c := Indexed.build cs
  ⟨c.g.lower,c.s.trials⟩

def Analysis.sees (r : Analysis) (slot : Nat) (owner : String) :=
  (r.lower (.hole slot)).any fun t => match t with
    | .field key _ => decide (key = owner)
    | _ => false

theorem sees_eq (cs slot owner) :
    (analyze cs).sees slot owner = Block.sees (saturate cs) slot owner := by
  apply Bool.eq_iff_iff.mpr
  rw [Analysis.sees,List.any_eq_true,Block.sees_exact]
  have mem (a k) : Refine.I.field k a ∈ (analyze cs).lower (.hole slot) ↔
      (.field k a,.hole slot) ∈ saturate cs := by
    rw [analyze]
    simp [(Indexed.build cs).inv.rows.lo,(Indexed.build cs).edge]
  constructor
  · rintro ⟨t,m,h⟩
    cases t <;> simp at h
    subst owner
    exact ⟨_,(mem _ _).mp m⟩
  · rintro ⟨a,m⟩
    exact ⟨_,(mem a owner).mpr m,by simp⟩

def Analysis.pick (r : Analysis) (slot : Nat) (key : String) (registry : List Member) :=
  Block.unique (registry.filter fun m =>
    decide (m.key = key) && r.sees (outer slot) m.owner).eraseDups

theorem analyze_pick (cs slot key ms) :
    (analyze cs).pick slot key ms = pick (saturate cs) slot key ms := by
  simp only [Analysis.pick,pick,sees_eq]

end Fresh.Interval.Probe
