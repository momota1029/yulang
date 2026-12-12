import Fresh.IntervalMemoWitness

/-! A memoized pass can change the order and multiplicity of bounds.
    Membership, all assignments, and all future extensions are preserved. -/
namespace Fresh.Interval.Rigid.Memo
open Refine

variable {v : Labels} {cs out : Constraints}

theorem infer_exact (v cs) : (∃ out, infer v cs = some out) ↔ ∃ ρ, Sat v cs ρ := by
  constructor
  · rintro ⟨out,eq⟩
    obtain ⟨r,h,_⟩ := Option.map_eq_some_iff.mp eq
    exact ⟨_,(sound_checked h).witness⟩
  · rintro ⟨ρ,sat⟩
    obtain ⟨out,eq,_⟩ := (principal v cs ρ).mpr sat
    exact ⟨_,eq⟩

theorem as_reference (ok : infer v cs = some out) :
    ∃ old, Rigid.infer v cs = some old ∧ ∀ e, e ∈ out ↔ e ∈ old := by
  obtain ⟨r,eq,rfl⟩ := Option.map_eq_some_iff.mp ok
  obtain ⟨lr,rl⟩ := agreement eq
  refine ⟨_,(Rigid.infer_exact _ _ _).mpr ⟨⟨_,(sound_checked eq).witness⟩,rfl⟩,?_⟩
  intro e
  simp only [normalize,decompose,List.mem_filter]
  exact and_congr ⟨fun m => lr.edges m,fun m => rl.edges m⟩ Iff.rfl

theorem within_exact (ok : infer v cs = some out) (ρ) :
    Within v out ρ ↔ Sat v cs ρ := by
  obtain ⟨old,h,mem⟩ := as_reference ok
  rw [← Rigid.within_exact h]
  simp only [Within,interval_lo,interval_hi,mem]

theorem add_exact (ok : infer v cs = some out) (extra ρ) :
    Sat v (out ++ extra) ρ ↔ Sat v (cs ++ extra) ρ := by
  obtain ⟨old,h,mem⟩ := as_reference ok
  rw [← Rigid.add_exact h extra ρ]
  simp only [Sat,List.mem_append,mem]

end Fresh.Interval.Rigid.Memo
