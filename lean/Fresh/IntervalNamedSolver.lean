import Fresh.IntervalNamed
import Fresh.IntervalBounds

/-!
Decision and residual constraints for named constructors. The source
quantifiers range over all finite nominal types, independently of the
structural witnesses used by the solver.
-/
namespace Fresh.Interval.Named

def solve (d : Declarations) (cs : Problem) : Option Env :=
  (Interval.solve (compile d cs)).map fun σ => decode d ∘ σ

def normalize (d : Declarations) (cs : Problem) := Interval.normalize (compile d cs)

def infer (d : Declarations) (cs : Problem) := Interval.infer (compile d cs)

def Admits (d : Declarations) (out : Constraints) (ρ : Env) :=
  Interval.Satisfies out (encode d ∘ ρ)

theorem compile_exact (d cs ρ) : Admits d (compile d cs) ρ ↔ Satisfies d cs ρ := by
  constructor
  · intro sat a b mem
    have le := sat _ _ (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)
    exact (encode_exact d _ _).mp (by simpa only [read_encode] using le)
  · intro sat x y mem
    obtain ⟨⟨a,b⟩,m,eq⟩ := List.mem_map.mp mem
    cases eq
    simpa only [read_encode] using (show Fresh.Small.Sub
      (encode d (eval ρ a)) (encode d (eval ρ b)) from encode_mono d (sat a b m))

theorem decode_sound {d cs σ} (sat : Interval.Satisfies (compile d cs) σ) :
    Satisfies d cs (decode d ∘ σ) := by
  intro a b mem
  have le := sat (lower d a) (lower d b) (List.mem_map.mpr ⟨(a,b),mem,rfl⟩)
  simpa only [decode_read] using decode_mono d le

theorem normalize_exact (d cs ρ) :
    Admits d (normalize d cs) ρ ↔ Satisfies d cs ρ :=
  (Interval.normalize_exact _ _).trans (compile_exact _ _ _)

theorem solve_sound {d cs ρ} (ok : solve d cs = some ρ) : Satisfies d cs ρ := by
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp ok
  exact decode_sound (Interval.solve_sound h)

theorem solve_complete {d cs ρ} (sat : Satisfies d cs ρ) :
    ∃ τ, solve d cs = some τ := by
  have ok := Interval.solve_complete ((compile_exact d cs ρ).mpr sat)
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,ok,rfl⟩⟩

theorem solve_exact (d cs) :
    (∃ ρ, solve d cs = some ρ) ↔ ∃ ρ, Satisfies d cs ρ := by
  constructor
  · rintro ⟨ρ,ok⟩; exact ⟨ρ,solve_sound ok⟩
  · rintro ⟨ρ,sat⟩; exact solve_complete sat

theorem rejection (d cs) : solve d cs = none ↔ ¬ ∃ ρ, Satisfies d cs ρ := by
  rw [← solve_exact,← Option.isSome_iff_exists,Option.not_isSome_iff_eq_none]

theorem infer_exact (d cs out) :
    infer d cs = some out ↔ (∃ ρ, Satisfies d cs ρ) ∧ out = normalize d cs := by
  rw [infer,Interval.infer_exact]
  apply and_congr_left
  intro _
  exact ⟨fun ⟨σ,h⟩ => ⟨_,decode_sound h⟩,fun ⟨ρ,h⟩ => ⟨_,(compile_exact _ _ _).mpr h⟩⟩

theorem principal (d cs ρ) :
    (∃ out, infer d cs = some out ∧ Admits d out ρ) ↔ Satisfies d cs ρ :=
  (Interval.principal _ _).trans (compile_exact _ _ _)

theorem intervals_exact (d cs ρ) :
    (∃ out, infer d cs = some out ∧ Interval.Within out (encode d ∘ ρ)) ↔ Satisfies d cs ρ :=
  (Interval.intervals_exact _ _).trans (compile_exact _ _ _)

/-- Add a new demand to a previously inferred table. No witness from
    the first call to the solver is fixed across the two checks. -/
def extend (d : Declarations) (out : Constraints) (extra : Problem) : Option Env :=
  (Interval.solve (out ++ compile d extra)).map fun σ => decode d ∘ σ

private theorem extension_eq {d cs out} (ok : infer d cs = some out) (extra σ) :
    Interval.Satisfies (out ++ compile d extra) σ ↔
      Interval.Satisfies (compile d (cs ++ extra)) σ := by
  simp only [compile,List.map_append]
  exact Interval.add_exact ok _ _

theorem extend_sound {d cs out} (ok : infer d cs = some out) {extra ρ}
    (run : extend d out extra = some ρ) : Satisfies d (cs ++ extra) ρ := by
  obtain ⟨σ,h,rfl⟩ := Option.map_eq_some_iff.mp run
  exact decode_sound ((extension_eq ok _ _).mp (Interval.solve_sound h))

theorem extend_exact {d cs out} (ok : infer d cs = some out) (extra) :
    (∃ ρ, extend d out extra = some ρ) ↔ ∃ ρ, Satisfies d (cs ++ extra) ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨ρ,extend_sound ok h⟩
  · rintro ⟨ρ,sat⟩
    have sub := (extension_eq ok _ _).mpr ((compile_exact _ _ _).mpr sat)
    exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,Interval.solve_complete sub,rfl⟩⟩

end Fresh.Interval.Named
