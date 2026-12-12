import Fresh.IntervalRoleEvidence

/-!
Only a receiver with a suspended obligation needs to be matched
against a finite catalog. All other centers still range over arbitrary
finite types. A branch is an ordinary interval formula with its own
private centers.
-/
namespace Fresh.Interval.Scc.Constrained
open Named (Value Term eval)
open LetPoly (Formula Offers)

abbrev Family := List Formula

namespace Family

def Sat (xs : Family) (v : Center.Declarations) (σ : Named.Env) :=
  ∃ p ∈ xs, p.Sat v σ

def both (xs ys : Family) : Family := xs.flatMap fun p => ys.map p.both

def all : List Family → Family
  | [] => [.free []]
  | xs :: rest => both xs (all rest)

def use (xs : Family) (ty : Term) := xs.map fun p => demand p ty

def solve (v : Center.Declarations) : Family → Option Named.Env
  | [] => none
  | p :: ps => match Center.solve v p.clauses with
    | some σ => some (σ ∘ LetPoly.outer)
    | none => solve v ps

theorem one (p v σ) : Sat [p] v σ ↔ p.Sat v σ := by simp [Sat]

theorem both_exact (xs ys v σ) :
    Sat (both xs ys) v σ ↔ Sat xs v σ ∧ Sat ys v σ := by
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨p,mp,e⟩ := List.mem_flatMap.mp mem
    obtain ⟨q,mq,rfl⟩ := List.mem_map.mp e
    exact ⟨⟨_,mp,((Formula.both_exact _ _ _ _).mp h).1⟩,
      ⟨_,mq,((Formula.both_exact _ _ _ _).mp h).2⟩⟩
  · rintro ⟨⟨p,mp,hp⟩,⟨q,mq,hq⟩⟩
    exact ⟨_,List.mem_flatMap.mpr ⟨_,mp,List.mem_map.mpr ⟨_,mq,rfl⟩⟩,
      (Formula.both_exact _ _ _ _).mpr ⟨hp,hq⟩⟩

theorem all_exact (ps v σ) : Sat (all ps) v σ ↔ ∀ xs ∈ ps, Sat xs v σ := by
  induction ps with
  | nil => simp [all,one,Formula.free_exact,Center.Satisfies]
  | cons p ps ih => simp only [all,both_exact,ih,List.forall_mem_cons]

def Gives (xs : Family) (v : Center.Declarations) (ρ : Named.Env) (t : Value) :=
  ∃ p ∈ xs, Offers p v ρ t

theorem use_exact (xs ty v σ) :
    Sat (use xs ty) v σ ↔ ∃ t, Gives xs v σ t ∧ Center.Le v t (eval σ ty) := by
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨p,m,rfl⟩ := List.mem_map.mp mem
    obtain ⟨t,o,le⟩ := (demand_exact _ _ _ _).mp h
    exact ⟨t,⟨_,m,o⟩,le⟩
  · rintro ⟨t,⟨p,m,o⟩,le⟩
    exact ⟨_,List.mem_map.mpr ⟨_,m,rfl⟩,(demand_exact _ _ _ _).mpr ⟨t,o,le⟩⟩

theorem solve_sound {v xs ρ} (h : solve v xs = some ρ) : Sat xs v ρ := by
  induction xs with
  | nil => contradiction
  | cons p ps ih =>
    rw [solve] at h
    split at h
    · rename_i σ ok
      cases h
      exact ⟨_,List.mem_cons_self,σ ∘ LetPoly.inner,by
        rw [LetPoly.unpack]; exact Center.solve_sound ok⟩
    · obtain ⟨q,m,s⟩ := ih h
      exact ⟨_,List.mem_cons_of_mem p m,s⟩

theorem solve_exact (v xs) : (∃ ρ, solve v xs = some ρ) ↔ ∃ ρ, Sat xs v ρ := by
  constructor
  · rintro ⟨_,h⟩; exact ⟨_,solve_sound h⟩
  · induction xs with
    | nil => simp [Sat]
    | cons p ps ih =>
      rintro ⟨ρ,q,mem,s⟩
      rw [solve]
      split
      · exact ⟨_,rfl⟩
      · rename_i miss
        rcases List.mem_cons.mp mem with rfl | m
        · obtain ⟨_,sat⟩ := s
          obtain ⟨_,ok⟩ := (Center.solve_exact _ _).mpr ⟨_,sat⟩
          rw [miss] at ok; contradiction
        · exact ih ⟨_,_,m,s⟩

end Family

namespace Guard
open LetPoly (outer inner weave rename)

/-- Row variables are local to a match. The two inequalities enforce
    equality of the receiver, including at covariant constructors. -/
def branch (r : Guard) (row : Row) (cs : Center.System) : Formula :=
  let x := rename outer r.dot.receiver
  let y := rename inner row.head
  ⟨.le x y :: .le y x :: cs⟩

def choices (r : Guard) (cat : Catalog) : Family :=
  cat.rows.filterMap fun row => (r.discharge row).map (r.branch row)

theorem branch_exact (r : Guard) (row cs v σ) :
    (r.branch row cs).Sat v σ ↔ ∃ τ,
      eval σ r.dot.receiver = eval τ row.head ∧ Center.Satisfies v cs (weave σ τ) := by
  unfold Formula.Sat
  apply exists_congr
  intro τ
  simp only [branch,Center.Satisfies,List.forall_mem_cons,Center.Meaning,ambient_eval,local_eval]
  constructor
  · exact fun ⟨l,u,h⟩ => ⟨Center.antisymm l u,h⟩
  · rintro ⟨eq,h⟩
    exact ⟨by rw [eq]; apply Center.refl,by rw [eq]; apply Center.refl,h⟩

theorem choices_exact (r : Guard) (cat v σ) :
    Family.Sat (r.choices cat) v σ ↔ r.Holds v cat σ := by
  constructor
  · rintro ⟨_,mem,h⟩
    obtain ⟨row,m,ok⟩ := List.mem_filterMap.mp mem
    obtain ⟨cs,found,rfl⟩ := Option.map_eq_some_iff.mp ok
    obtain ⟨τ,eq,sat⟩ := (branch_exact _ _ _ _ _).mp h
    refine ⟨(cat.rows_exact _).mp ⟨_,m,τ,eq.symm⟩,?_⟩
    rw [eq]
    exact (discharge_exact _ m v σ τ eq).mp ⟨_,found,sat⟩
  · rintro ⟨covers,proof⟩
    obtain ⟨row,m,τ,eq⟩ := (cat.rows_exact _).mpr covers
    rw [← eq] at proof
    obtain ⟨cs,found,sat⟩ := (discharge_exact _ m v σ τ eq.symm).mpr proof
    exact ⟨_,List.mem_filterMap.mpr ⟨_,m,Option.map_eq_some_iff.mpr ⟨_,found,rfl⟩⟩,
      (branch_exact _ _ _ _ _).mpr ⟨_,eq.symm,sat⟩⟩

end Guard
end Fresh.Interval.Scc.Constrained
