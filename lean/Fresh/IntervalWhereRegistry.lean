import Fresh.IntervalWhereRule

/-! All child lookups share the caller's visible identities. Selection
    depends only on a matching head. Child failure cannot break a tie. -/
namespace Fresh.Interval.Where

structure Registry where
  visible : List Nat
  rule : Nat → Rule

namespace Registry
variable (r : Registry)

def Valid := ∀ i ∈ r.visible, (r.rule i).Valid

def check := r.visible.all fun i => (r.rule i).check

theorem check_exact : r.check = true ↔ r.Valid := by
  simp only [check,List.all_eq_true,Rule.check_exact,Valid]

def Candidate (g : Goal) (i : Nat) :=
  i ∈ r.visible ∧ (r.rule i).head.Matches g

def Selected (g : Goal) (i : Nat) :=
  r.Candidate g i ∧ ∀ j, r.Candidate g j → j = i

def pick (g : Goal) :=
  Qualified.unique (r.visible.filter fun i => (r.rule i).head.accepts g)

theorem pick_exact (g i) : r.pick g = some i ↔ r.Selected g i := by
  simp only [pick,Qualified.unique_exact,Qualified.Only,List.mem_filter,Pattern.accepts_exact,
    Selected,Candidate]

def Edge (g b : Goal) :=
  ∃ i σ, r.Selected g i ∧ (r.rule i).head.apply σ = g ∧ b ∈ (r.rule i).children σ

def Infinite (g : Goal) :=
  ∃ path : Nat → Goal, path 0 = g ∧ ∀ n, r.Edge (path n) (path (n+1))

variable {r}

theorem Edge.decreases (ok : r.Valid) {g b} (h : r.Edge g b) : b.mass < g.mass := by
  obtain ⟨i,σ,sel,hit,mem⟩ := h
  exact Rule.decreases (ok i sel.1.1) hit mem

theorem terminates (ok : r.Valid) (g) : ¬ r.Infinite g := by
  rintro ⟨path,start,steps⟩
  have bound (n) : (path n).mass + n ≤ g.mass := by
    induction n with
    | zero => simp [start]
    | succ n ih =>
      have lt := Edge.decreases ok (steps n)
      omega
  have bad := bound (g.mass+1)
  omega

/-- A declarative finite derivation, with arbitrary witnesses for
    head matching and a derivation for every premise in the same scope. -/
inductive Derives (r : Registry) : Goal → Dictionary → Prop where
  | intro {g i σ ds ys} :
    r.Selected g i →
    (r.rule i).head.apply σ = g →
    ((r.rule i).children σ).length = ds.length →
    (∀ pair ∈ ((r.rule i).children σ).zip ds, Derives r pair.1 pair.2) →
    (r.rule i).produce σ ds = some ys →
    Derives r g (.node i ys ds)

end Registry
end Fresh.Interval.Where
