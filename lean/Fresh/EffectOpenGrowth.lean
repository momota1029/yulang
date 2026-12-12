import Fresh.EffectOpenSyntax

/-! Extending an input is pointwise inclusion. It need not preserve order
    or multiplicities, and an extension may add to an already visible tag. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

structure Grows (a b : Assignment n) : Prop where
  vals : ∀ i, a.vals i ⊆ b.vals i
  rows : ∀ i, a.rows i ⊆ b.rows i

theorem Grows.refl (a : Assignment n) : Grows a a := ⟨fun _ _ => id,fun _ _ => id⟩

variable {a b : Assignment n}

theorem Grows.value (g : Grows a b) (d : Ty) : d.read a.vals ⊆ d.read b.vals := by
  induction d with
  | fixed => exact fun _ => id
  | var i => exact g.vals i
  | plus l r u v =>
    intro _ m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h => u h) (fun h => v h))
  | tagged t d ih => exact List.map_subset _ ih
  | bound p d ih =>
    intro y mem
    obtain ⟨x,m,e⟩ := List.mem_filterMap.mp mem
    exact List.mem_filterMap.mpr ⟨x,ih m,e⟩
  | miss p d ih =>
    intro y mem
    obtain ⟨m,e⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨ih m,e⟩
  | visible l r u v =>
    intro y mem
    obtain ⟨m,x,h,e⟩ := (Scope.visible_exact _ _).mp mem
    exact (Scope.visible_exact _ _).mpr ⟨u m,x,v h,e⟩

theorem Grows.row (g : Grows a b) (r : Eff n) : r.read a.rows ⊆ r.read b.rows := by
  induction r with
  | fixed => exact fun _ => id
  | var i => exact g.rows i
  | plus l r u v =>
    intro _ m
    exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun h => u h) (fun h => v h))
  | without ms r ih =>
    intro y mem
    obtain ⟨m,e⟩ := List.mem_filter.mp mem
    exact List.mem_filter.mpr ⟨ih m,e⟩

theorem Grows.result (g : Grows a b) (s : Result n) : (s.read a).Below (s.read b) :=
  ⟨fun _ m => g.value s.vals m,fun _ m => List.map_subset _ (g.row s.row) m⟩

theorem Grows.test (g : Grows a b) (t : Test) :
    t.check b.vals = true → t.check a.vals = true := by
  cases t with
  | impossible => exact id
  | closed d =>
    simp only [Test.check,decide_eq_true_eq]
    intro e
    have sub := g.value d
    rw [e] at sub
    exact List.subset_nil.mp sub
  | integer d | boolean d =>
    simp only [Test.check,List.all_eq_true]
    exact fun h p m => h p (g.value d m)

theorem Grows.success (g : Grows a b) (p : Plan n) {s} (ok : p.close b = some s) :
    p.close a = some (p.out.read a) ∧ (p.out.read a).Below s := by
  cases Plan.value ok
  refine ⟨?_,g.result p.out⟩
  unfold Plan.close at *
  split at ok
  · rename_i h
    have ea : p.tests.all (Test.check a.vals) = true :=
      List.all_eq_true.mpr fun t m => g.test t (List.all_eq_true.mp h t m)
    simp only [ea,ite_true]
  · contradiction

theorem feasible (x : Term n) (Γ a) :
    (plan x Γ).close a ≠ none ↔ ∃ b s, Grows a b ∧ x.Typing (Γ.read b) s := by
  constructor
  · intro ok
    cases e : (plan x Γ).close a with
    | none => exact False.elim (ok e)
    | some s => exact ⟨a,s,.refl a,(exact ..).mp e⟩
  · rintro ⟨b,s,g,ty⟩
    rw [(g.success _ ((exact ..).mpr ty)).1]
    simp

end Fresh.Effect.Branch.Open
