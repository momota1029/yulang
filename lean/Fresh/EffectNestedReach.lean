import Fresh.EffectNestedNeed

/-! Traverse the product of the inferred row and the demand.
    Reachability is independent of the assignment of structural types. -/
namespace Fresh.Effect.Branch.Regular.Nested.Policy
variable {N : Type} {k : Nat} (m : Policy k)

def step (e : Nat × String × Nat) (a : N × Head N (Ref k)) :
    List (Horn.Clause (N × Nat)) :=
  match a.2 with
  | .edge t j => if t = e.2.1 then [⟨(j,e.2.2),[(a.1,e.1)]⟩] else []
  | _ => []

def rules (g : Table N (Ref k)) :=
  g.flatMap fun a => m.edges.flatMap fun e => step e a

variable [DecidableEq N]

def reach (g : Table N (Ref k)) (i q) := Horn.close (m.rules g) [(i,q)]

theorem start (g : Table N (Ref k)) (i q) : (i,q) ∈ m.reach g i q :=
  Horn.keep _ _ (.head _)

theorem next {g : Table N (Ref k)} {i q j r t l u}
    (a : (j,r) ∈ m.reach g i q) (h : (j,.edge t l) ∈ g) (e : (r,t,u) ∈ m.edges) :
    (l,u) ∈ m.reach g i q := by
  apply Horn.closed (m.rules g) [(i,q)] ⟨(l,u),[(j,r)]⟩ _ (by simpa [reach] using a)
  exact List.mem_flatMap.mpr ⟨_,h,List.mem_flatMap.mpr ⟨_,e,by simp [step]⟩⟩

theorem transfer {g : Table N (Ref k)} {i q j r le}
    (ok : ∀ x, Path g i x → m.Allows le q x)
    (a : (j,r) ∈ m.reach g i q) : ∀ x, Path g j x → m.Allows le r x := by
  apply Horn.least (P := fun b => ∀ x, Path g b.1 x → m.Allows le b.2 x) _ _ _ a
  · intro c mem f
    obtain ⟨⟨l,h⟩,b,mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨u,t,v⟩,e,mem⟩ := List.mem_flatMap.mp mem
    cases h with
    | edge name dst =>
      by_cases eq : name = t
      · subst name
        simp [step] at mem
        subst c
        exact fun x p => (f (l,u) (.head _) _ (.edge b p)).2 v e
      · simp [step,eq] at mem
    | _ => contradiction
  · intro s h
    rw [List.mem_singleton] at h
    subst s
    exact ok

def collect (g : Table N (Ref k)) (i : N) (q : Nat) : List (Need k) :=
  (m.reach g i q).flatMap fun s =>
    (g.filter fun a => decide (a.1 = s.1)).map fun a => m.test s.2 a.2.symbol

theorem collect_iff (g : Table N (Ref k)) (i q le) :
    (∀ e ∈ m.collect g i q, e.Holds le) ↔
    ∀ j r, (j,r) ∈ m.reach g i q → ∀ h, (j,h) ∈ g → (m.test r h.symbol).Holds le := by
  constructor
  · intro f j r a h b
    exact f _ (List.mem_flatMap.mpr ⟨_,a,List.mem_map.mpr
      ⟨_,List.mem_filter.mpr ⟨b,decide_eq_true rfl⟩,rfl⟩⟩)
  · intro f e mem
    obtain ⟨⟨j,r⟩,a,b⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨l,h⟩,p,rfl⟩ := List.mem_map.mp b
    simp only [List.mem_filter,decide_eq_true_eq] at p
    obtain ⟨p,rfl⟩ := p
    exact f _ _ a _ p

theorem collect_exact (rs : System N (Ref k)) (i q le) :
    (∀ e ∈ m.collect (solve rs) i q, e.Holds le) ↔
    ∀ x, Path (solve rs) i x → m.Allows le q x := by
  rw [collect_iff]
  constructor
  · intro f x p
    have a := m.start (solve rs) i q
    -- Use a general reached state in the induction.
    suffices go : ∀ u v y, (u,v) ∈ m.reach (solve rs) i q → Path (solve rs) u y →
        m.Allows le v y from go i q x a p
    intro u v y b h
    induction h generalizing v with
    | atom e | bit e => exact f _ _ b _ e
    | edge e _ ih => exact ⟨f _ _ b _ e,fun _ step => ih _ (m.next b e step)⟩
  · intro ok j r a h b
    obtain ⟨x,d⟩ := productive b
    have localOK := local_of (m.transfer ok a x (path_iff.mpr ⟨_,b,d⟩))
    rw [d.symbol_eq] at localOK
    exact localOK

end Fresh.Effect.Branch.Regular.Nested.Policy
