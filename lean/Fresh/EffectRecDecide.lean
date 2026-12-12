import Fresh.EffectRecDemand

namespace Fresh.Effect.Branch.Regular.Demand
variable {N A Q : Type} [DecidableEq Q] [DecidableEq N]
variable (m : Demand A Q)

theorem checked {g : Table N A} {i x} (p : Path g i x) {start q}
    (mem : q ∈ m.states start) (ok : (i,q) ∉ m.bad g start) : m.Allows q x := by
  have here {i q h} (a : (i,h) ∈ g) (b : q ∈ m.states start) (c : (i,q) ∉ m.bad g start) :
      m.localOK q h.symbol := by
    apply (m.exact ..).mp
    cases e : m.test q h.symbol with
    | false => exact False.elim (c (m.stopped a b e))
    | true => rfl
  induction p generalizing q with
  | atom h | bit h => exact here h mem ok
  | edge h _ ih =>
    refine ⟨here h mem ok,?_⟩
    intro r e
    exact ih (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,e,rfl⟩))
      (fun bad => ok (m.backtrack h e bad))

def Counter (g : Table N A) (a : N × Q) := ∃ x, Path g a.1 x ∧ ¬ m.Allows a.2 x

theorem counter [DecidableEq A] {rs : System N A} {a q} (b : a ∈ m.bad (solve rs) q) :
    m.Counter (solve rs) a := by
  apply Horn.least (P := m.Counter (solve rs)) _ (by simp) _ b
  intro c g f
  rcases List.mem_append.mp g with g|g
  · obtain ⟨⟨i,h⟩,memb,g⟩ := List.mem_flatMap.mp g
    obtain ⟨r,_,g⟩ := List.mem_flatMap.mp g
    unfold stop at g
    split at g
    · contradiction
    · rename_i no
      obtain ⟨x,d⟩ := productive memb
      rw [List.mem_singleton] at g
      subst c
      refine ⟨x,path_iff.mpr ⟨_,memb,d⟩,?_⟩
      intro ok
      have bad := m.local_of ok
      rw [d.symbol_eq] at bad
      exact no ((m.exact ..).mpr bad)
  · obtain ⟨⟨i,h⟩,memb,g⟩ := List.mem_flatMap.mp g
    obtain ⟨⟨u,t,v⟩,e,g⟩ := List.mem_flatMap.mp g
    cases h with
    | edge s j =>
      by_cases eq : s = t
      · subst s
        simp [back] at g
        subst c
        obtain ⟨x,p,no⟩ := f (j,v) (.head _)
        exact ⟨.tag t x,.edge memb p,fun yes => no (yes.2 v e)⟩
      · simp [back,eq] at g
    | _ => contradiction

theorem check_exact [DecidableEq A] (rs : System N A) (i q) :
    m.check (solve rs) i q = true ↔ ∀ x, Path (solve rs) i x → m.Allows q x := by
  rw [check,decide_eq_true_eq]
  constructor
  · exact fun h _ p => m.checked p (.head _) h
  · intro ok b
    obtain ⟨x,p,no⟩ := m.counter b
    exact no (ok x p)

theorem rejected [DecidableEq A] (rs : System N A) (i q) :
    m.check (solve rs) i q = false ↔ ∃ x, Path (solve rs) i x ∧ ¬ m.Allows q x := by
  constructor
  · intro h
    by_cases e : (i,q) ∈ m.bad (solve rs) q
    · exact m.counter e
    · simp [check,e] at h
  · rintro ⟨x,p,no⟩
    cases h : m.check (solve rs) i q with
    | false => rfl
    | true => exact False.elim (no ((m.check_exact ..).mp h x p))

end Fresh.Effect.Branch.Regular.Demand
