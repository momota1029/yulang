import Yulang.GeneralDeclarativeI65I74SurfaceA2I124MultiHeads631

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
set_option linter.unusedSimpArgs false

theorem positional_returns_characterization (xs : List VisitReceipt) :
    positionalReturns xs ≠ [] ↔
      eligible xs = true ∧ ∃ p n,Test.reaches p n ∈ xs.map VisitReceipt.test := by
  by_cases he : eligible xs = true
  · simp only [positionalReturns,he,ite_true,true_and]
    constructor
    · intro hn
      cases hf : xs.filter VisitReceipt.returning with
      | nil => exact False.elim (hn hf)
      | cons v vs =>
        have mem : v ∈ xs.filter VisitReceipt.returning := by simp [hf]
        obtain ⟨hm,rv⟩ := List.mem_filter.mp mem
        cases hx : v.test with
        | miss => simp [VisitReceipt.returning,hx] at rv
        | captureOrMatch => simp [VisitReceipt.returning,hx] at rv
        | reaches p n => exact ⟨p,n,List.mem_map.mpr ⟨v,hm,hx⟩⟩
    · rintro ⟨p,n,hm⟩ empty
      obtain ⟨v,hv,ht⟩ := List.mem_map.mp hm
      have m : v ∈ xs.filter VisitReceipt.returning :=
        List.mem_filter.mpr ⟨hv,by simp [VisitReceipt.returning,ht]⟩
      rw [empty] at m
      exact List.not_mem_nil m
  · simp [positionalReturns,he]

/-- A reached head contributes to K2 exactly when the whole two-position
head has no definite mismatch; it is not enough to feed an isolated
cyclic traversal from a failed candidate. -/
theorem paired_head_k2_iff (f : Source2) (x y : InputSite) (i : Nat) :
    (∃ s,matchingSeat f [x,y] i = some s ∧ positionalReturns s.visits ≠ []) ↔
      PairInspectsCycle f x.shape y.shape i := by
  constructor
  · rintro ⟨s,rs,h⟩
    obtain ⟨d,ri,r,a,b,head,heads,_,_,fields,_⟩ := computed_seat_has_written_head rs
    obtain ⟨ok,p,n,mem⟩ := (positional_returns_characterization s.visits).mp h
    have both := (eligible_two_tests s _ _ fields).mp ok
    rw [fields] at mem
    have hit : visit a x.shape = .reaches p n ∨ visit b y.shape = .reaches p n := by
      simpa [eq_comm] using mem
    exact ⟨d,ri,r,a,b,visit a x.shape,visit b y.shape,head,heads,
      executable_visit_written a x.shape,executable_visit_written b y.shape,both.1,both.2,p,n,hit⟩
  · rintro ⟨d,ri,r,a,b,u,v,head,heads,hu,hv,au,bv,p,n,ret⟩
    obtain ⟨s,eq,_,_,hm,_⟩ := paired_visits_for_written_head x y head heads
    rw [written_visit_exact hu,written_visit_exact hv] at hm
    refine ⟨s,eq,(positional_returns_characterization s.visits).mpr
      ⟨(eligible_two_tests s _ _ hm).mpr ⟨au,bv⟩,p,n,?_⟩⟩
    rw [hm]
    simpa [eq_comm] using ret

theorem capture_cyclic_value_iff (p : Pat) (x : Shape) (i : Nat) (s : Site) (path : List Nat)
    (binder : String) :
    (∃ c ∈ captured p x i s path,c.name = binder ∧ ∃ n,c.shape = .cycle n) ↔
      CycleCaptured p x binder := by
  induction p generalizing x path with
  | var v =>
    cases x with
    | cycle n =>
      constructor
      · simp only [captured,List.mem_singleton,true_or,false_or]
        rintro ⟨c,rfl,eq,_⟩
        subst binder
        exact .capture v n
      · intro h
        cases h
        exact ⟨⟨binder,i,s,path,.cycle n⟩,by simp [captured],rfl,n,rfl⟩
    | nominal a => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | list a => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | record l a => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
  | nominal n =>
    cases x <;> constructor <;> intro h <;>
      first | (simp [captured] at h <;> done) | (cases h <;> done)
  | list p ih =>
    cases x with
    | list x =>
      simp only [captured,ih]
      constructor
      · exact CycleCaptured.inList
      · intro h
        cases h with | inList h => exact h
    | nominal x => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | record l x => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | cycle n => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
  | record l p ih =>
    cases x with
    | record k a =>
      by_cases same : l = k
      · subst k
        simp only [captured,beq_self_eq_true,ite_true,ih]
        constructor
        · exact CycleCaptured.inRecord l
        · intro h
          cases h with | inRecord _ h => exact h
      · constructor
        · intro h
          simp [captured,same] at h
        · intro h
          cases h
          contradiction
    | nominal x => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | list x => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)
    | cycle n => constructor <;> intro h <;> first | (simp [captured] at h <;> done) | (cases h <;> done)

theorem captured_names_sublist (p : Pat) (x : Shape) (i : Nat) (s : Site) (path : List Nat) :
    ((captured p x i s path).map Captured.name).Sublist p.vars := by
  induction p generalizing x path with
  | var v => simp [captured,Pat.vars]
  | nominal n => cases x <;> simp [captured,Pat.vars]
  | list p ih => cases x <;> simp [captured,Pat.vars,ih]
  | record l p ih =>
    cases x <;> simp [captured,Pat.vars,ih]
    split <;> simp [ih]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi
