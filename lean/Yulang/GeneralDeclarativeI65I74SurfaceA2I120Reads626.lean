import Yulang.GeneralDeclarativeI65I74SurfaceA2I120Goal626

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
namespace I120

private def bindings626 : Rhs → String → List (String × String)
  | .named _, _ => []
  | .outVar k, v => [(k,v)]

private theorem assign_is_binding626 (w : Clause) (n : String) :
    assign w n = bindings626 w.expectation n := by
  unfold assign bindings626
  cases w.expectation <;> rfl

private theorem read_eq_evidence626 (env : String → Option String)
    (l r t : Rhs) (nl nr n : String)
    (hl : Reads env l nl) (hr : Reads env r nr) (ht : Reads env t n)
    (scope : ∀ v, env v ≠ none → l = .outVar v ∨ r = .outVar v) :
    valueOf (bindings626 l nl ++ bindings626 r nr) t = some n := by
  cases t with
  | named name => simpa [Reads,valueOf] using ht.symm
  | outVar v =>
    have hn : env v = some n := ht
    obtain hs | hs := scope v (by rw [hn]; simp)
    · subst l
      have en : some nl = some n := hl.symm.trans hn
      have en' : nl = n := Option.some.inj en
      simp [bindings626,valueOf,en']
    · subst r
      have en : some nr = some n := hr.symm.trans hn
      have en' : nr = n := Option.some.inj en
      cases l with
      | named s => simp [bindings626,valueOf,en']
      | outVar vl =>
        by_cases eq : vl = v
        · subst vl
          have el : some nl = some n := hl.symm.trans hn
          have el' : nl = n := Option.some.inj el
          simp [bindings626,valueOf,el']
        · simp [bindings626,valueOf,List.find?,beq_false_of_ne eq,en']

/-- The only environment allowed by the source proof comes from the two
written output-variable occurrences. First-match cannot hide a conflict. -/
theorem authored_reads_execute626 (l r : Clause) (rhs : Rhs) (nl nr n : String)
    (reads : ∃ env : String → Option String,
      Reads env l.expectation nl ∧ Reads env r.expectation nr ∧ Reads env rhs n ∧
      (∀ v, env v ≠ none → l.expectation = .outVar v ∨ r.expectation = .outVar v)) :
    let e := assign l nl ++ assign r nr
    valueOf e l.expectation = some nl ∧ valueOf e r.expectation = some nr ∧
      valueOf e rhs = some n := by
  obtain ⟨env,hl,hr,ht,h⟩ := reads
  simp only [assign_is_binding626]
  exact ⟨read_eq_evidence626 env _ _ _ _ _ _ hl hr hl h,
    read_eq_evidence626 env _ _ _ _ _ _ hl hr hr h,
    read_eq_evidence626 env _ _ _ _ _ _ hl hr ht h⟩

theorem executed_reads_are_authored626 (l r : Clause) (rhs : Rhs) (nl nr n : String)
    (hl : valueOf (assign l nl ++ assign r nr) l.expectation = some nl)
    (hr : valueOf (assign l nl ++ assign r nr) r.expectation = some nr)
    (ht : valueOf (assign l nl ++ assign r nr) rhs = some n) :
    ∃ env : String → Option String,
      Reads env l.expectation nl ∧ Reads env r.expectation nr ∧ Reads env rhs n ∧
      (∀ v, env v ≠ none → l.expectation = .outVar v ∨ r.expectation = .outVar v) := by
  let env (v : String) := valueOf (assign l nl ++ assign r nr) (.outVar v)
  have sound (s : Rhs) (m : String)
      (hx : valueOf (assign l nl ++ assign r nr) s = some m) : Reads env s m := by
    cases s <;> simp [Reads,valueOf,env] at hx ⊢
    · exact hx.symm
    · exact hx
  refine ⟨env,sound _ _ hl,sound _ _ hr,sound _ _ ht,?_⟩
  intro v hv
  simp only [env,assign_is_binding626] at hv
  cases el : l.expectation with
  | named x =>
    cases er : r.expectation with
    | named y => simp [el,er,bindings626,valueOf] at hv
    | outVar b =>
      right
      have hv' : b = v := by simpa [el,er,bindings626,valueOf] using hv
      exact congrArg Rhs.outVar hv'
  | outVar a =>
    cases er : r.expectation with
    | named y =>
      left
      have hv' : a = v := by simpa [el,er,bindings626,valueOf] using hv
      exact congrArg Rhs.outVar hv'
    | outVar b =>
      by_cases ha : a = v
      · exact Or.inl (congrArg Rhs.outVar ha)
      · by_cases hb : b = v
        · exact Or.inr (congrArg Rhs.outVar hb)
        · simp [el,er,bindings626,valueOf,List.find?,beq_false_of_ne ha,beq_false_of_ne hb] at hv

end I120
end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119
