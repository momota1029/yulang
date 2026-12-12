import Fresh.EffectShallowScheme

/-! The arm table can be computed before the caller is available.
    Reuse it with the same reserved names. The caller adds requirements
    on one instance and on the state shared by all the resumptions. -/
namespace Fresh.Effect.Shallow.Query
open Interval Payload
open Twice (Outer)
variable (q : Query)

theorem same_arm (i o v ρ) :
    q.draft.Uniform i o v ρ ↔ (q.fill i).Uniform i o v ρ := by
  rw [← Draft.generate_exact,← Invocation.generate_exact,q.standalone]

theorem compose (i o v ρ t) :
    (∃ ans, q.solve i o v = some ans ∧ ans.Accepts v ρ t) ↔
      (∃ scheme, q.draft.infer i o v = some scheme ∧ Center.Admits v scheme.table ρ) ∧
      o.Typing ((q.fill i).term i) ((q.fill i).config i) v ρ t := by
  rw [solve,Invocation.solve_principal,Draft.principal,Draft.Typing,q.same_arm]
  constructor
  · rintro ⟨arm,outer⟩
    refine ⟨⟨arm,?_⟩,outer⟩
    cases o with
    | state =>
      obtain ⟨j,desc,ty⟩ := outer
      have sat := ty.2.2.1
      rw [desc.2.1] at sat
      exact sat
    | echo key arm =>
      obtain ⟨_,j,desc,_,ty⟩ := outer
      have sat := ty.2.2.1
      unfold Job.listen at sat
      dsimp only at sat
      rw [desc.2.1] at sat
      exact sat
  · exact fun ⟨⟨arm,_⟩,outer⟩ => ⟨arm,outer⟩

theorem early_rejection {i o v} (no : q.draft.infer i o v = none) :
    q.infer i o v = none := by
  apply (q.rejected ..).mpr
  rintro ⟨_,_,_,t,ρ,_,_,_,ok⟩
  obtain ⟨⟨_,yes,_⟩,_⟩ := (q.compose i o v ρ t).mp (((q.fill i).solve_principal ..).mpr ok)
  rw [no] at yes
  contradiction

theorem same_code {i o v out scheme}
    (ok : q.infer i o v = some out) (arm : q.draft.infer i o v = some scheme) :
    out.code.body = scheme.body := by
  obtain ⟨_,built,_⟩ := (q.found ..).mp ok
  obtain ⟨_,_,m⟩ := Option.bind_eq_some_iff.mp built
  obtain ⟨_,_,n⟩ := Option.bind_eq_some_iff.mp m
  obtain ⟨p,h,eq⟩ := Option.bind_eq_some_iff.mp n
  have eq := Option.some.inj eq
  exact (congrArg Call.body eq.symm).trans (Option.some.inj
    (h.symm.trans ((q.draft.found ..).mp arm).1))

end Fresh.Effect.Shallow.Query
