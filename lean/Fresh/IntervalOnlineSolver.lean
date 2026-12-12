import Fresh.IntervalOnlineSafety

/-!
Pointwise completeness at a fixed ambient assignment and exact
satisfiability with a solver-chosen assignment. The typing judgments
use the source expansion of a dot, not the intermediate programs.
-/
namespace Fresh.Interval.Scc.Online
open LetPoly (Formula Offers)

def Meets (g : Group) (qs : Requests) (ρ : Named.Env) :=
  ∃ plan, Resolves g [] g.dots plan ∧ (g.program plan).Meets qs ρ

def solve (g : Group) (qs : Requests) :=
  (infer g).bind fun x => x.exports.solve qs

def Typable (g : Group) (e : LetPoly.Expr) (ρ : Named.Env) (t : Named.Value) :=
  ∃ plan, Resolves g [] g.dots plan ∧ (g.program plan).Typable e ρ t

def inferBody (g : Group) (e : LetPoly.Expr) : Option Formula :=
  (infer g).bind fun x => LetPoly.generalize g.variance (x.exports.body g.names e)

variable {g : Group} {x : Output} {qs : Requests} {ρ : Named.Env}

theorem Resolves.accept {plan} (steps : Resolves g [] g.dots plan)
    (valid : (g.program plan).Valid ρ) :
    infer g = some ⟨plan,(stage g plan).compile⟩ :=
  (infer_exact _ _).mpr ⟨steps,(Program.infer_exact _ _).mpr
    ⟨⟨_,(steps.valid _).mpr valid⟩,rfl⟩⟩

theorem rejection (g : Group) :
    infer g = none ↔ ¬ ∃ plan ρ, Resolves g [] g.dots plan ∧ (g.program plan).Valid ρ := by
  constructor
  · rintro no ⟨_,_,steps,v⟩
    rw [steps.accept v] at no; contradiction
  · intro no
    cases h : infer g with
    | none => rfl
    | some x =>
      obtain ⟨steps,run⟩ := (infer_exact _ _).mp h
      obtain ⟨⟨ρ,v⟩,_⟩ := (Program.infer_exact _ _).mp run
      exact False.elim (no ⟨_,ρ,steps,(steps.valid _).mp v⟩)

theorem instance_exact (h : infer g = some x) (i ρ t) :
    Offers (x.exports.get i) x.exports.variance ρ t ↔
      (g.program x.plan).Instance i ρ t := by
  obtain ⟨steps,run⟩ := (infer_exact _ _).mp h
  rw [Program.instance_exact run,steps.instance_eq]

theorem query_exact (h : infer g = some x) (qs ρ) :
    (x.exports.query qs).Sat x.exports.variance ρ ↔ Meets g qs ρ := by
  obtain ⟨steps,run⟩ := (infer_exact _ _).mp h
  rw [Program.query_exact run,steps.meets]
  constructor
  · exact fun m => ⟨_,steps,m⟩
  · rintro ⟨_,other,m⟩
    rw [steps.unique other]
    exact m

theorem principal (g : Group) (qs ρ) :
    (∃ x, infer g = some x ∧ (x.exports.query qs).Sat x.exports.variance ρ) ↔
      Meets g qs ρ := by
  constructor
  · rintro ⟨x,h,v⟩; exact (query_exact h _ _).mp v
  · rintro ⟨_,steps,m⟩
    have ok := steps.accept m.1
    exact ⟨_,ok,(query_exact ok _ _).mpr ⟨_,steps,m⟩⟩

theorem solve_sound (h : solve g qs = some ρ) : Meets g qs ρ := by
  obtain ⟨x,run,s⟩ := Option.bind_eq_some_iff.mp h
  exact (query_exact run _ _).mp (Exports.sound s)

theorem solve_exact (g : Group) (qs) :
    (∃ ρ, solve g qs = some ρ) ↔ ∃ ρ, Meets g qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨x,run,s⟩ := (principal _ _ _).mpr h
    rw [solve,run,Option.bind_some,Exports.solve_exact]
    exact ⟨_,s⟩

theorem body_exact (h : infer g = some x) (e ρ t) :
    Offers (x.exports.body g.names e) g.variance ρ t ↔ Typable g e ρ t := by
  obtain ⟨steps,run⟩ := (infer_exact _ _).mp h
  have eq : x.exports.variance = g.variance := by
    rw [((Program.infer_exact _ _).mp run).2]; rfl
  rw [← eq]
  have law := (Program.body_exact run e ρ t).trans (steps.body e ρ t)
  constructor
  · exact fun use => ⟨_,steps,law.mp use⟩
  · rintro ⟨_,other,ty⟩
    rw [other.unique steps] at ty
    exact law.mpr ty

theorem body_principal (g : Group) (e ρ t) :
    (∃ q, inferBody g e = some q ∧ Offers q g.variance ρ t) ↔ Typable g e ρ t := by
  constructor
  · rintro ⟨q,h,o⟩
    obtain ⟨x,ok,gen⟩ := Option.bind_eq_some_iff.mp h
    exact (body_exact ok e ρ t).mp ((exists_congr fun _ =>
      LetPoly.generalize_exact gen _).mp o)
  · rintro ⟨_,steps,ty⟩
    have ok := steps.accept ty.1
    have o := (body_exact ok e ρ t).mpr ⟨_,steps,ty⟩
    rw [inferBody,ok,Option.bind_some]
    cases gen : LetPoly.generalize _ _ with
    | none =>
      obtain ⟨τ,sat⟩ := o
      exact False.elim ((LetPoly.generalize_rejection _ _).mp gen ⟨_,sat⟩)
    | some q => exact ⟨q,rfl,(exists_congr fun _ => LetPoly.generalize_exact gen _).mpr o⟩

theorem body_rejection (g : Group) (e) :
    inferBody g e = none ↔ ¬ ∃ ρ t, Typable g e ρ t := by
  constructor
  · rintro no ⟨ρ,t,h⟩
    obtain ⟨q,run,_⟩ := (body_principal g e ρ t).mpr h
    rw [no] at run; contradiction
  · intro no
    cases h : inferBody g e with
    | none => rfl
    | some q =>
      obtain ⟨x,ok,gen⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out,run,_⟩ := Option.map_eq_some_iff.mp gen
      obtain ⟨ρ,t,o⟩ := (LetPoly.split_sat _ _).mp ((Center.infer_exact _ _).mp ⟨out,run⟩)
      exact False.elim (no ⟨ρ,t,(body_exact ok _ _ _).mp o⟩)

end Fresh.Interval.Scc.Online
