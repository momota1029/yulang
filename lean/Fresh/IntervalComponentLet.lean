import Fresh.IntervalComponentUse

/-!
A final LetPoly expression sees the exported functions in declaration
order. The program's ambient constraints apply even to a closed literal
that makes no references at all.
-/
namespace Fresh.Interval.Scc
open LetPoly (Formula Offers)

def Exports.body (x : Exports) (ids : List Nat) (e : LetPoly.Expr) :=
  (x.required.pull Nat.succ).both (LetPoly.generate x.variance (ids.map x.get) e)

namespace Program

def Typable (p : Program) (e : LetPoly.Expr) (ρ : Named.Env) (t : Named.Value) :=
  p.Valid ρ ∧ LetPoly.Typing p.variance (p.names.map fun i => p.Instance i ρ) e t

theorem body_exact {p : Program} {x} (ok : p.infer = some x) (e ρ t) :
    Offers (x.body p.names e) x.variance ρ t ↔ p.Typable e ρ t := by
  obtain ⟨⟨_,v⟩,rfl⟩ := (infer_exact _ _).mp ok
  have ctx : LetPoly.interpret p.compile.variance (p.names.map p.compile.get) ρ =
      p.names.map (fun i => p.Instance i ρ) := by
    simp only [LetPoly.interpret,List.map_map]
    apply List.map_congr_left
    intro i _
    funext a
    exact propext (read_exact v.1 i ρ a)
  unfold Offers Exports.body
  rw [Formula.both_exact,Formula.pull_exact,← Offers,LetPoly.generate_exact]
  change p.compile.required.Sat p.variance ρ ∧ LetPoly.Typing p.variance _ e t ↔ _
  rw [ctx,required_exact v.1]
  rfl

end Program

namespace Group

def Typable (g : Group) (e : LetPoly.Expr) (ρ : Named.Env) (t : Named.Value) :=
  ∃ plan, g.Selected g.dots plan ∧ (g.program plan).Typable e ρ t

def inferBody (g : Group) (e : LetPoly.Expr) : Option Formula :=
  g.infer.bind fun x => LetPoly.generalize g.variance (x.exports.body g.names e)

private theorem raw_exact {g : Group} {x} (ok : g.infer = some x) (e ρ t) :
    Offers (x.exports.body g.names e) g.variance ρ t ↔ g.Typable e ρ t := by
  obtain ⟨sel,run⟩ := (infer_exact _ _).mp ok
  have eq : x.exports.variance = g.variance := by
    rw [((Program.infer_exact _ _).mp run).2]; rfl
  rw [← eq]
  have law := Program.body_exact run e ρ t
  constructor
  · intro h; exact ⟨_,sel,law.mp h⟩
  · rintro ⟨plan,h,ty⟩
    have same := Option.some.inj (((resolve_exact _ _).mpr h).symm.trans
      ((resolve_exact _ _).mpr sel))
    subst plan
    exact law.mpr ty

theorem body_principal (g : Group) (e ρ t) :
    (∃ q, g.inferBody e = some q ∧ Offers q g.variance ρ t) ↔ g.Typable e ρ t := by
  constructor
  · rintro ⟨q,h,o⟩
    obtain ⟨x,ok,gen⟩ := Option.bind_eq_some_iff.mp h
    exact (raw_exact ok e ρ t).mp ((exists_congr fun _ =>
      LetPoly.generalize_exact gen _).mp o)
  · rintro ⟨plan,sel,ty⟩
    have run := (Program.infer_exact _ _).mpr ⟨⟨_,ty.1⟩,rfl⟩
    have ok := (infer_exact g ⟨plan,_⟩).mpr ⟨sel,run⟩
    have o := (raw_exact ok e ρ t).mpr ⟨_,sel,ty⟩
    rw [inferBody,ok,Option.bind_some]
    cases gen : LetPoly.generalize _ _ with
    | none =>
      obtain ⟨τ,sat⟩ := o
      exact False.elim ((LetPoly.generalize_rejection _ _).mp gen ⟨_,sat⟩)
    | some q => exact ⟨q,rfl,(exists_congr fun _ => LetPoly.generalize_exact gen _).mpr o⟩

theorem body_rejection (g : Group) (e) :
    g.inferBody e = none ↔ ¬ ∃ ρ t, g.Typable e ρ t := by
  constructor
  · rintro no ⟨ρ,t,h⟩
    obtain ⟨q,run,_⟩ := (body_principal g e ρ t).mpr h
    rw [no] at run; contradiction
  · intro no
    cases h : g.inferBody e with
    | none => rfl
    | some q =>
      obtain ⟨x,ok,gen⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨out,run,_⟩ := Option.map_eq_some_iff.mp gen
      obtain ⟨ρ,t,o⟩ := (LetPoly.split_sat _ _).mp ((Center.infer_exact _ _).mp ⟨out,run⟩)
      exact False.elim (no ⟨ρ,t,(raw_exact ok _ _ _).mp o⟩)

end Group
end Fresh.Interval.Scc
