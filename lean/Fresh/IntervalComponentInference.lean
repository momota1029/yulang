import Fresh.IntervalComponentDispatch

/-!
End-to-end contracts for the resolved unary fragment. Neither the
partition, the processing order, nor type witnesses are inputs.
-/
namespace Fresh.Interval.Scc
open LetPoly (Offers)
open Named (eval)

structure Output where
  plan : Plan
  exports : Exports

namespace Group

def inferAt (g : Group) (G : Components.Graph) : Option Output :=
  (g.resolveAt G).bind fun plan => ((g.program plan).infer).map (Output.mk plan)

def infer (g : Group) : Option Output := g.inferAt (g.block.settle g.block.ordinary)

def solve (g : Group) (qs : Requests) :=
  g.infer.bind fun x => x.exports.solve qs

def Meets (g : Group) (qs : Requests) (ρ : Named.Env) :=
  ∃ plan, g.Selected g.dots plan ∧ (g.program plan).Meets qs ρ

theorem inferAt_exact (g : Group) (G x) :
    g.inferAt G = some x ↔ g.Selected g.dots x.plan ∧ g.block.dependencies ⊆ G ∧
      (g.program x.plan).infer = some x.exports := by
  constructor
  · intro h
    obtain ⟨plan,res,m⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨q,hq,rfl⟩ := Option.map_eq_some_iff.mp m
    have sel := (resolveAt_exact _ _ _).mp res
    exact ⟨sel.1,sel.2,hq⟩
  · rintro ⟨sel,sub,run⟩
    exact Option.bind_eq_some_iff.mpr ⟨_,(resolveAt_exact _ _ _).mpr ⟨sel,sub⟩,
      Option.map_eq_some_iff.mpr ⟨_,run,rfl⟩⟩

theorem infer_exact (g : Group) (x) :
    g.infer = some x ↔ g.Selected g.dots x.plan ∧ (g.program x.plan).infer = some x.exports := by
  have h := Method.Block.settled (p := g.block) .start
  rw [infer,inferAt_exact,and_iff_right (h.1.complete h.2)]

theorem stable {g : Group} {G H : Components.Graph} {x} (run : g.inferAt G = some x)
    (grow : G ⊆ H) : g.inferAt H = some x := by
  obtain ⟨sel,sub,ok⟩ := (inferAt_exact _ _ _).mp run
  exact (inferAt_exact _ _ _).mpr ⟨sel,List.Subset.trans sub grow,ok⟩

theorem principal_at (g : Group) (G qs ρ) :
    (∃ x, g.inferAt G = some x ∧ (x.exports.query qs).Sat g.variance ρ) ↔
      g.block.dependencies ⊆ G ∧ g.Meets qs ρ := by
  constructor
  · rintro ⟨x,h,s⟩
    obtain ⟨sel,sub,run⟩ := (inferAt_exact _ _ _).mp h
    have eq : x.exports.variance = g.variance := by
      rw [((Program.infer_exact _ _).mp run).2]; rfl
    rw [← eq] at s
    exact ⟨sub,x.plan,sel,(Program.query_exact run _ _).mp s⟩
  · rintro ⟨sub,plan,sel,m⟩
    obtain ⟨y,run,h⟩ := (Program.principal _ _ _).mpr m
    rw [((Program.infer_exact _ _).mp run).2] at h
    exact ⟨⟨plan,_⟩,(inferAt_exact _ _ _).mpr
      ⟨sel,sub,(Program.infer_exact _ _).mpr ⟨⟨ρ,m.1⟩,rfl⟩⟩,h⟩

theorem principal (g : Group) (qs ρ) :
    (∃ x, g.infer = some x ∧ (x.exports.query qs).Sat g.variance ρ) ↔ g.Meets qs ρ := by
  have h := Method.Block.settled (p := g.block) .start
  rw [infer,principal_at,and_iff_right (h.1.complete h.2)]

theorem rejection (g : Group) :
    g.infer = none ↔ ¬ ∃ plan ρ, g.Selected g.dots plan ∧ (g.program plan).Valid ρ := by
  constructor
  · rintro no ⟨plan,ρ,sel,v⟩
    have run := (Program.infer_exact _ _).mpr ⟨⟨_,v⟩,rfl⟩
    have yes := (infer_exact g ⟨plan,_⟩).mpr ⟨sel,run⟩
    rw [no] at yes; contradiction
  · intro no
    cases h : g.infer with
    | none => rfl
    | some x =>
      obtain ⟨sel,run⟩ := (infer_exact _ _).mp h
      obtain ⟨⟨ρ,v⟩,_⟩ := (Program.infer_exact _ _).mp run
      exact False.elim (no ⟨_,ρ,sel,v⟩)

theorem solve_sound {g : Group} {qs ρ} (h : g.solve qs = some ρ) : g.Meets qs ρ := by
  obtain ⟨x,run,s⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨sel,ok⟩ := (infer_exact _ _).mp run
  exact ⟨_,sel,(Program.query_exact ok _ _).mp (Exports.sound s)⟩

theorem solve_exact (g : Group) (qs) :
    (∃ ρ, g.solve qs = some ρ) ↔ ∃ ρ, g.Meets qs ρ := by
  constructor
  · rintro ⟨ρ,h⟩; exact ⟨_,solve_sound h⟩
  · rintro ⟨ρ,h⟩
    obtain ⟨x,run,s⟩ := (principal _ _ _).mpr h
    obtain ⟨_,ok⟩ := (infer_exact _ _).mp run
    have eq : x.exports.variance = g.variance := by
      rw [((Program.infer_exact _ _).mp ok).2]; rfl
    rw [solve,run,Option.bind_some,Exports.solve_exact,eq]
    exact ⟨_,s⟩

end Group
end Fresh.Interval.Scc
