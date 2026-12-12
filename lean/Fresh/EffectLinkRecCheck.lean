import Fresh.EffectLinkRecTyping
import Fresh.EffectLinkRecStable

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
open Yulang Fresh.Interval

open Scc
namespace Definitions
variable (ds : Definitions)

/-- The component checks the actual body of every member, with a
    shared local assignment. Calls out of it use the supplied context. -/
def Checks (plan : Scc.Plan) (root : Nat) (Γ : Scc.Context) (σ : Named.Env) :=
  let p := ds.group.program plan
  ∀ i, p.Inside root i →
    Center.Satisfies variance (ds.extra i) σ ∧
    (ds.body i).Typed plan (p.Accepts root Γ σ) i (ds.param i).ty σ

theorem checks_exact {plan} (resolved : Online.Resolves ds.group [] ds.group.dots plan)
    (root Γ σ) :
    (ds.group.program plan).Checks root Γ σ ↔ ds.Checks plan root Γ σ := by
  let p := ds.group.program plan
  have localBounds (i) : Center.Satisfies p.variance (p.bounds i) σ ↔
      (Center.Satisfies variance (ds.extra i) σ ∧
        Center.Satisfies variance ((ds.body i).guard (ds.param i).ty) σ) ∧
      ∀ a ∈ (ds.body i).arms, Body.Local i (ds.param i).ty σ a := by
    simp only [p,Group.program,group,Center.Satisfies,List.forall_mem_append,
      List.forall_mem_flatMap,Body.Local]
  have arms {i} (src : p.Inside root i) {a} (arm : a ∈ (ds.body i).arms) :=
    a.exact plan (p.Accepts root Γ σ) i (ds.param i).ty σ (fun d mem => by
      have site : d ∈ ds.group.dots :=
        List.mem_flatMap.mpr ⟨i,src.1,List.mem_flatMap.mpr ⟨a,arm,mem⟩⟩
      obtain ⟨⟨d',m⟩,hit,rfl⟩ := List.mem_map.mp (resolved.sites.mem_iff.mpr site)
      exact ⟨m,hit⟩)
  constructor
  · rintro ⟨bounds,calls⟩ i src
    obtain ⟨⟨extra,guard⟩,localOk⟩ := (localBounds i).mp (bounds i src)
    refine ⟨extra,(Body.exact ..).mpr ⟨guard,?_⟩⟩
    intro a arm
    refine (arms src arm).mpr ⟨localOk _ arm,?_,?_⟩
    · intro c hit
      have mem : c ∈ ds.group.calls :=
        List.mem_flatMap.mpr ⟨i,src.1,List.mem_flatMap.mpr ⟨a,arm,hit⟩⟩
      apply calls _ (List.mem_append_left _ (List.mem_map.mpr ⟨c,mem,rfl⟩))
      cases a <;> simp [Action.calls] at hit
      subst c
      exact src
    · intro d hit m sel
      have eq : d.site.caller = i := by
        cases a <;> simp [Action.dots] at hit
        subst d
        rfl
      have here : p.Inside root d.site.caller := by rwa [eq]
      exact ⟨calls _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(d,m),sel,.head _⟩)) here,calls _ (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨(d,m),sel,.tail _ (.head _)⟩)) here⟩
  · intro typed
    have all {i} (src : p.Inside root i) {a} (arm : a ∈ (ds.body i).arms) :=
      (arms src arm).mp (((Body.exact ..).mp (typed _ src).2).2 a arm)
    constructor
    · intro i src
      exact (localBounds i).mpr ⟨⟨(typed i src).1,
        ((Body.exact ..).mp (typed _ src).2).1⟩,fun _ h => (all src h).1⟩
    · intro c hit src
      rcases List.mem_append.mp hit with regular | method
      · obtain ⟨u,mem,rfl⟩ := List.mem_map.mp regular
        obtain ⟨i,_,occ⟩ := List.mem_flatMap.mp mem
        obtain ⟨a,arm,ref⟩ := List.mem_flatMap.mp occ
        have here : p.Inside root i := by
          cases a <;> simp [Action.calls] at ref
          subst u
          exact src
        exact (all here arm).2.1 u ref
      · obtain ⟨⟨d,m⟩,sel,calls⟩ := List.mem_flatMap.mp method
        have site : d ∈ ds.group.dots :=
          resolved.sites.mem_iff.mp (List.mem_map.mpr ⟨_,sel,rfl⟩)
        obtain ⟨i,_,occ⟩ := List.mem_flatMap.mp site
        obtain ⟨a,arm,ref⟩ := List.mem_flatMap.mp occ
        have eq : d.site.caller = i := by
          cases a <;> simp [Action.dots] at ref
          subst d
          rfl
        have here : p.Inside root i := by
          rw [← eq]
          rcases List.mem_cons.mp calls with rfl|last
          · exact src
          · obtain rfl := List.mem_singleton.mp last
            exact src
        have both := (all here arm).2.2 d ref m sel
        rcases List.mem_cons.mp calls with rfl|last
        · exact both.1
        · obtain rfl := List.mem_singleton.mp last
          exact both.2

end Definitions

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Rec
