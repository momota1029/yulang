import Fresh.EffectLinkExact

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Yulang Fresh.Interval

variable (e : Block) {S : Type}

def lower (r : Route) : Poly.Code e.size :=
  Poly.join (Poly.stage (declare (Poly.frozen e.captured) e.fns (first (fresh e.count)))) fun _ =>
    e.body.compile (Poly.frozen e.captured) (token e.count) (Poly.initial e.captured)
      (last (fresh e.count)) r

theorem lower_exact (ρ z n rows) (m : Graph 0 S) (v row) :
    (∃ r ∈ e.body.routes, Scc.Online.Meets e.group (requests r) ρ ∧
      Poly.Models (e.lower r) rows m v ⟨z,n⟩ ∧ Defaults.parents e.body.ops ⊆ row) ↔
      e.Typing ρ z n m v row := by
  have u : Unique (last (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.2
  have left : Unique (first (m := space e.fns) (l := e.body.count) (fresh e.count)) :=
    (unique _).split.1
  simp only [lower,Poly.join_exact (n := space e.fns) (j := e.body.count) _ (unique _) _ _
    (fun _ h => declare_owned ((Poly.staged ..).mp h)) (fun _ => e.body.owns _ _ _ _ _),
    Poly.staged,Scc.Online.Meets,meets,← covers_exact,Typing]
  constructor
  · rintro ⟨r,mem,⟨plan,sel,valid,allowed⟩,⟨q,h,sat,rest⟩,cov⟩
    have decl := (declare_exact _ _ _ left ..).mp ⟨q,h,sat⟩
    exact ⟨decl,plan,sel,valid,(e.body.exact _ _ _ _ _ _ _ _ _ u _ _ decl.bare).mp
      ⟨r,mem,allowed,rest,cov⟩⟩
  · rintro ⟨decl,plan,sel,valid,ty⟩
    obtain ⟨q,h,sat⟩ := (declare_exact _ _ _ left rows ..).mpr decl
    obtain ⟨r,mem,allowed,rest,cov⟩ := (e.body.exact _ _ _ _ _ _ _ _ _ u _ rows decl.bare).mpr ty
    exact ⟨r,mem,⟨plan,sel,valid,allowed⟩,⟨q,h,sat,rest⟩,cov⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
