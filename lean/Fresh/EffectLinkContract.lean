import Fresh.EffectLinkSafety

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Yulang Fresh.Interval

open Joint Defaults
variable (e : Block) {S : Type}

theorem checked_principal (cs out ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r ∈ e.check cs out, r.Offers ρ ∧ r.report.remaining = n ∧
      r.report.answer.types.Instance Structural.rowLe tg target ∧ r.report.row ⊆ row) ↔
      (∃ input, e.Instance ρ n tg target input) ∧ Authorized cs ∧
        (∀ p ∈ parents (rest e.body.ops cs), out.admits p = true) ∧
        parents (rest e.body.ops cs) ⊆ row := by
  constructor
  · rintro ⟨r,h,offer,rem,inst,sub⟩
    obtain ⟨auth,perm,a,hit,rfl⟩ := (e.checked ..).mp h
    exact ⟨⟨_,(e.principal ..).mp ⟨a,hit,offer,rem,inst,List.Subset.refl _⟩⟩,auth,perm,sub⟩
  · rintro ⟨⟨input,ty⟩,auth,perm,sub⟩
    obtain ⟨a,hit,offer,rem,inst,_⟩ := (e.principal ..).mpr ty
    exact ⟨_,(e.checked ..).mpr ⟨auth,perm,a,hit,rfl⟩,offer,rem,inst,sub⟩

theorem checked_safe {cs out r ρ impl} (h : r ∈ e.check cs out) (off : r.Offers ρ)
    (ok : e.Respects ρ impl) :
    Bounded r.report.ops (Post r.report.Supports) (handleAll (e.run impl) (cs.map Catcher.arm)) := by
  obtain ⟨_,_,a,hit,rfl⟩ := (e.checked ..).mp h
  have b := e.handled hit off ok (cs.map Catcher.arm)
  rw [((e.inferred _).mp hit).2.2.2.2] at b
  exact b

theorem checked_closed {cs r ρ impl} (h : r ∈ e.check cs (.only [])) (off : r.Offers ρ)
    (ok : e.Respects ρ impl) :
    ∃ v, handleAll (e.run impl) (cs.map Catcher.arm) = .done v ∧ Post r.report.Supports v ∧
      ∀ {n : Nat} (z : Zone n) (i : Fin n),
        under z i (Joint.trace z (e.run impl)) cs = .ret (some v) := by
  obtain ⟨auth,perm,a,hit,rfl⟩ := (e.checked ..).mp h
  have nil : rest e.body.ops cs = [] := by
    cases eq : rest e.body.ops cs with
    | nil => rfl
    | cons op tail =>
      have mem : op.parent ∈ parents (rest e.body.ops cs) := by
        simp only [parents,List.mem_eraseDups,List.mem_map]
        exact ⟨op,by rw [eq]; exact .head _,rfl⟩
      have impossible := perm _ mem
      simp [Permission.admits,Permission.allows] at impossible
  have empty : Joint.residual a.report.ops (cs.map Catcher.arm) = [] := by
    rw [((e.inferred _).mp hit).2.2.2.2]
    exact nil
  obtain ⟨v,done,ty⟩ := Bounded.empty (empty ▸ e.handled hit off ok (cs.map Catcher.arm))
  refine ⟨v,done,ty,?_⟩
  intro n z i
  rw [under_exact z i _ cs auth,done]
  rfl

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
