import Fresh.EffectJointPolicy

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults Yulang

/-! The result of checking an explicit boundary retains the principal
    value type. The closed output annotation checks the static
    upper bound, including all alternatives of a record expression. -/
namespace Block
variable (e : Block) {S : Type}

theorem checked_principal (cs output n) (tg : Graph 0 S) (target : Layer 0 S) (row : List Nat) :
    (∃ r, e.check cs output = some r ∧ r.remaining = n ∧
      r.answer.types.Instance Structural.rowLe tg target ∧ r.row ⊆ row) ↔
      (∃ input, e.Instance n tg target input) ∧ Authorized cs ∧
        (∀ p ∈ parents (rest e.operations cs), output.admits p = true) ∧
        parents (rest e.operations cs) ⊆ row := by
  constructor
  · rintro ⟨r,ok,rem,inst,sub⟩
    obtain ⟨a,h,t2,t3,rfl⟩ := (e.checked ..).mp ok
    have eq := ((e.inferred _).mp h).2
    refine ⟨⟨a.row,(e.principal ..).mp ⟨a,h,rem,inst,List.Subset.refl _⟩⟩,t2,?_,?_⟩
    · rwa [eq] at t3
    · rw [← eq]; exact sub
  · rintro ⟨⟨input,sol⟩,t2,t3,sub⟩
    obtain ⟨a,h,rem,inst,_⟩ := (e.principal ..).mpr sol
    have eq := ((e.inferred _).mp h).2
    rw [← eq] at t3 sub
    exact ⟨_,(e.checked ..).mpr ⟨a,h,t2,t3,rfl⟩,rem,inst,sub⟩

theorem checked_closed {cs r} (ok : e.check cs (.only []) = some r) :
    ∃ v, handleAll e.run (cs.map Catcher.arm) = .done v ∧ r.Supports v ∧
      ∀ {n : Nat} (z : Zone n) (i : Fin n), under z i (trace z e.run) cs = .ret (some v) := by
  obtain ⟨a,h,t2,t3,rfl⟩ := (e.checked ..).mp ok
  have nil : rest a.ops cs = [] := by
    cases eq : rest a.ops cs with
    | nil => rfl
    | cons op tail =>
      have mem : op.parent ∈ parents (rest a.ops cs) := by
        simp only [parents,List.mem_eraseDups,List.mem_map]
        exact ⟨op,by rw [eq]; exact .head _,rfl⟩
      have impossible := t3 _ mem
      simp [Permission.admits,Permission.allows] at impossible
  obtain ⟨v,done,ty⟩ := e.returns (hs := cs.map Catcher.arm) h nil
  refine ⟨v,done,ty,?_⟩
  intro n z i
  rw [under_exact z i _ cs t2,done]
  rfl

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
