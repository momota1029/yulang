import Fresh.EffectArmConstraints

/-! A shared constraint system can be solved together with state and
    echo. It restricts the current substitution and leaves the program,
    marks and interpretation unchanged. -/
namespace Fresh.Effect
open Interval Payload

def Payload.Inputs.add (i : Inputs) (cs : Center.System) := { i with base := cs ++ i.base }

theorem Payload.Job.add_exact {a} (p : Program [] a) (cell : Cell) (idx : cell.index = 0)
    (i : Inputs) (key cs v ρ t) :
    (Job.mk p cell idx (i.add cs) key).Typing v ρ t ↔
      Center.Satisfies v cs ρ ∧ (Job.mk p cell idx i key).Typing v ρ t := by
  simp only [Job.Typing,Job.runTypes,Job.world,Inputs.add,Center.Satisfies,List.forall_mem_append]
  exact ⟨fun ⟨a,b,⟨d,e⟩,f⟩ => ⟨d,a,b,e,f⟩,fun ⟨d,a,b,e,f⟩ => ⟨a,b,⟨d,e⟩,f⟩⟩

theorem Twice.Outer.add_exact {a} (o : Twice.Outer) (e : Source [] a) (i : Inputs) (cs v ρ t) :
    o.Typing e (i.add cs) v ρ t ↔ Center.Satisfies v cs ρ ∧ o.Typing e i v ρ t := by
  cases o with
  | state =>
    constructor
    · rintro ⟨⟨p,c,h,j,k⟩,⟨an,rfl,echo,loop⟩,ty⟩
      obtain ⟨ok,m⟩ := (Job.add_exact ..).mp ty
      exact ⟨ok,⟨p,c,h,i,k⟩,⟨an,rfl,echo,loop⟩,m⟩
    · rintro ⟨ok,⟨p,c,h,j,k⟩,⟨an,eq,echo,loop⟩,ty⟩
      change j = i at eq
      subst j
      exact ⟨⟨p,c,h,i.add cs,k⟩,⟨an,rfl,echo,loop⟩,(Job.add_exact ..).mpr ⟨ok,ty⟩⟩
  | echo key arm =>
    constructor
    · rintro ⟨armOk,⟨p,c,h,j,k⟩,⟨an,rfl,echo,loop⟩,ne,ty⟩
      obtain ⟨ok,m⟩ := (Job.add_exact ..).mp ty
      exact ⟨ok,armOk,⟨p,c,h,i,k⟩,⟨an,rfl,echo,loop⟩,ne,m⟩
    · rintro ⟨ok,armOk,⟨p,c,h,j,k⟩,⟨an,eq,echo,loop⟩,ne,ty⟩
      change j = i at eq
      subst j
      exact ⟨armOk,⟨p,c,h,i.add cs,k⟩,⟨an,rfl,echo,loop⟩,ne,(Job.add_exact ..).mpr ⟨ok,ty⟩⟩

end Fresh.Effect
