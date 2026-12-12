import Fresh.EffectLinkCompile

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Yulang Fresh.Interval

open Defaults
variable {k : Nat} {S : Type} {fs : Functions}

def Covers (ops : List Op) (row : List Nat) := ∀ op ∈ ops, op.parent ∈ row

theorem covers_exact (ops row) : Covers ops row ↔ parents ops ⊆ row := by
  simp only [Covers,List.subset_def,parents,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro all _ ⟨_,mem,rfl⟩
    exact all _ mem
  · exact fun h op mem => h ⟨op,mem,rfl⟩

/-- The alternatives come from the call sites. They do not assume a
    model or a successful resolution of the recursive group. -/
theorem Uses.exact (p ρ) (Γ : Context k) (tag) (m : Graph 0 S) (v row s)
    (b : Uses fs) (a : Slots k b.count) (u : Unique a) (z rows)
    (bare : RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v) :
    (∃ r ∈ b.routes, Allows p ρ r ∧
      Poly.Models (b.compile Γ tag s a r) rows m v z ∧ Covers b.ops row) ↔
      b.Types p ρ Γ tag m v row s a z := by
  induction b generalizing s with
  | result i =>
    cases z
    rw [Types,Judges]
    simp only [routes,List.mem_singleton,exists_eq_left,compile,ops,Allows,Covers,
      List.not_mem_nil,false_implies,implies_true,true_and,and_true]
    cases hit : s i with
    | none => simp [Poly.Models]
    | some e =>
      obtain ⟨ns,⟨t,left⟩⟩ := e
      simp [Poly.Models]
      constructor
      · rintro ⟨_,⟨rfl,rfl⟩,eq,_⟩
        exact ⟨eq,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,⟨rfl,rfl⟩,rfl,(Poly.seed_exact ..).mpr ⟨bare,fun _ bad => by contradiction⟩⟩
  | letVal x rhs b ih =>
    simp only [routes,compile,Poly.before_exact,Term.exact,ops,Types,Judges]
    constructor
    · rintro ⟨r,mem,ok,⟨t,typed,sat⟩,cov⟩
      exact ⟨t,typed,(ih _ _ u).mp ⟨r,mem,ok,sat,cov⟩⟩
    · rintro ⟨t,typed,rest⟩
      obtain ⟨r,mem,ok,sat,cov⟩ := (ih _ _ u).mpr rest
      exact ⟨r,mem,ok,⟨t,typed,sat⟩,cov⟩
  | apply x fn arg b ih =>
    simp only [routes,compile,Poly.before_exact,Poly.step_exact,ops,Types,Judges]
    constructor
    · rintro ⟨r,mem,ok,⟨_,⟨g,hit,t,typed,next,step,rfl⟩,sat⟩,cov⟩
      exact ⟨g,hit,t,typed,next,step,(ih _ _ u).mp ⟨r,mem,ok,sat,cov⟩⟩
    · rintro ⟨g,hit,t,typed,next,step,rest⟩
      obtain ⟨r,mem,ok,sat,cov⟩ := (ih _ _ u).mpr rest
      exact ⟨r,mem,ok,⟨_,⟨g,hit,t,typed,next,step,rfl⟩,sat⟩,cov⟩
  | invoke x i arg b ih =>
    constructor
    · rintro ⟨_,mem,ok,sat,cov⟩
      obtain ⟨sig,r,hit,rfl⟩ := (invoke_routes ..).mp mem
      obtain ⟨adm,tail⟩ := (allows_cons ..).mp ok
      rw [compile,Poly.before_exact] at sat
      obtain ⟨_,h,rest⟩ := sat
      obtain ⟨t,typed,sub⟩ := (argument_exact ..).mp h
      exact ⟨sig,adm,t,typed,sub,(ih _ _ u).mp ⟨r,hit,tail,rest,cov⟩⟩
    · rintro ⟨sig,adm,t,typed,sub,rest⟩
      obtain ⟨r,mem,ok,sat,cov⟩ := (ih _ _ u).mpr rest
      refine ⟨_,(invoke_routes ..).mpr ⟨sig,r,mem,rfl⟩,(allows_cons ..).mpr ⟨adm,ok⟩,?_,cov⟩
      rw [compile,Poly.before_exact]
      exact ⟨(),(argument_exact ..).mpr ⟨t,typed,sub⟩,sat⟩
  | call x i args b ih =>
    have uniq : Unique (a : Slots k ((fs.get i).erase.count + b.count)) := u
    simp only [routes,compile,Types,Judges,ops,Joint.invokes_iff,Covers,List.forall_mem_append,
      effects_exact,Poly.join_exact a uniq _ _
        (fun _ h => (fs.get i).erase.owned _ _ _ _ _ h) (fun _ => b.owns _ _ _ _ _)]
    constructor
    · rintro ⟨r,mem,ok,⟨l,h,sat,tail⟩,cov,more⟩
      exact ⟨_,⟨((fs.get i).erase.instantiate ..).mp ⟨l,h,sat,rfl⟩,cov⟩,
        (ih _ _ uniq.split.2).mp ⟨r,mem,ok,tail,more⟩⟩
    · rintro ⟨entry,⟨inv,cov⟩,rest⟩
      obtain ⟨r,mem,ok,tail,more⟩ := (ih _ _ uniq.split.2).mpr rest
      obtain ⟨l,h,sat,rfl⟩ := ((fs.get i).erase.instantiate _ _ _ _ _ rows _ _ _).mpr inv
      exact ⟨r,mem,ok,⟨l,h,sat,tail⟩,cov,more⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
