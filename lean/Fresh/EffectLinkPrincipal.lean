import Fresh.EffectLinkInfer

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
open Yulang Fresh.Interval

variable (e : Block) {S : Type}

theorem sound {r} (hit : r ∈ e.infer) {ρ} (offer : r.Offers ρ)
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    e.Typing ρ r.report.answer.types.output r.report.remaining
      (r.report.answer.types.instantiate params param) Sum.inl r.report.row := by
  obtain ⟨ok,mem,⟨q,b,i⟩,_,ops⟩ := (e.inferred _).mp hit
  have focus : q.focus = r.report.answer.types.output := by
    obtain ⟨_,_,_,_,eq⟩ := q.solved i
    rw [eq]
  exact (e.lower_exact ..).mp ⟨_,mem,(Scc.Online.query_exact ok ..).mp offer,
    ⟨q,b,focus,q.sound i params param⟩,by rw [Joint.Report.row,ops]; exact List.Subset.refl _⟩

theorem models_exact (ρ z n) (m : Graph 0 S) (v row) :
    (∃ r ∈ e.infer, r.Offers ρ ∧ r.report.answer.types.output = z ∧
      r.report.remaining = n ∧ r.report.answer.Matches m v ∧ r.report.row ⊆ row) ↔
      e.Typing ρ z n m v row := by
  constructor
  · rintro ⟨r,hit,offer,rfl,rfl,sat,sub⟩
    obtain ⟨ok,mem,⟨q,b,i⟩,_,ops⟩ := (e.inferred _).mp hit
    obtain ⟨rows,model⟩ := (q.models_exact i ..).mp sat
    have focus : q.focus = r.report.answer.types.output := by
      obtain ⟨_,_,_,_,eq⟩ := q.solved i
      rw [eq]
    rw [Joint.Report.row,ops] at sub
    exact (e.lower_exact ..).mp ⟨_,mem,(Scc.Online.query_exact ok ..).mp offer,⟨q,b,focus,model⟩,sub⟩
  · intro ty
    obtain ⟨route,mem,ok,⟨q,b,rfl,model⟩,sub⟩ :=
      (e.lower_exact ρ z n (fun _ _ => False) ..).mpr ty
    obtain ⟨a,i⟩ := q.feasible.mpr ⟨S,m,v,_,model⟩
    obtain ⟨r,hit,offer,eq⟩ := e.introduce mem ok b i
    refine ⟨r,hit,offer,?_⟩
    rw [eq]
    refine ⟨?_,rfl,(q.models_exact i ..).mpr ⟨_,model⟩,sub⟩
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl

def HasSolution :=
  ∃ (ρ : Named.Env) (T : Type) (m : Graph 0 T) (v : Ref e.size → T),
    ∃ z n row, e.Typing ρ z n m v row

theorem feasible : (∃ r, r ∈ e.infer) ↔ e.HasSolution := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,_,_,_,_,_,_,e.sound h (e.witnessed h)
      (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · rintro ⟨ρ,T,m,v,z,n,row,h⟩
    obtain ⟨r,hit,_⟩ := (e.models_exact ..).mpr h
    exact ⟨r,hit⟩

theorem failed : e.infer = [] ↔ ¬ e.HasSolution := by
  rw [← e.feasible]
  cases e.infer <;> simp

def Instance (ρ : Named.Env) (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) (row : List Nat) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (embed : S → T) (z : Ref e.size),
    (∀ i, (tg i).map embed = m (embed i)) ∧ e.Typing ρ z n m v row ∧
    RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

/-- The family represents all solutions, including all common
    assignments to captures and all supertypes of the result. -/
theorem principal (ρ n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r ∈ e.infer, r.Offers ρ ∧ r.report.remaining = n ∧
      r.report.answer.types.Instance Structural.rowLe tg target ∧ r.report.row ⊆ row) ↔
      e.Instance ρ n tg target row := by
  constructor
  · rintro ⟨r,hit,offer,rfl,inst,sub⟩
    obtain ⟨ok,mem,⟨q,b,i⟩,_,ops⟩ := (e.inferred _).mp hit
    obtain ⟨T,m,v,f,rows,emb,mdl,bound⟩ := (q.principal tg target).mp ⟨_,i,inst⟩
    rw [Joint.Report.row,ops] at sub
    exact ⟨T,m,v,f,_,emb,(e.lower_exact ..).mp
      ⟨_,mem,(Scc.Online.query_exact ok ..).mp offer,⟨q,b,rfl,mdl⟩,sub⟩,bound⟩
  · rintro ⟨T,m,v,f,z,emb,ty,bound⟩
    obtain ⟨route,mem,ok,⟨q,b,rfl,mdl⟩,sub⟩ :=
      (e.lower_exact ρ z n (fun _ _ => False) ..).mpr ty
    obtain ⟨a,i,inst⟩ := (q.principal tg target).mpr ⟨T,m,v,f,_,emb,mdl,bound⟩
    obtain ⟨r,hit,offer,eq⟩ := e.introduce mem ok b i
    exact ⟨r,hit,offer,by rw [eq]; exact ⟨rfl,inst,sub⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link.Block
