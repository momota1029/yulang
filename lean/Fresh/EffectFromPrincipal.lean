import Fresh.EffectFromProgram

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Program
open Yulang
variable (p : Program) {S : Type}

def HasSolution :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref p.size → T) (z : Ref p.size), p.Typing z m v

theorem sound {a} (h : p.infer = .ready a)
    (params : Graph 0 S) (param : Ref p.size → Layer 0 S) :
    p.Typing a.types.output (a.types.instantiate params param) Sum.inl := by
  obtain ⟨site,e,ok⟩ := (p.inferred _).mp h
  obtain ⟨s,ty⟩ := site.sound ok params param
  exact (p.lower_exact _ s _ _).mp ⟨site,e,ty⟩

theorem feasible : (∃ a, p.infer = .ready a) ↔ p.HasSolution := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,_,_,_,p.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · rintro ⟨T,m,v,z,h⟩
    obtain ⟨site,e,ty⟩ := (p.lower_exact z (fun _ _ => False) m v).mpr h
    obtain ⟨a,ok⟩ := site.feasible.mpr ⟨T,m,v,_,z,ty⟩
    exact ⟨a,(p.inferred _).mpr ⟨site,e,ok⟩⟩

theorem deferred : p.infer = .wait ↔
    ∃ site, p.lower = some site ∧ site.compile = .wait := by
  cases h : p.lower <;> simp [infer,h,Site.deferred_iff]

theorem rejects (settled : ∀ site, p.lower = some site → site.compile ≠ .wait) :
    p.infer = .fail ↔ ¬ p.HasSolution := by
  have no : p.infer ≠ .wait := fun h => by
    obtain ⟨site,e,w⟩ := p.deferred.mp h
    exact settled site e w
  rw [← p.feasible]
  cases e : p.infer <;> simp_all

def Instance (tg : Graph 0 S) (target : Layer 0 S) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref p.size → T) (embed : S → T) (z : Ref p.size),
    (∀ x, (tg x).map embed = m (embed x)) ∧ p.Typing z m v ∧
      RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem principal (tg : Graph 0 S) (target : Layer 0 S) :
    (∃ a, p.infer = .ready a ∧ a.types.Instance Structural.rowLe tg target) ↔
      p.Instance tg target := by
  constructor
  · rintro ⟨a,h,inst⟩
    obtain ⟨site,e,ok⟩ := (p.inferred _).mp h
    obtain ⟨T,m,v,f,s,z,emb,ty,sub⟩ := (site.principal tg target).mp ⟨a,ok,inst⟩
    exact ⟨T,m,v,f,z,emb,(p.lower_exact z s m v).mp ⟨site,e,ty⟩,sub⟩
  · rintro ⟨T,m,v,f,z,emb,ty,sub⟩
    obtain ⟨site,e,t⟩ := (p.lower_exact z (fun _ _ => False) m v).mpr ty
    obtain ⟨a,h,inst⟩ := (site.principal tg target).mpr ⟨T,m,v,f,_,z,emb,t,sub⟩
    exact ⟨a,(p.inferred _).mpr ⟨site,e,h⟩,inst⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Program
