import Fresh.EffectDefaultJudgment

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults

open Yulang

/-! Compare types after a common graph extension. The operation row
    is ordered by inclusion and checked independently of subtyping. -/
variable {S : Type}

namespace Call
variable (p : Call)

def Instance (tg : Graph 0 S) (target : Layer 0 S) (row : List Op) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref p.size → T) (embed : S → T) (z : Ref p.size),
    (∀ x, (tg x).map embed = m (embed x)) ∧ p.Typing z m v row ∧
      RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem sound {a} (ok : p.infer = .ready a)
    (params : Graph 0 S) (param : Ref p.size → Layer 0 S) :
    p.Typing a.types.output (a.types.instantiate params param) Sum.inl p.effects :=
  (p.exact ..).mpr ⟨p.erase.sound ok params param,fun _ h => h⟩

theorem principal (tg : Graph 0 S) (target : Layer 0 S) (row : List Op) :
    (∃ a, p.infer = .ready a ∧ a.types.Instance Structural.rowLe tg target ∧ p.effects ⊆ row) ↔
      p.Instance tg target row := by
  constructor
  · rintro ⟨a,h,inst,sub⟩
    obtain ⟨T,m,v,f,z,emb,typed,le⟩ := (p.erase.principal ..).mp ⟨a,h,inst⟩
    exact ⟨T,m,v,f,z,emb,(p.exact ..).mpr ⟨typed,sub⟩,le⟩
  · rintro ⟨T,m,v,f,z,emb,typed,le⟩
    obtain ⟨h,sub⟩ := (p.exact ..).mp typed
    obtain ⟨a,i,inst⟩ := (p.erase.principal ..).mpr ⟨T,m,v,f,z,emb,h,le⟩
    exact ⟨a,i,inst,sub⟩

end Call

namespace Use
variable (e : Use)

def Instance (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) (row : List Op) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (embed : S → T) (z : Ref e.size),
    (∀ x, (tg x).map embed = m (embed x)) ∧ e.Typing z n m v row ∧
      RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem sound {a n} (ok : e.infer = .ready (a,n))
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    e.Typing a.types.output n (a.types.instantiate params param) Sum.inl e.effects :=
  (e.exact ..).mpr ⟨e.erase.sound ok params param,fun _ h => h⟩

theorem principal (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) (row : List Op) :
    (∃ a, e.infer = .ready (a,n) ∧ a.types.Instance Structural.rowLe tg target ∧ e.effects ⊆ row) ↔
      e.Instance n tg target row := by
  constructor
  · rintro ⟨a,h,inst,sub⟩
    obtain ⟨T,m,v,f,z,emb,typed,le⟩ := (e.erase.principal ..).mp ⟨a,h,inst⟩
    exact ⟨T,m,v,f,z,emb,(e.exact ..).mpr ⟨typed,sub⟩,le⟩
  · rintro ⟨T,m,v,f,z,emb,typed,le⟩
    obtain ⟨h,sub⟩ := (e.exact ..).mp typed
    obtain ⟨a,i,inst⟩ := (e.erase.principal ..).mpr ⟨T,m,v,f,z,emb,h,le⟩
    exact ⟨a,i,inst,sub⟩

theorem models_exact {a n} (ok : e.infer = .ready (a,n)) (m : Graph 0 S) (v row) :
    a.Matches m v ∧ e.effects ⊆ row ↔ e.Typing a.types.output n m v row := by
  exact (and_congr (e.erase.models_exact ok m v) Iff.rfl).trans (e.exact ..).symm

theorem feasible (row : List Op) :
    (∃ a n, e.infer = .ready (a,n) ∧ e.effects ⊆ row) ↔
      ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (z : Ref e.size) (n : Nat), e.Typing z n m v row := by
  constructor
  · rintro ⟨a,n,h,sub⟩
    exact ⟨_,_,_,_,_,(e.exact ..).mpr
      ⟨e.erase.sound h (fun _ : Unit => .bottom) (fun _ => .bottom),sub⟩⟩
  · rintro ⟨T,m,v,z,n,h⟩
    obtain ⟨typed,sub⟩ := (e.exact ..).mp h
    obtain ⟨a,l,ok⟩ := e.erase.feasible.mpr ⟨T,m,v,z,n,typed⟩
    exact ⟨a,l,ok,sub⟩

end Use

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Defaults
