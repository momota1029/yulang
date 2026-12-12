import Fresh.EffectJointJudgment

/-! A closed decision procedure. The public row is indexed by
    families. The certificate also retains operation occurrences
    for shallow handlers. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
open Defaults Yulang

structure Report (k : Nat) where
  answer : Answer 0 k
  remaining : Nat
  ops : List Op

def Report.row {k} (r : Report k) := parents r.ops

namespace Block
variable (e : Block) {S : Type}

def infer : Option (Report e.size) :=
  e.erase.solve.map fun (a,n) => ⟨a,n,e.operations⟩

theorem inferred (r) :
    e.infer = some r ↔ e.erase.infer = .ready (r.answer,r.remaining) ∧ r.ops = e.operations := by
  rcases r with ⟨a,n,ops⟩
  rw [infer,Option.map_eq_some_iff,← Poly.Block.solved]
  constructor
  · rintro ⟨⟨a,n⟩,eq,equal⟩
    cases equal
    exact ⟨eq,rfl⟩
  · rintro ⟨eq,h⟩
    change ops = _ at h
    subst ops
    exact ⟨_,eq,rfl⟩

theorem sound {r} (ok : e.infer = some r)
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    e.Typing r.answer.types.output r.remaining (r.answer.types.instantiate params param)
      Sum.inl r.row := by
  obtain ⟨h,eq⟩ := (e.inferred _).mp ok
  exact (e.typing_iff ..).mpr ⟨e.erase.sound h params param,by rw [Report.row,eq]; exact List.Subset.refl _⟩

theorem models_exact {r} (ok : e.infer = some r) (m : Graph 0 S) (v row) :
    r.answer.Matches m v ∧ r.row ⊆ row ↔ e.Typing r.answer.types.output r.remaining m v row := by
  obtain ⟨h,eq⟩ := (e.inferred _).mp ok
  rw [e.typing_iff,e.erase.models_exact h,Report.row,eq]
  rfl

def HasSolution :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T), ∃ z n row, e.Typing z n m v row

theorem feasible : (∃ r, e.infer = some r) ↔ e.HasSolution := by
  constructor
  · rintro ⟨r,h⟩
    exact ⟨_,_,_,_,_,_,e.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · rintro ⟨T,m,v,z,n,row,ty⟩
    obtain ⟨a,n,h⟩ := e.erase.feasible.mpr ⟨T,m,v,z,n,((e.typing_iff ..).mp ty).1⟩
    exact ⟨⟨a,n,e.operations⟩,(e.inferred _).mpr ⟨h,rfl⟩⟩

theorem failed : e.infer = none ↔ ¬ e.HasSolution := by
  rw [← e.feasible]
  cases e.infer <;> simp

def Instance (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) (row : List Nat) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (embed : S → T) (z : Ref e.size),
    (∀ i, (tg i).map embed = m (embed i)) ∧ e.Typing z n m v row ∧
    RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem principal (n) (tg : Graph 0 S) (target : Layer 0 S) (row) :
    (∃ r, e.infer = some r ∧ r.remaining = n ∧
      r.answer.types.Instance Structural.rowLe tg target ∧ r.row ⊆ row) ↔
      e.Instance n tg target row := by
  constructor
  · rintro ⟨r,ok,rfl,inst,sub⟩
    obtain ⟨h,eq⟩ := (e.inferred _).mp ok
    obtain ⟨T,m,v,f,z,emb,ty,hit⟩ := (e.erase.principal ..).mp ⟨_,h,inst⟩
    rw [Report.row,eq] at sub
    exact ⟨T,m,v,f,z,emb,(e.typing_iff ..).mpr ⟨ty,sub⟩,hit⟩
  · rintro ⟨T,m,v,f,z,emb,ty,hit⟩
    obtain ⟨body,sub⟩ := (e.typing_iff ..).mp ty
    obtain ⟨a,h,inst⟩ := (e.erase.principal ..).mpr ⟨T,m,v,f,z,emb,body,hit⟩
    exact ⟨⟨a,n,e.operations⟩,(e.inferred _).mpr ⟨h,rfl⟩,rfl,inst,sub⟩

end Block
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Joint
