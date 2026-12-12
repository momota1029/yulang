import Fresh.EffectArgsSupply

/-! A resolved function body supplies the joint constraints from case,
    catch and structural subtyping. Its focus is the type after the
    record argument. A call can leave any curried suffix unapplied. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args
open Yulang

structure Site (n k : Nat) where
  body : Problem n k
  params : Pattern (Ref k)
  view : Ref k → View (Ref k)
  call : Call (Ref k)

namespace Site
variable {n k : Nat} {S : Type} (c : Site n k)

def Typing (z : Ref k) (s : Env (Ref k)) (m : Graph n S) (v : Ref k → S) :=
  ∃ arg, Supplies c.params c.view c.call arg ∧ Accept c.body c.params arg z s m v

def compile :=
  (prepare c.params c.view c.call).bind (checkInput c.body c.params)

def infer : Stage (Answer n k) :=
  c.compile.bind fun q => match q.infer with
    | none => .fail
    | some a => .ready a

theorem compile_exact (z s) (m : Graph n S) (v) :
    (∃ q, c.compile = .ready q ∧ q.focus = z ∧ q.Models s m v) ↔ c.Typing z s m v := by
  simp only [compile,Stage.bound,prepare_exact,Typing,← check_exact]
  constructor
  · rintro ⟨q,⟨i,a,b⟩,f,h⟩
    exact ⟨i,a,q,b,f,h⟩
  · rintro ⟨i,a,q,b,f,h⟩
    exact ⟨q,⟨i,a,b⟩,f,h⟩

theorem inferred (a) :
    c.infer = .ready a ↔ ∃ q, c.compile = .ready q ∧ q.infer = some a := by
  rw [infer,Stage.bound]
  apply exists_congr
  intro q
  cases q.infer <;> simp

theorem deferred_iff : c.infer = .wait ↔ c.compile = .wait := by
  rw [infer]
  cases c.compile with
  | ready q => cases h : q.infer <;> simp [Stage.bind,h]
  | _ => simp [Stage.bind]

theorem sound {a} (h : c.infer = .ready a) (params : Graph n S) (param : Ref k → Layer n S) :
    ∃ s, c.Typing a.types.output s (a.types.instantiate params param) Sum.inl := by
  obtain ⟨q,b,i⟩ := (c.inferred _).mp h
  have eq : q.focus = a.types.output := by
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl
  exact ⟨_,(c.compile_exact ..).mp ⟨q,b,eq,q.sound i params param⟩⟩

def HasSolution :=
  ∃ (S : Type) (m : Graph n S) (v : Ref k → S) (s : Env (Ref k)) (z : Ref k), c.Typing z s m v

theorem feasible : (∃ a, c.infer = .ready a) ↔ c.HasSolution := by
  constructor
  · rintro ⟨_,h⟩
    obtain ⟨s,b⟩ := c.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)
    exact ⟨_,_,_,s,_,b⟩
  · rintro ⟨S,m,v,s,z,h⟩
    obtain ⟨q,b,_,sat⟩ := (c.compile_exact ..).mpr h
    obtain ⟨a,i⟩ := q.feasible.mpr ⟨S,m,v,s,sat⟩
    exact ⟨a,(c.inferred _).mpr ⟨q,b,i⟩⟩

theorem rejects (settled : c.compile ≠ .wait) : c.infer = .fail ↔ ¬ c.HasSolution := by
  rw [← c.feasible]
  have h := mt c.deferred_iff.mp settled
  cases he : c.infer <;> simp_all

def Instance (tg : Graph n S) (target : Layer n S) :=
  ∃ (T : Type) (m : Graph n T) (v : Ref k → T) (embed : S → T)
    (s : Env (Ref k)) (z : Ref k),
      (∀ x, (tg x).map embed = m (embed x)) ∧ c.Typing z s m v ∧
        RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem principal (tg : Graph n S) (target : Layer n S) :
    (∃ a, c.infer = .ready a ∧ a.types.Instance Structural.rowLe tg target) ↔
      c.Instance tg target := by
  constructor
  · rintro ⟨a,h,k⟩
    obtain ⟨q,b,i⟩ := (c.inferred _).mp h
    obtain ⟨T,m,v,f,s,e,t,sub⟩ := (q.principal tg target).mp ⟨a,i,k⟩
    exact ⟨T,m,v,f,s,q.focus,e,(c.compile_exact ..).mp ⟨q,b,rfl,t⟩,sub⟩
  · rintro ⟨T,m,v,f,s,z,e,t,sub⟩
    obtain ⟨q,b,rfl,mdl⟩ := (c.compile_exact ..).mpr t
    obtain ⟨a,i,k⟩ := (q.principal tg target).mpr ⟨T,m,v,f,s,e,mdl,sub⟩
    exact ⟨a,(c.inferred _).mpr ⟨q,b,i⟩,k⟩

end Site
end Fresh.Effect.Branch.Regular.Nested.Args
