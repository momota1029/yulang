import Fresh.EffectFromTogether

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain
open Yulang
variable (e : Chain) {S : Type}

abbrev size := width e.count

def lower := e.compile empty (token e.count) (fresh e.count)

def infer : Stage (Answer 0 e.size) :=
  e.lower.bind fun q => match q.infer with
    | none => .fail
    | some a => .ready a

def Typing (z : Ref e.size) (m : Graph 0 S) (v : Ref e.size → S) :=
  e.Types m v empty (token e.count) (fresh e.count) z

theorem lower_exact (z s) (m : Graph 0 S) (v) :
    (∃ q, e.lower = .ready q ∧ q.focus = z ∧ q.Models s m v) ↔ e.Typing z m v :=
  e.exact _ _ _ (unique _) z s m v

theorem inferred (a) : e.infer = .ready a ↔
    ∃ q, e.lower = .ready q ∧ q.infer = some a := by
  rw [infer,Stage.bound]
  apply exists_congr
  intro q
  cases q.infer <;> simp

theorem sound {a} (ok : e.infer = .ready a)
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    e.Typing a.types.output (a.types.instantiate params param) Sum.inl := by
  obtain ⟨q,b,i⟩ := (e.inferred _).mp ok
  have eq : q.focus = a.types.output := by
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl
  exact (e.lower_exact ..).mp ⟨q,b,eq,q.sound i params param⟩

theorem models_exact {a} (ok : e.infer = .ready a) (m : Graph 0 S) (v) :
    a.Matches m v ↔ e.Typing a.types.output m v := by
  obtain ⟨q,b,i⟩ := (e.inferred _).mp ok
  have eq : q.focus = a.types.output := by
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl
  rw [q.models_exact i]
  constructor
  · rintro ⟨s,h⟩
    exact (e.lower_exact ..).mp ⟨q,b,eq,h⟩
  · intro h
    obtain ⟨q',b',_,t⟩ := (e.lower_exact _ (fun _ _ => False) m v).mpr h
    cases b.symm.trans b'
    exact ⟨_,t⟩

def HasSolution :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (z : Ref e.size), e.Typing z m v

theorem feasible : (∃ a, e.infer = .ready a) ↔ e.HasSolution := by
  constructor
  · rintro ⟨a,h⟩
    exact ⟨_,_,_,_,e.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · rintro ⟨T,m,v,z,h⟩
    obtain ⟨q,b,_,mdl⟩ := (e.lower_exact z (fun _ _ => False) m v).mpr h
    obtain ⟨a,i⟩ := q.feasible.mpr ⟨T,m,v,_,mdl⟩
    exact ⟨a,(e.inferred _).mpr ⟨q,b,i⟩⟩

theorem settled (h : e.Fits) : e.infer ≠ .wait := by
  rw [infer]
  cases eq : e.lower with
  | wait => exact False.elim (e.no_wait _ _ _ (unique _) h eq)
  | fail => exact fun x => by contradiction
  | ready q => cases t : q.infer <;> simp [Stage.bind,t]

theorem rejects (h : e.Fits) : e.infer = .fail ↔ ¬ e.HasSolution := by
  have endStep := e.settled h
  rw [← e.feasible]
  cases eq : e.infer <;> simp_all

def Instance (tg : Graph 0 S) (target : Layer 0 S) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (embed : S → T) (z : Ref e.size),
    (∀ i, (tg i).map embed = m (embed i)) ∧ e.Typing z m v ∧
    RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem principal (tg : Graph 0 S) (target : Layer 0 S) :
    (∃ a, e.infer = .ready a ∧ a.types.Instance Structural.rowLe tg target) ↔
      e.Instance tg target := by
  constructor
  · rintro ⟨a,h,inst⟩
    obtain ⟨q,b,i⟩ := (e.inferred _).mp h
    obtain ⟨T,m,v,f,s,emb,mdl,sub⟩ := (q.principal tg target).mp ⟨a,i,inst⟩
    exact ⟨T,m,v,f,_,emb,(e.lower_exact ..).mp ⟨q,b,rfl,mdl⟩,sub⟩
  · rintro ⟨T,m,v,f,z,emb,ty,sub⟩
    obtain ⟨q,b,rfl,mdl⟩ := (e.lower_exact z (fun _ _ => False) m v).mpr ty
    obtain ⟨a,i,k⟩ := (q.principal tg target).mpr ⟨T,m,v,f,_,emb,mdl,sub⟩
    exact ⟨a,(e.inferred _).mpr ⟨q,b,i⟩,k⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Chain
