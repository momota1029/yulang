import Fresh.EffectPolySettled

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block
open Yulang
variable (e : Block) {S : Type}

def infer : Stage (Answer 0 e.size × Nat) :=
  e.lower.bind fun (q,n) => match q.infer with
    | none => .fail
    | some a => .ready (a,n)

theorem inferred (a n) : e.infer = .ready (a,n) ↔
    ∃ q, e.lower = .ready (q,n) ∧ q.infer = some a := by
  rw [infer,Stage.bound]
  constructor
  · rintro ⟨⟨q,left⟩,eq,gen⟩
    cases i : q.infer <;> simp [i] at gen
    obtain ⟨rfl,rfl⟩ := gen
    exact ⟨q,eq,i⟩
  · rintro ⟨q,eq,gen⟩
    exact ⟨(q,n),eq,by simp [gen]⟩

theorem sound {a n} (ok : e.infer = .ready (a,n))
    (params : Graph 0 S) (param : Ref e.size → Layer 0 S) :
    e.Typing a.types.output n (a.types.instantiate params param) Sum.inl := by
  obtain ⟨q,b,i⟩ := (e.inferred _ _).mp ok
  have eq : q.focus = a.types.output := by
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl
  exact (e.lower_exact ..).mp ⟨q,b,eq,q.sound i params param⟩

theorem models_exact {a n} (ok : e.infer = .ready (a,n)) (m : Graph 0 S) (v) :
    a.Matches m v ↔ e.Typing a.types.output n m v := by
  obtain ⟨q,b,i⟩ := (e.inferred _ _).mp ok
  have eq : q.focus = a.types.output := by
    obtain ⟨_,_,_,_,rfl⟩ := q.solved i
    rfl
  rw [q.models_exact i]
  constructor
  · rintro ⟨s,h⟩
    exact (e.lower_exact ..).mp ⟨q,b,eq,h⟩
  · intro h
    obtain ⟨q',b',_,t⟩ := (e.lower_exact _ _ (fun _ _ => False) m v).mpr h
    cases b.symm.trans b'
    exact ⟨_,t⟩

def HasSolution :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (z : Ref e.size) (n : Nat), e.Typing z n m v

theorem feasible : (∃ a n, e.infer = .ready (a,n)) ↔ e.HasSolution := by
  constructor
  · rintro ⟨a,n,h⟩
    exact ⟨_,_,_,_,_,e.sound h (fun _ : Unit => .bottom) (fun _ => .bottom)⟩
  · rintro ⟨T,m,v,z,n,h⟩
    obtain ⟨q,b,_,mdl⟩ := (e.lower_exact z n (fun _ _ => False) m v).mpr h
    obtain ⟨a,i⟩ := q.feasible.mpr ⟨T,m,v,_,mdl⟩
    exact ⟨a,n,(e.inferred _ _).mpr ⟨q,b,i⟩⟩

theorem settled (fits : e.body.Fits e.fn) :
    e.infer ≠ .wait := by
  rw [infer]
  cases h : e.lower with
  | wait => exact False.elim (e.no_wait fits h)
  | fail => exact fun bad => by contradiction
  | ready pair =>
    obtain ⟨q,n⟩ := pair
    cases t : q.infer <;> simp [Stage.bind,t]

theorem rejects (fits : e.body.Fits e.fn) :
    e.infer = .fail ↔ ¬ e.HasSolution := by
  have nw := e.settled fits
  rw [← e.feasible]
  cases h : e.infer with
  | wait => exact False.elim (nw h)
  | fail => simp
  | ready pair => obtain ⟨a,n⟩ := pair; simp

def Instance (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) :=
  ∃ (T : Type) (m : Graph 0 T) (v : Ref e.size → T) (embed : S → T) (z : Ref e.size),
    (∀ i, (tg i).map embed = m (embed i)) ∧ e.Typing z n m v ∧
    RegularValueTypes.Subtype m Structural.rowLe (m (v z)) (target.map embed)

theorem principal (n : Nat) (tg : Graph 0 S) (target : Layer 0 S) :
    (∃ a, e.infer = .ready (a,n) ∧ a.types.Instance Structural.rowLe tg target) ↔
      e.Instance n tg target := by
  constructor
  · rintro ⟨a,h,inst⟩
    obtain ⟨q,b,i⟩ := (e.inferred _ _).mp h
    obtain ⟨T,m,v,f,s,emb,mdl,sub⟩ := (q.principal tg target).mp ⟨a,i,inst⟩
    exact ⟨T,m,v,f,_,emb,(e.lower_exact ..).mp ⟨q,b,rfl,mdl⟩,sub⟩
  · rintro ⟨T,m,v,f,z,emb,ty,sub⟩
    obtain ⟨q,b,rfl,mdl⟩ := (e.lower_exact z n (fun _ _ => False) m v).mpr ty
    obtain ⟨a,i,k⟩ := (q.principal tg target).mpr ⟨T,m,v,f,_,emb,mdl,sub⟩
    exact ⟨a,(e.inferred _ _).mpr ⟨q,b,i⟩,k⟩

/-- One runtime result works for every instantiation of the principal scheme. -/
theorem safe {a n} (ok : e.infer = .ready (a,n)) :
    ∃ r, e.run = some r ∧ r.arity = n ∧
      ∀ {T : Type} (params : Graph 0 T) (param : Ref e.size → Layer 0 T),
      ∃ ns, Returned.Typed ns (order (a.types.instantiate params param) Sum.inl)
        ⟨a.types.output,n⟩ r := by
  obtain ⟨r,_,get,mem⟩ := e.run_typed (e.sound ok (fun _ : Unit => .bottom) (fun _ => .bottom))
  refine ⟨r,get,mem.arity_eq,?_⟩
  intro T params param
  obtain ⟨_,ns,eq,ty⟩ := e.run_typed (e.sound ok params param)
  cases get.symm.trans eq
  exact ⟨ns,ty⟩

theorem scalar_safe {a} (ok : e.infer = .ready (a,0)) :
    ∃ value, e.run = some (.scalar value) ∧
      ∀ {T : Type} (params : Graph 0 T) (param : Ref e.size → Layer 0 T),
        Holds (order (a.types.instantiate params param) Sum.inl) a.types.output value := by
  obtain ⟨r,get,arity,all⟩ := e.safe ok
  cases r with
  | closure => contradiction
  | scalar value =>
    refine ⟨value,get,?_⟩
    intro T params param
    obtain ⟨_,ty⟩ := all params param
    exact ty.2

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly.Block
