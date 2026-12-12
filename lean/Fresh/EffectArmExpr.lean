import Fresh.EffectArmCode

/-! Primitive expressions in the resolved fragment. Operations take
    a Boolean payload and return an integer. Sequencing can reuse a
    continuation through any number of intervening bindings. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

def payload (x : Nat) : Value := .bit (x != 0)

def encode (b : Bool) : Nat := if b then 1 else 0

theorem decoded (b) : payload (encode b) = .bit b := by cases b <;> rfl

namespace Code

def lit (x : Value) : Code n where
  run _ := .ret (some x)
  infer _ := some ⟨widen x,[]⟩
  Typing _ s := s = ⟨widen x,[]⟩
  exact _ _ := by simp [eq_comm]
  safe {_ _ _} h _ := by cases h; exact ⟨x,rfl,widened x⟩

def var (i : Nat) : Code n where
  run σ := .ret σ.vars[i]?
  infer Γ := Γ.vars[i]?.map fun d => ⟨d,[]⟩
  Typing Γ s := ∃ d, Γ.vars[i]? = some d ∧ (⟨d,[]⟩ : Summary n) = s
  exact _ _ := Option.map_eq_some_iff
  safe {_ _ _} h ok := by
    obtain ⟨_,eq,rfl⟩ := h
    exact ok.1 _ _ eq

def bind (x y : Code n) : Code n where
  run σ := (x.run σ).bind fun a => match a with
    | none => .ret none
    | some v => y.run (σ.put v)
  infer Γ := (x.infer Γ).bind fun a => (y.infer (Γ.put a.vals)).map a.keep
  Typing Γ s := ∃ a b, x.Typing Γ a ∧ y.Typing (Γ.put a.vals) b ∧ a.keep b = s
  exact _ _ := by
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,x.exact,y.exact,exists_and_left]
  safe {_ _ _} h ok := by
    obtain ⟨_,_,l,r,rfl⟩ := h
    exact (x.safe l ok).seq fun _ m => y.safe r (ok.put m)

def send (o : Mark n) (b : Bool) : Code n where
  run _ := .ask o (encode b) fun i => .ret (some (.int i))
  infer _ := some ⟨[.int ()],[o]⟩
  Typing _ s := s = ⟨[.int ()],[o]⟩
  exact _ _ := by simp [eq_comm]
  safe {_ _ _} h _ := by
    cases h
    exact ⟨.head _,fun i => ⟨.int i,rfl,.head _⟩⟩

def resume (i reply : Nat) : Code n where
  run σ := match σ.cont[i]? with
    | some k => k reply
    | none => .ret none
  infer Γ := Γ.cont[i]?
  Typing Γ s := Γ.cont[i]? = some s
  exact _ _ := Iff.rfl
  safe {_ _ _} h ok := by
    obtain ⟨k,eq,bound⟩ := ok.2 i _ h
    rw [eq]
    exact bound reply

theorem inferred (e : Code n) {Γ s σ} (ok : e.infer Γ = some s) (valid : Valid Γ σ) :
    s.OK (e.run σ) := e.safe ((e.exact ..).mp ok) valid

theorem closed (e : Code n) {s} (ok : e.infer {} = some s) (pure : s.row = []) :
    ∃ x, e.run {} = .ret (some x) ∧ point x ∈ s.vals :=
  (e.inferred ok (by simp [Valid])).closed pure

end Code
end Fresh.Effect.Branch
