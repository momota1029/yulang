import Fresh.EffectOpenPlan

namespace Fresh.Effect.Branch.Open
variable {n : Nat} {x y : Code n}

theorem Plan.step (p : Plan n) (a : Assignment n) (q : Result n → Plan n)
    (f : Summary n → Option (Summary n)) (eq : (q p.out).close a = f (p.out.read a)) :
    (p.pair (q p.out) Result.keep).close a =
      (p.close a).bind fun s => (f s).map s.keep := by
  rw [Plan.keep,eq]
  cases h : p.close a with
  | none => rfl
  | some s => rw [Plan.value h]; rfl

namespace Builder
def lit (v : Value) : Builder (Code.lit (n := n) v) where
  build _ := .pure (.fixed (widen v))
  correct _ _ := rfl

def send (o : Mark n) (b) : Builder (Code.send o b) where
  build _ := ⟨⟨.fixed [.int ()],.fixed [⟨o,[]⟩]⟩,[]⟩
  correct _ _ := rfl

def var (i) : Builder (Code.var (n := n) i) where
  build Γ := match Γ.vars[i]? with
    | some d => .pure d
    | none => .bad
  correct Γ a := by
    simp only [Code.var,Frame.read,List.getElem?_map]
    cases Γ.vars[i]? <;> rfl

def resume (i k) : Builder (Code.resume (n := n) i k) where
  build Γ := match Γ.cont[i]? with
    | some s => ⟨s,[]⟩
    | none => .bad
  correct Γ a := by
    simp only [Code.resume,Frame.read,List.getElem?_map]
    cases Γ.cont[i]? <;> rfl

def resumeVar (i j) : Builder (Code.resumeVar (n := n) i j) where
  build Γ := match Γ.vars[j]?, Γ.cont[i]? with
    | some d, some s => ⟨s,[.integer d]⟩
    | _, _ => .bad
  correct Γ a := by
    simp only [Code.resumeVar,Frame.read,List.getElem?_map]
    cases Γ.vars[j]? with
    | none => cases Γ.cont[i]? <;> rfl
    | some d =>
      cases Γ.cont[i]? <;> simp [Plan.close,Test.check,Plan.bad,guard] <;> split <;> simp_all <;> rfl

def bind (l : Builder x) (r : Builder y) : Builder (x.bind y) where
  build Γ :=
    let p := l.build Γ
    p.pair (r.build (Γ.put p.out.vals)) Result.keep
  correct Γ a := by
    simp only [Code.bind,← l.correct Γ a]
    exact Plan.step _ a (fun s => r.build (Γ.put s.vals))
      (fun s => y.infer ((Γ.read a).put s.vals)) (r.correct _ _)

def tagged (name : String) (b : Builder x) : Builder (Code.tagged name x) where
  build Γ := (b.build Γ).map fun s => ⟨.tagged name s.vals,s.row⟩
  correct Γ a := by
    simp only [Code.tagged,← b.correct Γ a]
    exact Plan.close_map _ _ _ _ rfl

def isZero (b : Builder x) : Builder x.isZero where
  build Γ :=
    let p := b.build Γ
    (p.map fun s => ⟨.fixed booleans,s.row⟩).require (.integer p.out.vals)
  correct Γ a := by
    simp only [Code.isZero,← b.correct Γ a,Plan.close_require]
    rw [Plan.close_map _ _ _ (fun s => ⟨booleans,s.row⟩) rfl]
    cases h : (b.build Γ).close a with
    | none => split <;> rfl
    | some s => cases Plan.value h; rfl

end Builder
end Fresh.Effect.Branch.Open
