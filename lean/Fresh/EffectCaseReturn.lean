import Fresh.EffectCaseArms

/-! Normal returns go through exactly one table. Omitting the value
    arms is identity, distinct from an explicitly empty case. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

namespace Returns

def run (as : Option (Cases n)) (σ : Store n) : Option Value → Run n
  | none => .ret none
  | some x => match as with
    | none => .ret (some x)
    | some rows => Cases.run σ x rows

def infer (Γ : Ctx n) (d : Domain) : Option (Cases n) → Option (Summary n)
  | none => some ⟨d,[]⟩
  | some as => Cases.infer Γ (.start d) as

def Typing (Γ : Ctx n) (d : Domain) (as : Option (Cases n)) (s : Summary n) :=
  match as with
  | none => s = (⟨d,[]⟩ : Summary n)
  | some rows => Cases.Typing Γ (.start d) rows s

theorem exact (Γ : Ctx n) (d as s) : infer Γ d as = some s ↔ Typing Γ d as s := by
  cases as with
  | none => simp [infer,Typing,eq_comm]
  | some => exact Cases.exact ..

theorem safe {Γ d as s σ x} (ty : Typing (n := n) Γ d as s)
    (ok : Valid Γ σ) (m : point x ∈ d) : s.OK (run as σ (some x)) := by
  cases as with
  | none =>
    change s = _ at ty
    cases ty
    exact ⟨x,rfl,m⟩
  | some => exact Cases.Typing.safe ty ok ⟨m,m⟩

end Returns

namespace Code

def casesOf (x : Code n) (as : Cases n) : Code n where
  run σ := (x.run σ).bind (Returns.run (some as) σ)
  infer Γ := (x.infer Γ).bind fun a => (Cases.infer Γ (.start a.vals) as).map a.keep
  Typing Γ s := ∃ a b, x.Typing Γ a ∧ Cases.Typing Γ (.start a.vals) as b ∧ a.keep b = s
  exact _ _ := by
    simp only [Option.bind_eq_some_iff,Option.map_eq_some_iff,x.exact,Cases.exact,exists_and_left]
  safe {_ _ _} h ok := by
    obtain ⟨a,b,l,r,rfl⟩ := h
    exact (x.safe l ok).seq fun _ m => Cases.Typing.safe r ok ⟨m,m⟩

theorem exhaustive {x : Code n} {Γ as a s} (input : x.infer Γ = some a)
    (checked : (x.casesOf as).infer Γ = some s) : Cases.Covered a.vals as := by
  obtain ⟨_,_,h,arms,_⟩ := ((x.casesOf as).exact ..).mp checked
  cases Option.some.inj (input.symm.trans ((x.exact ..).mpr h))
  exact (Cases.coverage ..).mp arms.complete

theorem nonexhaustive {x : Code n} {Γ as a} (input : x.infer Γ = some a)
    (missing : ¬ Cases.Covered a.vals as) : (x.casesOf as).infer Γ = none := by
  cases h : (x.casesOf as).infer Γ with
  | none => rfl
  | some => exact False.elim (missing (exhaustive input h))

end Code
end Fresh.Effect.Branch
