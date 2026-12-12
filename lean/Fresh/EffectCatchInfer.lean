import Fresh.EffectCatchRun

/-! A common expression interface lets a case appear in a guard or a
    handler, and a catch appear in a scrutinee or another arm. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

namespace Handler
variable (h : Handler n)

def infer (Γ : Ctx n) (s : Summary n) :=
  (Returns.infer Γ s.vals h.values).bind fun a =>
    (Ops.infer (Γ.push s) h.allow h.ops).map (h.result s a)

def Typing (Γ : Ctx n) (s t : Summary n) :=
  ∃ a b, Returns.Typing Γ s.vals h.values a ∧ Ops.Typing (Γ.push s) h.allow h.ops b ∧
    h.result s a b = t

theorem exact (Γ s t) : h.infer Γ s = some t ↔ h.Typing Γ s t := by
  simp only [infer,Typing,Option.bind_eq_some_iff,Option.map_eq_some_iff,
    Returns.exact,Ops.exact,exists_and_left]

theorem inferred {Γ σ s t input} (ty : h.infer Γ s = some t)
    (ok : Valid Γ σ) (fit : s.OK input) : t.OK (h.run σ input) := by
  obtain ⟨_,_,values,ops,rfl⟩ := (h.exact ..).mp ty
  exact h.safe values ops ok fit

theorem denied {a : Operation n} (mem : a ∈ h.ops) (no : h.allow.allows a.key = false)
    (Γ s) : h.infer Γ s = none := by
  cases e : h.infer Γ s with
  | none => rfl
  | some t =>
    obtain ⟨_,_,_,ops,_⟩ := (h.exact ..).mp e
    rw [ops.allowed a mem] at no
    contradiction

theorem covered {as Γ s t} (has : h.values = some as) (ok : h.infer Γ s = some t) :
    Cases.Covered s.vals as := by
  obtain ⟨_,_,ty,_,_⟩ := (h.exact ..).mp ok
  rw [has] at ty
  exact (Cases.coverage ..).mp (Cases.Typing.complete ty)

theorem results (s a b : Summary n) (x) :
    x ∈ (h.result s a b).vals ↔ x ∈ a.vals ∨ x ∈ b.vals := List.mem_append

theorem effects (s a b : Summary n) (o) :
    o ∈ (h.result s a b).row ↔
      (o ∈ s.row ∧ Ops.removes h.ops h.zone o = false) ∨ o ∈ a.row ∨ o ∈ b.row := by
  simp only [result,List.mem_append,Ops.retained]

end Handler

namespace Code

def catchWith (x : Code n) (h : Handler n) : Code n where
  run σ := h.run σ (x.run σ)
  infer Γ := (x.infer Γ).bind (h.infer Γ)
  Typing Γ t := ∃ s, x.Typing Γ s ∧ h.Typing Γ s t
  exact _ _ := by simp only [Option.bind_eq_some_iff,x.exact,h.exact]
  safe {_ _ _} ty ok := by
    obtain ⟨_,input,_,_,values,ops,rfl⟩ := ty
    exact h.safe values ops ok (x.safe input ok)

theorem rejected (e : Code n) (Γ) : e.infer Γ = none ↔ ¬ ∃ s, e.Typing Γ s := by
  simp only [← e.exact,← Option.isSome_iff_exists,← Option.not_isSome_iff_eq_none]

theorem unique (e : Code n) {Γ a b} (ha : e.Typing Γ a) (hb : e.Typing Γ b) : a = b :=
  Option.some.inj (((e.exact ..).mpr ha).symm.trans ((e.exact ..).mpr hb))

theorem closed_safe (e : Code n) {s} (ok : e.infer {} = some s) :
    s.OK (e.run {}) := e.inferred ok (by simp [Valid])

end Code
end Fresh.Effect.Branch
