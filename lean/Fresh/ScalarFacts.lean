import Fresh.MonoExecutable

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
open Fresh.Interval Fresh.Mono Yulang

/-- Only exact shapes are recorded. Writing none shadows a known
    binding when a call or application has no known result shape. -/
abbrev Facts := Index (Option Scalar)

def shape (t : Facts) : Term → Option Scalar
  | .num _ | .add _ _ => some .int
  | .bit _ | .zero _ => some .bool
  | .var i => (t.read i).join
  | .bind i a b => shape (t.write i (shape t a)) b

variable {k : Nat} {t : Facts} {Γ : Context k} {s : Poly.Locals k} {le : Order k}

def Agrees (t : Facts) (Γ : Context k) :=
  ∀ i c, (t.read i).join = some c → Γ i = some c.ref

theorem no_facts (Γ : Context k) : Agrees .empty Γ := by
  intro _ _ h
  contradiction

theorem Agrees.bind {i a resolved} (ok : Agrees t Γ)
    (hit : ∀ c, resolved = some c → a = c.ref) :
    Agrees (t.write i resolved) (put Γ i a) := by
  intro j c h
  by_cases eq : j = i
  · subst j
    simp [Index.read_write] at h
    simp [put,overlay,single,hit c h]
  · rw [Index.read_write,ite_eq_right eq] at h
    simp [put,overlay,single,Ne.symm eq,ok j c h]

theorem Agrees.save {i a resolved} (ok : Agrees t (Poly.ctx s))
    (hit : ∀ c, resolved = some c → a = Poly.plain c.ref) :
    Agrees (t.write i resolved) (Poly.ctx (Source.save s i a)) := by
  intro j c h
  by_cases eq : j = i
  · subst j
    simp [Index.read_write] at h
    simp [Poly.ctx,scalars,Source.save,overlay,single,hit c h,Poly.plain]
  · rw [Index.read_write,ite_eq_right eq] at h
    have old := ok j c h
    simpa [Poly.ctx,scalars,Source.save,overlay,single,Ne.symm eq] using old

theorem shape_exact (ok : Agrees t Γ) {a : Term} {z} (ty : a.Types le Γ z) :
    ∀ c, shape t a = some c → z = c.ref := by
  induction a generalizing t Γ z with
  | num | bit => intro c h; cases h; exact ty
  | var i =>
    intro c h
    exact Option.some.inj (Eq.trans (Eq.symm ty) (ok i c h))
  | add =>
    obtain ⟨_,_,_,_,_,_,eq⟩ := ty
    intro c h
    cases h
    exact eq
  | zero =>
    obtain ⟨_,_,_,eq⟩ := ty
    intro c h
    cases h
    exact eq
  | bind i a b ia ib =>
    obtain ⟨v,h,rest⟩ := ty
    exact ib (ok.bind (ia ok h)) rest

def fits (input : Option Scalar) (s : Signature) : Bool :=
  input.all (fun c => decide (s.arg = c))

theorem fits_of_argument (ok : Agrees t Γ) (proper : Proper le) {a : Term} {z} {sig : Signature}
    (ty : a.Types le Γ z) (sub : le z sig.arg.ref) : fits (shape t a) sig = true := by
  rw [fits]
  cases h : shape t a with
  | none => rfl
  | some c =>
    rw [shape_exact ok ty _ h] at sub
    cases sig with
    | mk input output =>
      cases c <;> cases input <;>
        first | rfl | exact False.elim (proper.noBool sub) | exact False.elim (proper.noInt sub)

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Link
