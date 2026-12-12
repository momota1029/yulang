import Fresh.EffectArmCoverage

/-! The result domain and effect row of a computation. Bound values
    and shallow continuations have separate de Bruijn indices. A failed
    match or a malformed use of an index evaluates to none. -/
namespace Fresh.Effect.Branch
variable {n : Nat}

structure Summary (n : Nat) where
  vals : Domain
  row : Events n

abbrev Run (n : Nat) := Trace n (Option Value)
abbrev Resume (n : Nat) := Nat → Run n

namespace Summary

def empty : Summary n := ⟨[],[]⟩
def merge (a b : Summary n) : Summary n := ⟨a.vals ++ b.vals,a.row ++ b.row⟩
def keep (a b : Summary n) : Summary n := ⟨b.vals,a.row ++ b.row⟩

def OK (s : Summary n) (t : Run n) :=
  t.Fits (denotes s.row) (fun x => ∃ y, x = some y ∧ point y ∈ s.vals)

variable {s r : Summary n} {t : Run n}

theorem OK.left (ok : s.OK t) (r) : (s.merge r).OK t :=
  Trace.Fits.mono ok (fun _ m => List.mem_append_left _ m)
    (fun _ ⟨_,h,m⟩ => ⟨_,h,List.mem_append_left _ m⟩)

theorem OK.right (ok : r.OK t) (s : Summary n) : (s.merge r).OK t :=
  Trace.Fits.mono ok (fun _ m => List.mem_append_right _ m)
    (fun _ ⟨_,h,m⟩ => ⟨_,h,List.mem_append_right _ m⟩)

theorem OK.after (ok : r.OK t) (s : Summary n) : (s.keep r).OK t :=
  Trace.Fits.mono ok (fun _ m => List.mem_append_right _ m) (fun _ => id)

theorem OK.seq (ok : s.OK t) {f : Option Value → Run n}
    (step : ∀ x, point x ∈ s.vals → r.OK (f (some x))) :
    (s.keep r).OK (t.bind f) := by
  apply Trace.Fits.mono (Trace.Fits.bind (a := denotes s.row) (b := denotes r.row)
    (Q := fun x => ∃ y, x = some y ∧ point y ∈ r.vals) ok ?_)
  · exact fun _ h => List.mem_append.mpr (Or.symm h)
  · exact fun _ => id
  · rintro _ ⟨x,rfl,m⟩
    exact step x m

theorem OK.closed (ok : s.OK t) (pure : s.row = []) :
    ∃ x, t = .ret (some x) ∧ point x ∈ s.vals := by
  cases t with
  | ret => obtain ⟨x,rfl,h⟩ := ok; exact ⟨x,rfl,h⟩
  | ask =>
    have bad := ok.1
    simp [denotes,pure] at bad

end Summary

structure Ctx (n : Nat) where
  vars : List Domain := []
  cont : List (Summary n) := []

structure Store (n : Nat) where
  vars : List Value := []
  cont : List (Resume n) := []

def Ctx.put (Γ : Ctx n) (d) := {Γ with vars := d :: Γ.vars}
def Ctx.push (Γ : Ctx n) (s) := {Γ with cont := s :: Γ.cont}
def Store.put (σ : Store n) (x) := {σ with vars := x :: σ.vars}
def Store.push (σ : Store n) (k) := {σ with cont := k :: σ.cont}

def Valid (Γ : Ctx n) (σ : Store n) :=
  (∀ (i : Nat) (d : Domain), Γ.vars[i]? = some d → ∃ x, σ.vars[i]? = some x ∧ point x ∈ d) ∧
  (∀ (i : Nat) (s : Summary n), Γ.cont[i]? = some s → ∃ k : Resume n, σ.cont[i]? = some k ∧ ∀ y, s.OK (k y))

theorem Valid.put {Γ : Ctx n} {σ x d} (ok : Valid Γ σ) (m : point x ∈ d) :
    Valid (Γ.put d) (σ.put x) := by
  refine ⟨?_,ok.2⟩
  rintro (_|i) _ eq
  · cases eq; exact ⟨x,rfl,m⟩
  · exact ok.1 i _ eq

theorem Valid.push {Γ : Ctx n} {σ} {s : Summary n} {k : Resume n}
    (ok : Valid Γ σ) (next : ∀ y, s.OK (k y)) : Valid (Γ.push s) (σ.push k) := by
  refine ⟨ok.1,?_⟩
  rintro (_|i) _ eq
  · cases eq; exact ⟨k,rfl,next⟩
  · exact ok.2 i _ eq

structure Code (n : Nat) where
  run : Store n → Run n
  infer : Ctx n → Option (Summary n)
  Typing : Ctx n → Summary n → Prop
  exact : ∀ Γ s, infer Γ = some s ↔ Typing Γ s
  safe : ∀ {Γ s σ}, Typing Γ s → Valid Γ σ → s.OK (run σ)

end Fresh.Effect.Branch
