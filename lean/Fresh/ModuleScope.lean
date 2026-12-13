import Std

/-! §2.2–4. Look through a lexical chain, stopping at the first
    applicable scope. Qualified access sees only exported definitions.
    An explicit local definition takes priority over glob imports. -/
namespace Fresh.ModuleScope

inductive Access
  | privateName | band | publicName
  deriving DecidableEq

inductive Origin
  | lexical | sameBand | otherBand
  deriving DecidableEq

def visible : Origin → Access → Bool
  | .lexical, _ | _, .publicName | .sameBand, .band => true
  | _, _ => false

theorem allowed (o : Origin) (a : Access) :
    visible o a = true ↔
    o = .lexical ∨ a = .publicName ∨ (o = .sameBand ∧ a = .band) := by
  cases o <;> cases a <;> decide

variable {V : Type}
inductive Result (V : Type)
  | missing | found (v : V) | ambiguous

structure Frame (V : Type) where
  localName : Option V
  opened : Result V

def Frame.answer (f : Frame V) : Result V :=
  match f.localName with
  | some x => .found x
  | none => f.opened

def search : List (Frame V) → Result V
  | [] => .missing
  | f :: rest =>
    match f.answer with
    | .missing => search rest
    | r => r

theorem nearest (fs : List (Frame V)) (r : Result V) (ok : r ≠ .missing) :
    search fs = r ↔ ∃ before f after, fs = before ++ f :: after ∧
      (∀ x ∈ before, Frame.answer x = .missing) ∧ Frame.answer f = r := by
  constructor
  · induction fs with
    | nil => exact fun h => False.elim (ok h.symm)
    | cons f fs ih =>
      intro h
      cases eq : f.answer with
      | missing =>
        obtain ⟨bs,g,tail,e,all,good⟩ := ih (by simpa [search,eq] using h)
        exact ⟨f::bs,g,tail,by simp [e],by simp [eq]; exact all,good⟩
      | found _ | ambiguous =>
        exact ⟨[],f,fs,rfl,by simp,by simpa [search,eq] using h⟩
  · rintro ⟨bs,f,tail,rfl,all,good⟩
    induction bs with
    | nil => cases r <;> simp_all [search]
    | cons x xs ih =>
      have hx := all x (by simp)
      have rest := ih (fun y hy => all y (by simp [hy]))
      simpa [search,hx] using rest

def work : List (Frame V) → Nat
  | [] => 0
  | f :: rest => match f.answer with
    | .missing => work rest + 1
    | _ => 1

theorem frames (fs : List (Frame V)) : work fs ≤ fs.length := by
  induction fs with
  | nil => exact Nat.le_refl _
  | cons f fs ih => cases h : f.answer <;> simp [work,h,ih]

end Fresh.ModuleScope
