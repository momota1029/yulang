import Fresh.EffectCaseStatic

/-! Symbolic value rows. Holes stand for arbitrary finite domains,
    including alternatives with a tag already present in the prefix.
    Coverage and the visible type use separate residual operations. -/
namespace Fresh.Effect.Branch.Open

abbrev Values := Nat → Domain

inductive Ty where
  | fixed (d : Domain)
  | var (i : Nat)
  | plus (l r : Ty)
  | tagged (name : String) (d : Ty)
  | bound (p : Pat) (d : Ty)
  | miss (p : Pat) (d : Ty)
  | visible (input pending : Ty)
  deriving Repr

namespace Ty

def read (θ : Values) : Ty → Domain
  | .fixed d => d
  | .var i => θ i
  | .plus l r => l.read θ ++ r.read θ
  | .tagged t x => (x.read θ).map (.tag t)
  | .bound p d => p.bindings (d.read θ)
  | .miss p d => (d.read θ).filter fun x => (p.pick x).isNone
  | .visible a b => (Scope.mk (a.read θ) (b.read θ)).visible

def slot (d : Ty) (t : String) : Ty := .bound (.tag t .bind) d

theorem slot_exact (θ d t x) : x ∈ (slot d t).read θ ↔ Data.tag t x ∈ d.read θ := by
  rw [slot,read,Pat.bindings,List.mem_filterMap]
  constructor
  · rintro ⟨p,m,h⟩
    cases p with
    | tag k y =>
      by_cases e : t = k
      · subst k; simp only [Pat.pick,ite_true,Option.some.injEq] at h; exact h ▸ m
      · simp [Pat.pick,e] at h
    | _ => contradiction
  · intro m
    exact ⟨_,m,by simp [Pat.pick]⟩

theorem slot_union (θ l r t x) :
    x ∈ (slot (.plus l r) t).read θ ↔ x ∈ (slot l t).read θ ∨ x ∈ (slot r t).read θ := by
  simp only [slot_exact,read,List.mem_append]

theorem leftover (θ input pending t x) :
    x ∈ (slot (.visible input pending) t).read θ ↔
      x ∈ (slot input t).read θ ∧ ∃ y, y ∈ (slot pending t).read θ := by
  simp only [slot_exact,read,Scope.visible_exact]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨p,m,h⟩
    cases p with
    | tag k y => cases h; exact ⟨y,m⟩
    | _ => contradiction
  · rintro ⟨y,m⟩; exact ⟨_,m,rfl⟩

end Ty

structure Split where
  input : Ty
  pending : Ty
  deriving Repr

namespace Split
def start (x : Ty) : Split := ⟨x,x⟩
def remaining (s : Split) : Ty := .visible s.input s.pending
def skip (s : Split) (p : Pat) (guarded : Bool) :=
  if guarded then s else {s with pending := Ty.miss p s.pending}
def read (s : Split) (θ : Values) : Scope := ⟨s.input.read θ,s.pending.read θ⟩

theorem skipped (s : Split) (p g θ) :
    (s.skip p g).read θ = (s.read θ).skip p g := by
  cases g <;> simp [skip,read,Scope.skip,Ty.read]
  exact (List.filter_eq_self.mpr fun _ _ => rfl).symm

def after {n} : Split → Cases n → Split
  | s, [] => s
  | s, a :: as => after (s.skip a.pat a.guard.isSome) as

theorem after_exact {n} (s : Split) (as : Cases n) (θ) :
    (s.after as).pending.read θ = Cases.rest (s.read θ) as := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih => rw [after,ih,skipped]; rfl

theorem covered {n} (x : Ty) (as : Cases n) (θ) :
    ((start x).after as).pending.read θ = [] ↔ Cases.Covered (x.read θ) as := by
  rw [after_exact]
  exact Cases.coverage ..

end Split
end Fresh.Effect.Branch.Open
