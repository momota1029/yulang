import Fresh.EffectPolyCall

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


abbrev Code (k : Nat) := Stage (Problem 0 k × Nat)

def Models (c : Code k) (s) (m : Graph 0 S) (v : Ref k → S) (z : Slot k) :=
  ∃ q, c = .ready (q,z.left) ∧ q.focus = z.ty ∧ q.Models s m v

def Owns {n} (a : Slots k n) (c : Code k) :=
  ∀ q i, c = .ready (q,i) → Owned a q.nodes

def before {A : Type} (x : Build k A) (cont : A → Code k) : Code k :=
  match x with
  | none => .fail
  | some (y,cs) => (cont y).bind fun (q,n) => .ready (Steps.addEdges q q.focus cs,n)

theorem before_owns {n} (a : Slots k n) {A : Type} (x : Build k A) (cont : A → Code k)
    (h : ∀ y, Owns a (cont y)) : Owns a (before x cont) := by
  intro q i ok
  cases x with
  | none => contradiction
  | some p =>
    obtain ⟨y,cs⟩ := p
    obtain ⟨⟨r,j⟩,eq,e⟩ := (Stage.bound ..).mp ok
    cases e
    exact h y r i eq

theorem before_exact {A : Type} (x : Build k A) (cont : A → Code k)
    (s) (m : Graph 0 S) (v z) :
    Models (before x cont) s m v z ↔
      ∃ y, Build.Yields (order m v) x y ∧ Models (cont y) s m v z := by
  cases x with
  | none => simp [Models,before,Build.Yields_none]
  | some pair =>
    obtain ⟨y,cs⟩ := pair
    constructor
    · rintro ⟨q,h,e,sat⟩
      obtain ⟨⟨r,j⟩,eq,h⟩ := (Stage.bound ..).mp h
      obtain ⟨rfl,ej⟩ := Prod.mk.inj (Stage.ready.inj h)
      obtain ⟨model,edges⟩ := (Steps.add_exact ..).mp sat
      exact ⟨y,⟨cs,rfl,edges⟩,r,by rw [← ej]; exact eq,e,model⟩
    · rintro ⟨_,⟨_,e,edges⟩,q,eq,h,sat⟩
      cases e
      exact ⟨_,(Stage.bound ..).mpr ⟨(q,_),eq,rfl⟩,h,(Steps.add_exact ..).mpr ⟨sat,edges⟩⟩

def join (lhs : Stage (Problem 0 k)) (rhs : Problem 0 k → Code k) : Code k :=
  lhs.bind fun l => (rhs l).bind fun (r,n) => .ready (combine l r,n)

theorem join_owns {n j} (a : Slots k (n+j)) (l : Stage (Problem 0 k)) (r : Problem 0 k → Code k)
    (hl : ∀ q, l = .ready q → Owned (first a) q.nodes)
    (hr : ∀ q, Owns (last a) (r q)) : Owns a (join l r) := by
  intro q i ok
  obtain ⟨left,h,k⟩ := (Stage.bound ..).mp ok
  obtain ⟨⟨right,n⟩,g,e⟩ := (Stage.bound ..).mp k
  cases e
  exact combine_owned (hl left h) (hr left right i g)

theorem join_exact {n j} (a : Slots k (n+j)) (u : Unique a)
    (l : Stage (Problem 0 k)) (r : Problem 0 k → Code k)
    (hl : ∀ q, l = .ready q → Owned (first a) q.nodes)
    (hr : ∀ q, Owns (last a) (r q)) (s) (m : Graph 0 S) (v z) :
    Models (join l r) s m v z ↔
      ∃ q, l = .ready q ∧ q.Models s m v ∧ Models (r q) s m v z := by
  constructor
  · rintro ⟨q,eq,t,sat⟩
    obtain ⟨left,h,k⟩ := (Stage.bound ..).mp eq
    obtain ⟨⟨right,b⟩,g,e⟩ := (Stage.bound ..).mp k
    obtain ⟨rfl,en⟩ := Prod.mk.inj (Stage.ready.inj e)
    have sep := apart u (hl left h) (hr left right b g)
    obtain ⟨p,q⟩ := (combined sep ..).mp sat
    exact ⟨left,h,p,right,by rw [← en]; exact g,t,q⟩
  · rintro ⟨left,h,sat,right,g,t,rest⟩
    have sep := apart u (hl left h) (hr left right _ g)
    exact ⟨_,(Stage.bound ..).mpr ⟨left,h,(Stage.bound ..).mpr ⟨(right,_),g,rfl⟩⟩,t,
      (combined sep ..).mpr ⟨sat,rest⟩⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
