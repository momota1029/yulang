import Fresh.EffectPolySequence

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
open Yulang
variable {k : Nat} {S : Type} {le : Order k}


def step (s : Locals k) (fn : Nat) (arg : Term) : Build k (Entry k) :=
  Build.bind (Build.read (s fn)) fun g =>
  Build.bind (arg.generate (ctx s)) fun t =>
  Build.bind (g.slot.call g.nodes t) fun next =>
    Build.pure ⟨g.nodes,next⟩

theorem step_exact (s : Locals k) (fn arg) (r : Order k) (entry) :
    Build.Yields r (step s fn arg) entry ↔
      ∃ g, s fn = some g ∧ ∃ t, arg.Types r (ctx s) t ∧ ∃ next,
        (0 < g.slot.left ∧ Applied g.nodes r g.slot.ty [t] next.ty ∧
          next.left = g.slot.left - 1) ∧ entry = ⟨g.nodes,next⟩ := by
  simp only [step,Build.bind_iff,Build.read_iff,Term.exact,Slot.call_exact,Build.pure_iff]

namespace Uses
variable (f : Lambda) (Γ : Context k) (tag : Ref k) (s : Locals k)

def compile (f : Lambda) (Γ : Context k) (tag : Ref k) (s : Locals k) : (b : Uses) → Slots k (b.count f) → Code k
  | .result i, _ =>
    match s i with
    | none => .fail
    | some e => .ready (seed (fun _ => .var) e.slot.ty [],e.slot.left)
  | .letVal x rhs b, a =>
    before (rhs.generate (ctx s)) fun t => b.compile f Γ tag (save s x (plain t)) a
  | .apply x fn arg b, a =>
    before (step s fn arg) fun entry => b.compile f Γ tag (save s x entry) a
  | .call x args b, a =>
    join (f.compile Γ (ctx s) (first a) tag args) fun l =>
      b.compile f Γ tag (save s x (f.entry args l)) (last a)

theorem owns (b : Uses) (a : Slots k (b.count f)) : Owns a (b.compile f Γ tag s a) := by
  induction b generalizing s with
  | result i =>
    intro q n h
    rw [compile] at h
    split at h
    · contradiction
    · cases h; exact fun _ bad => False.elim (bad rfl)
  | letVal x rhs b ih =>
    rw [compile]
    exact before_owns _ _ _ fun _ => ih _ _
  | apply x fn arg b ih =>
    rw [compile]
    exact before_owns _ _ _ fun _ => ih _ _
  | call x args b ih =>
    rw [compile]
    exact join_owns (n := f.count) (j := b.count f) a _ _
      (fun _ h => f.owned _ _ _ _ _ h) fun _ => ih _ _

theorem exact (b : Uses) (a : Slots k (b.count f)) (u : Unique a)
    (rows) (m : Graph 0 S) (v : Ref k → S) (z : Slot k)
    (bare : RegularNestedModels.Realizes (layout (fun _ => .var)) m Structural.rowLe v) :
    Models (b.compile f Γ tag s a) rows m v z ↔ b.Types f Γ tag m v s a z := by
  induction b generalizing s with
  | result i =>
    cases z
    rw [Types,compile]
    cases hit : s i with
    | none => simp [Models]
    | some e =>
      obtain ⟨ns,⟨t,left⟩⟩ := e
      simp [Models]
      constructor
      · rintro ⟨_,⟨rfl,rfl⟩,eq,_⟩
        exact ⟨eq,rfl⟩
      · rintro ⟨rfl,rfl⟩
        exact ⟨_,⟨rfl,rfl⟩,rfl,(seed_exact ..).mpr ⟨bare,fun _ bad => by contradiction⟩⟩
  | letVal x rhs b ih =>
    rw [compile,before_exact,Types]
    exact exists_congr fun t => and_congr (Term.exact ..) (ih _ _ u)
  | apply x fn arg b ih =>
    rw [compile,before_exact,Types]
    constructor
    · rintro ⟨entry,stepTy,ty⟩
      obtain ⟨g,hit,t,ok,next,h,rfl⟩ := (step_exact ..).mp stepTy
      exact ⟨g,hit,t,ok,next,h,(ih _ _ u).mp ty⟩
    · rintro ⟨g,hit,t,ok,next,h,ty⟩
      exact ⟨_,(step_exact ..).mpr ⟨g,hit,t,ok,next,h,rfl⟩,(ih _ _ u).mpr ty⟩
  | call x args b ih =>
    rw [compile,Types,join_exact (n := f.count) (j := b.count f) a u _ _
      (fun _ h => f.owned _ _ _ _ _ h) (fun _ => b.owns _ _ _ _ _)]
    constructor
    · rintro ⟨l,h,sat,ty⟩
      exact ⟨_,(f.instantiate ..).mp ⟨l,h,sat,rfl⟩,(ih _ _ u.split.2).mp ty⟩
    · rintro ⟨entry,inv,ty⟩
      obtain ⟨l,h,sat,rfl⟩ := (f.instantiate _ _ _ _ _ rows _ _ _).mpr inv
      exact ⟨l,h,sat,(ih _ _ u.split.2).mpr ty⟩

end Uses
end Fresh.Effect.Branch.Regular.Nested.Args.Source.Poly
