import Fresh.EffectOpenEffects

/-! The open plan contains first-order row expressions and obligations.
    Instantiating it needs neither the original expression nor its code. -/
namespace Fresh.Effect.Branch.Open
variable {n : Nat}

inductive Test where
  | impossible
  | closed (d : Ty)
  | integer (d : Ty)
  | boolean (d : Ty)
  deriving Repr

def Test.check (θ : Values) : Test → Bool
  | .impossible => false
  | .closed d => decide (d.read θ = [])
  | .integer d => (d.read θ).all fun p => decide (p = .int ())
  | .boolean d => (d.read θ).all fun p => decide (p ∈ booleans)

structure Frame (n : Nat) where
  vars : List Ty := []
  cont : List (Result n) := []

namespace Frame
def put (Γ : Frame n) (t) := {Γ with vars := t :: Γ.vars}
def push (Γ : Frame n) (s) := {Γ with cont := s :: Γ.cont}
def read (Γ : Frame n) (a : Assignment n) : Ctx n :=
  ⟨Γ.vars.map (Ty.read a.vals),Γ.cont.map (Result.read a)⟩
end Frame

structure Plan (n : Nat) where
  out : Result n
  tests : List Test := []

namespace Plan

def pure (x : Ty) : Plan n := ⟨⟨x,.fixed []⟩,[]⟩
def empty : Plan n := ⟨.empty,[]⟩
def bad : Plan n := ⟨.empty,[.impossible]⟩

def close (p : Plan n) (a : Assignment n) :=
  if p.tests.all (Test.check a.vals) then some (p.out.read a) else none

def require (p : Plan n) (t : Test) : Plan n := {p with tests := t :: p.tests}

def map (p : Plan n) (f : Result n → Result n) := {p with out := f p.out}

def pair (p q : Plan n) (f : Result n → Result n → Result n) : Plan n :=
  ⟨f p.out q.out,p.tests ++ q.tests⟩

theorem close_bad (a : Assignment n) : bad.close a = none := rfl

theorem close_require (p : Plan n) (t a) :
    (p.require t).close a = if t.check a.vals then p.close a else none := by
  cases h : t.check a.vals <;> simp [close,require,h]

theorem close_map (p : Plan n) (a f) (g : Summary n → Summary n)
    (eq : (f p.out).read a = g (p.out.read a)) :
    (p.map f).close a = (p.close a).map g := by
  unfold close map
  dsimp only
  split <;> simp [eq]

theorem close_pair (p q : Plan n) (a f) (g : Summary n → Summary n → Summary n)
    (eq : (f p.out q.out).read a = g (p.out.read a) (q.out.read a)) :
    (p.pair q f).close a = (p.close a).bind fun s => (q.close a).map (g s) := by
  cases l : p.tests.all (Test.check a.vals) <;> cases r : q.tests.all (Test.check a.vals) <;>
    simp [close,pair,List.all_append,l,r,eq]

theorem keep (p q : Plan n) (a) : (p.pair q Result.keep).close a =
    (p.close a).bind fun s => (q.close a).map s.keep :=
  close_pair p q a Result.keep Summary.keep (Result.read_keep ..)

theorem merge (p q : Plan n) (a) : (p.pair q Result.merge).close a =
    (p.close a).bind fun s => (q.close a).map s.merge :=
  close_pair p q a Result.merge Summary.merge (Result.read_merge ..)

theorem value {p : Plan n} {a s} (ok : p.close a = some s) : p.out.read a = s := by
  unfold close at ok
  split at ok
  · exact Option.some.inj ok
  · contradiction

end Plan

structure Builder (x : Code n) where
  build : Frame n → Plan n
  correct : ∀ Γ a, (build Γ).close a = x.infer (Γ.read a)

end Fresh.Effect.Branch.Open
