import Fresh.EffectResidual
import Fresh.Horn

/-! Open script rows. Saturate the finite graph of inclusions once, before
    choosing any callback. Atoms stand for entire signed rows, including
    rows with infinite support. Edges here copy rows unchanged. A transfer
    across a handler is a separate operation, not an inclusion edge. -/
namespace Fresh.Effect.ScriptRows
variable {n : Nat}

inductive Atom where
  | formal (i : Nat)
  | captured (i : Nat)
  | operation (k : Key)
  deriving DecidableEq

def Atom.eval (input shared : Nat → Row n) : Atom → Row n
  | .formal i => input i
  | .captured i => shared i
  | .operation k => fun x => x = raw k

def Atom.fresh (offset : Nat) : Atom → Atom
  | .formal i => .formal (offset + i)
  | a => a

theorem instantiate (input shared : Nat → Row n) (offset : Nat) (a : Atom) :
    (a.fresh offset).eval input shared =
      a.eval (fun i => input (offset + i)) shared := by
  cases a <;> rfl

structure Graph where
  seeds : List (Nat × Atom)
  edges : List (Nat × Nat)

namespace Graph
variable (g : Graph)

def rules : List (Horn.Clause Nat) := g.edges.map fun e => ⟨e.2,[e.1]⟩

def solve (i : Nat) : List Atom :=
  (g.seeds.filter fun s => decide (i ∈ Horn.close g.rules [s.1])).map Prod.snd

def result (ρ : Atom → Row n) (i : Nat) : Row n :=
  fun x => ∃ a ∈ g.solve i, ρ a x

def Model (ρ : Atom → Row n) (r : Nat → Row n) : Prop :=
  (∀ i a, (i,a) ∈ g.seeds → ∀ x, ρ a x → r i x) ∧
  (∀ i j, (i,j) ∈ g.edges → ∀ x, r i x → r j x)

theorem closed (ρ : Atom → Row n) : g.Model ρ (g.result ρ) := by
  constructor
  · intro i a mem x h
    refine ⟨a,List.mem_map.mpr ⟨(i,a),List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩,h⟩
    exact decide_eq_true (Horn.keep _ _ (.head _))
  · rintro i j edge x ⟨a,mem,h⟩
    obtain ⟨s,p,rfl⟩ := List.mem_map.mp mem
    obtain ⟨seed,here⟩ := List.mem_filter.mp p
    refine ⟨_,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨seed,?_⟩,rfl⟩,h⟩
    apply decide_eq_true
    apply Horn.closed _ _ ⟨j,[i]⟩ (List.mem_map.mpr ⟨_,edge,rfl⟩)
    simpa [rules] using of_decide_eq_true here

theorem least {ρ : Atom → Row n} {r} (model : g.Model ρ r) :
    ∀ i x, g.result ρ i x → r i x := by
  rintro i x ⟨a,mem,h⟩
  obtain ⟨⟨j,b⟩,p,rfl⟩ := List.mem_map.mp mem
  obtain ⟨seed,here⟩ := List.mem_filter.mp p
  apply Horn.least (P := fun k => r k x) _ _ i (of_decide_eq_true here)
  · intro c hit premise
    obtain ⟨⟨u,v⟩,e,rfl⟩ := List.mem_map.mp hit
    exact model.2 _ _ e _ (premise u (.head _))
  · intro k eq
    rw [List.mem_singleton] at eq
    subst k
    exact model.1 _ _ seed _ h

theorem exact (input shared : Nat → Row n) (i : Nat) (x : Mark n) :
    g.result (Atom.eval input shared) i x ↔
      ∀ r, g.Model (Atom.eval input shared) r → r i x :=
  ⟨fun h _ m => g.least m _ _ h,fun h => h _ (g.closed _)⟩
end Graph

def across (p q : Zone n) (a : Row n) : Row n := fun x => a (move q p x)

/-- A protected callback survives the inner catch. No fresh assumption
    on the other coordinates or finiteness of the input row is needed. -/
theorem forward (a : Row n) (b : Fin n) (m : Permission) (k : Key)
    (denied : m.allows k = false) (outside : ∀ x, a x → x.weight b = 0) :
    let q := enter root b m
    across q root (residual (across root q a) (raw k) .total) = a := by
  dsimp only
  funext x
  simp only [across,residual,roundtrip,Pattern.covers,Bool.true_eq_false,or_false]
  apply propext
  refine ⟨And.left,fun h => ⟨h,fun eq => ?_⟩⟩
  have key : x.key = k := congrArg Mark.key eq
  have w := congrArg (fun t : Mark n => t.weight b) eq
  simp [move,enter,raw,origin,root,key,denied,outside _ h] at w

/-- A strict call evaluates the function, the argument and finally its
    latent computation. The latter's row can be reused at every call. -/
theorem activate {α β : Type} {P : α → Prop} {Q : β → Prop}
    {f : Trace n (α → Trace n β)} {arg : Trace n α} {now actual later : Row n}
    (callee : f.Fits now (fun u => ∀ v, P v → (u v).Fits later Q))
    (value : arg.Fits actual P) :
    (f.bind fun u => arg.bind u).Fits (join (join later actual) now) Q :=
  callee.bind fun _ h => value.bind h

theorem twice {α : Type} {P Q : α → Prop} {arg : Trace n α} {actual later : Row n}
    {u : α → Trace n α} (value : arg.Fits actual P)
    (callee : ∀ v, P v ∨ Q v → (u v).Fits later Q) :
    ((arg.bind u).bind u).Fits (join later actual) Q := by
  have first := value.bind (f := u) (fun v h => callee v (.inl h))
  have second := first.bind (f := u) (fun v h => callee v (.inr h))
  exact second.mono (fun _ h => h.elim Or.inl id) (fun _ => id)

end Fresh.Effect.ScriptRows
