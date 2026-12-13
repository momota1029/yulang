import Fresh.ScriptRows

/-! The inclusion graph with total shallow catches. The edge from
    an action to the handler result drops exact raw keys. Arm effects
    and invocations of k use ordinary, unfiltered edges. -/
namespace Fresh.Effect.ScriptRows
variable {n : Nat}

def protect (x : Mark n) : Mark (n+1) :=
  ⟨x.key,Fin.cases 1 x.weight⟩

def release (x : Mark (n+1)) : Mark n :=
  ⟨x.key,fun i => x.weight i.succ⟩

theorem release_protect (x : Mark n) : release (protect x) = x := by
  apply Mark.ext rfl
  intro i
  simp [release,protect]

def inside (s : Nat → Row n) (a : Nat) : Row (n+1) :=
  fun x => ∃ y, s a y ∧ protect y = x

theorem protected_ne {s : Nat → Row n} {a x} (h : inside s a x) (k : Key) :
    x ≠ raw k := by
  obtain ⟨y,_,rfl⟩ := h
  intro eq
  have e := congrArg (fun m : Mark (n+1) => m.weight 0) eq
  simp [protect,raw,origin,root] at e

structure Edge where
  src : Nat
  dst : Nat
  blocked : List Key

def Edge.pass (e : Edge) : Atom → Bool
  | .operation k => decide (k ∉ e.blocked)
  | _ => true

def Edge.forwards (e : Edge) (x : Mark n) := ∀ k ∈ e.blocked, x ≠ raw k

variable (input shared : Nat → Row n)

abbrev lookup := Atom.eval (inside input) (inside shared)

theorem pass_iff (e : Edge) (a : Atom) (x : Mark (n+1)) (h : lookup input shared a x) :
    e.pass a = true ↔ e.forwards x := by
  cases a with
  | formal _ | captured _ =>
    exact ⟨fun _ k _ => protected_ne h k, fun _ => rfl⟩
  | operation k =>
    change x = raw k at h
    subst x
    simp only [Edge.pass,decide_eq_true_eq,Edge.forwards]
    constructor
    · intro no j mem eq
      have eq' : k = j := congrArg Mark.key eq
      exact no (eq' ▸ mem)
    · exact fun f m => f k m rfl

structure Filtered where
  seeds : List (Nat × Atom)
  edges : List Edge

namespace Filtered
variable (g : Filtered)

def rules (a : Atom) : List (Horn.Clause Nat) :=
  (g.edges.filter fun e => e.pass a).map fun e => ⟨e.dst,[e.src]⟩

def solve (i : Nat) : List Atom :=
  (g.seeds.filter fun s => decide (i ∈ Horn.close (g.rules s.2) [s.1])).map Prod.snd

def result (i : Nat) : Row (n+1) :=
  fun x => ∃ a ∈ g.solve i, lookup input shared a x

def Model (r : Nat → Row (n+1)) : Prop :=
  (∀ i a, (i,a) ∈ g.seeds → ∀ x, lookup input shared a x → r i x) ∧
  (∀ e ∈ g.edges, ∀ x, r e.src x → e.forwards x → r e.dst x)

theorem closed : g.Model input shared (g.result input shared) := by
  constructor
  · intro i a mem x h
    refine ⟨a,List.mem_map.mpr ⟨(i,a),List.mem_filter.mpr ⟨mem,?_⟩,rfl⟩,h⟩
    exact decide_eq_true (Horn.keep _ _ (.head _))
  · rintro e edge x ⟨a,mem,h⟩ allow
    obtain ⟨s,p,rfl⟩ := List.mem_map.mp mem
    obtain ⟨seed,here⟩ := List.mem_filter.mp p
    refine ⟨_,List.mem_map.mpr ⟨s,List.mem_filter.mpr ⟨seed,?_⟩,rfl⟩,h⟩
    have pass := (pass_iff input shared e _ x h).mpr allow
    apply decide_eq_true
    apply Horn.closed (g.rules s.2) [s.1] ⟨e.dst,[e.src]⟩
      (List.mem_map.mpr ⟨e,List.mem_filter.mpr ⟨edge,pass⟩,rfl⟩)
    simpa using of_decide_eq_true here

theorem least {r} (model : g.Model input shared r) :
    ∀ i x, g.result input shared i x → r i x := by
  rintro i x ⟨a,mem,h⟩
  obtain ⟨⟨j,b⟩,p,rfl⟩ := List.mem_map.mp mem
  obtain ⟨seed,here⟩ := List.mem_filter.mp p
  apply Horn.least (P := fun k => r k x) _ _ i (of_decide_eq_true here)
  · intro c hit premise
    obtain ⟨e,m,rfl⟩ := List.mem_map.mp hit
    obtain ⟨edge,pass⟩ := List.mem_filter.mp m
    exact model.2 e edge x (premise _ (.head _)) ((pass_iff input shared e b x h).mp pass)
  · intro k eq
    rw [List.mem_singleton] at eq
    subst k
    exact model.1 _ _ seed _ h

/-- After dropping the fresh coordinate, the symbolic result evaluated
    in the caller is the exact projection of the least inner solution. -/
theorem projected (i : Nat) (x : Mark n) :
    (∃ a ∈ g.solve i, Atom.eval input shared a x) ↔
      ∀ r, g.Model input shared r → ∃ y, r i y ∧ release y = x := by
  constructor
  · rintro ⟨a,m,h⟩ r model
    cases a with
    | formal k | captured k =>
      exact ⟨protect x, g.least input shared model i _ ⟨_,m,x,h,rfl⟩, release_protect x⟩
    | operation k =>
      change x = raw k at h
      subst x
      exact ⟨raw k,g.least input shared model i _ ⟨_,m,rfl⟩,rfl⟩
  · intro all
    obtain ⟨y,⟨a,m,h⟩,rfl⟩ := all _ (g.closed input shared)
    refine ⟨a,m,?_⟩
    cases a with
    | formal k | captured k =>
      obtain ⟨z,p,rfl⟩ := h
      rw [release_protect]
      exact p
    | operation k =>
      change y = raw k at h
      subst y
      rfl

end Filtered
end Fresh.Effect.ScriptRows
