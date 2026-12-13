import Fresh.UnionOpenCall

/-! Resolved literals of unary containers. The enclosing syntax assigns
    distinct fresh centers to different literals. Elements constrain the
    center from below. No element gives no lower constraint. -/
namespace Fresh.Interval.UnionFlow.OpenFlow.Named
variable {N : Type}

structure Literal (N : Type) where
  owner : N
  output : Nat
  center : Nat
  elements : List Nat

def Literal.lower (l : Literal N) : Problem (Head N) where
  seeds := [(l.output,.app l.owner l.center)]
  edges := l.elements.map fun x => (x,l.center)

theorem Literal.exact (l : Literal N) (s) :
    Models l.lower s ↔ s l.output (.app l.owner l.center) ∧
      ∀ x ∈ l.elements, Sub (s x) (s l.center) := by
  constructor
  · intro h
    exact ⟨h.seed _ (.head _),fun x m => h.edge _ (List.mem_map.mpr ⟨x,m,rfl⟩)⟩
  · rintro ⟨m,h⟩
    constructor
    · simpa [lower] using m
    · simpa [lower] using h
    · simp [lower]

/-- Each list can be checked under its own later requirements, even
    when they reach a shared site. An empty list still has a head. -/
theorem Literal.demand (l : Literal N) {s} (ok : Models l.lower s)
    {d} (req : Requires [(l.output,.app l.owner d)] s) :
    ∀ a, s l.center a → Meets s d a :=
  (req _ (.head _) _ ((l.exact s).mp ok).1).2

def singleton (k a : N) : Problem (Head N) :=
  extend { seeds := [(2,.atom a)] } (Literal.mk k 0 1 [2]).lower

theorem singleton_interval (k a : N) :
    let b := interval (singleton k a) (gather (singleton k a)) 1
    b.center = 1 ∧ b.lo = [.atom a] ∧ b.hi = [] := by
  refine ⟨rfl,?_,rfl⟩
  simp [interval,lower,gather,origin,singleton,extend,Literal.lower,walk,next,Scan.bump]

theorem singleton_all (k a : N) (x : Ty (Head N)) :
    (∃ s, Models (singleton k a) s ∧ s 1 = x) ↔ x (.atom a) := by
  constructor
  · rintro ⟨s,h,rfl⟩
    exact h.edge (2,1) (.head _) _ (h.seed (2,.atom a) (.head _))
  · intro m
    let s : Env (Head N) := fun i v =>
      if i = 1 then x v else if i = 2 then v = .atom a else v = .app k 1
    refine ⟨s,⟨?_,?_,?_⟩,rfl⟩
    · simp [singleton,extend,Literal.lower,s]
    · simpa [singleton,extend,Literal.lower,s,Sub] using m
    · simp [singleton,extend,Literal.lower]

end Fresh.Interval.UnionFlow.OpenFlow.Named
