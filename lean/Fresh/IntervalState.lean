import Fresh.IntervalGraph

/-!
A state keeps just the rigid bounds exposed by the graph. Taking a
function domain exchanges the two sides. Following a child always
includes the consequences of its own inequalities.
-/
namespace Fresh.Interval
open Refine Small

structure Graph where
  ns : List I
  edges : Constraints

def graph (cs : Constraints) : Graph := ⟨nodes cs,saturate cs⟩

structure Span where
  lo : List I
  hi : List I
  deriving DecidableEq, Repr

def tag : I → Input
  | .hole _ | .any => .any
  | .atom b => .atom b
  | .field k _ => .field k .any
  | .arr .. => .arr .any .any

def child (negative : Bool) : I → I
  | .field _ t => if negative then .any else t
  | .arr a b => if negative then a else b
  | _ => .any

def Graph.span (g : Graph) (x : I) : Span :=
  ⟨g.ns.filter (fun a => decide (tag a ≠ .any ∧ (a,x) ∈ g.edges)),
   g.ns.filter (fun b => decide (tag b ≠ .any ∧ (x,b) ∈ g.edges))⟩

def Graph.step (g : Graph) (s : Span) (neg : Bool) : Span :=
  let ls := if neg then s.hi else s.lo
  let us := if neg then s.lo else s.hi
  ⟨g.ns.filter (fun a => decide (tag a ≠ .any) &&
      ls.any (fun l => decide ((a,child neg l) ∈ g.edges))),
   g.ns.filter (fun b => decide (tag b ≠ .any) &&
      us.any (fun u => decide ((child neg u,b) ∈ g.edges)))⟩

def Ordered (s t : Span) := s.lo ⊆ t.lo ∧ t.hi ⊆ s.hi

def Fits (ρ : Assignment) (s : Span) (x : Input) :=
  (∀ a ∈ s.lo, tag a ≠ .any ∧ Sub (a.read ρ) x) ∧
  (∀ b ∈ s.hi, tag b ≠ .any ∧ Sub x (b.read ρ))

variable {g : Graph} {ρ : Assignment} {s t : Span} {a b : I} {x : Input}

theorem span_lo (g : Graph) (x a) :
    a ∈ (g.span x).lo ↔ a ∈ g.ns ∧ tag a ≠ .any ∧ (a,x) ∈ g.edges := by
  simp [Graph.span]

theorem span_hi (g : Graph) (x b) :
    b ∈ (g.span x).hi ↔ b ∈ g.ns ∧ tag b ≠ .any ∧ (x,b) ∈ g.edges := by
  simp [Graph.span]

theorem span_order (closed : ClosedGraph g.ns g.edges) (e : (a,b) ∈ g.edges) :
    Ordered (g.span a) (g.span b) := by
  simp only [Ordered,List.subset_def,span_lo,span_hi]
  exact ⟨fun {_} ⟨m,r,h⟩ => ⟨m,r,closed.trans h e⟩,
    fun {_} ⟨m,r,h⟩ => ⟨m,r,closed.trans e h⟩⟩

theorem step_order (g : Graph) (inc : Ordered s t) :
    Ordered (g.step s false) (g.step t false) ∧ Ordered (g.step t true) (g.step s true) := by
  simp only [Ordered,Graph.step,List.subset_def,List.mem_filter,Bool.and_eq_true,
    List.any_eq_true,↓reduceIte,Bool.false_eq_true]
  exact ⟨⟨fun {_} ⟨m,r,z,h,e⟩ => ⟨m,r,z,inc.1 h,e⟩,fun {_} ⟨m,r,z,h,e⟩ => ⟨m,r,z,inc.2 h,e⟩⟩,
    ⟨fun {_} ⟨m,r,z,h,e⟩ => ⟨m,r,z,inc.2 h,e⟩,fun {_} ⟨m,r,z,h,e⟩ => ⟨m,r,z,inc.1 h,e⟩⟩⟩

theorem span_fits (ok : Satisfies g.edges ρ) (a) : Fits ρ (g.span a) (a.read ρ) := by
  simp only [Fits,span_lo,span_hi]
  exact ⟨fun _ ⟨_,r,h⟩ => ⟨r,ok _ _ h⟩,fun _ ⟨_,r,h⟩ => ⟨r,ok _ _ h⟩⟩

theorem rigid_tag (ρ) (ne : tag a ≠ .any) :
    head (a.read ρ) = tag a ∧ a.read ρ ≠ .any := by
  cases a <;> simp_all [tag,head,I.read]

theorem Fits.upper (fit : Fits ρ s x) (m : b ∈ s.hi) :
    head x = tag b ∧ x ≠ .any := by
  obtain ⟨ne,le⟩ := fit.2 _ m
  obtain ⟨eq,rigid⟩ := rigid_tag ρ ne
  have h := (align le rigid).1.trans eq
  exact ⟨h,fun top => ne (h.symm.trans (by rw [top]; rfl))⟩

private theorem read_child (ρ) (ne : tag a ≠ .any) (dir) :
    (child dir a).read ρ = if dir then arg (a.read ρ) else out (a.read ρ) := by
  cases a <;> cases dir <;> simp_all [tag,child,I.read,out,arg]

theorem Fits.step (ok : Satisfies g.edges ρ) (fit : Fits ρ s x) (ne : x ≠ .any) :
    Fits ρ (g.step s false) (out x) ∧ Fits ρ (g.step s true) (arg x) := by
  simp only [Fits,Graph.step,List.mem_filter,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq,↓reduceIte,Bool.false_eq_true]
  refine ⟨⟨?_,?_⟩,?_,?_⟩
  · rintro l ⟨_,r,u,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.1 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,sub_trans sub (align h ne).2.1⟩
  · rintro u ⟨_,r,l,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.2 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,sub_trans (align h (rigid_tag ρ rigid).2).2.1 sub⟩
  · rintro l ⟨_,r,u,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.2 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,sub_trans sub (align h (rigid_tag ρ rigid).2).2.2⟩
  · rintro u ⟨_,r,l,mem,e⟩
    obtain ⟨rigid,h⟩ := fit.1 _ mem
    have sub := ok _ _ e
    rw [read_child ρ rigid] at sub
    exact ⟨r,sub_trans (align h ne).2.2 sub⟩

end Fresh.Interval
