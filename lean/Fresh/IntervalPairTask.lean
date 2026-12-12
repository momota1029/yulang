import Fresh.IntervalPairState

/-!
A depth obligation remembers one upper and at most one lower.
Every child obligation of a simultaneous span comes from one of
these small fragments. A domain projection needs a parent upper
even if the child itself only has an upper.
-/
namespace Fresh.Interval.Rigid.Pair
open Refine

abbrev Task := Option I × I

def tasks (s : Span) : List Task :=
  s.hi.flatMap fun u => (none,u) :: s.lo.map (fun l => (some l,u))

def fragment (t : Task) : Span := ⟨t.1.toList,[t.2]⟩

def next (v : Labels) (g : Graph) (t : Task) : List Task :=
  match t.2 with
  | .field k a => tasks (if v k then g.span a else g.step (fragment t) false)
  | .arr .. => tasks (g.step (fragment t) true) ++ tasks (g.step (fragment t) false)
  | _ => []

def Short (v : Labels) (g : Graph) : Nat → Task → Prop
  | 0, _ => False
  | n+1, t => ∀ u ∈ next v g t, Short v g n u

def Bounded (v : Labels) (g : Graph) (n : Nat) (s : Span) :=
  ∀ t ∈ tasks s, Short v g n t

variable {s : Span} {g : Graph} {v : Labels} {t : Task} {l u y : I}

theorem single : (none,u) ∈ tasks s ↔ u ∈ s.hi := by
  simp [tasks]

theorem both : (some l,u) ∈ tasks s ↔ l ∈ s.lo ∧ u ∈ s.hi := by
  simp only [tasks,List.mem_flatMap,List.mem_cons,List.mem_map,Prod.mk.injEq,
    reduceCtorEq,Option.some.injEq,false_and,false_or]
  constructor
  · rintro ⟨x,h,z,m,rfl,rfl⟩
    exact ⟨m,h⟩
  · exact fun ⟨m,h⟩ => ⟨u,h,l,m,rfl,rfl⟩

theorem fragments (m : t ∈ tasks s) :
    (fragment t).lo ⊆ s.lo ∧ t.2 ∈ s.hi := by
  obtain ⟨_|x,u⟩ := t
  · exact ⟨List.nil_subset _,single.mp m⟩
  · exact ⟨by simpa [fragment] using (both.mp m).1,(both.mp m).2⟩

theorem step_cover (root : y ∈ s.hi) {neg} (m : t ∈ tasks (g.step s neg)) :
    ∃ p ∈ tasks s, t ∈ tasks (g.step (fragment p) neg) := by
  obtain ⟨_|a,b⟩ := t <;> cases neg <;>
    simp only [single,both,Graph.step,List.mem_filter,Bool.and_eq_true,List.any_eq_true,
      decide_eq_true_eq,Bool.false_eq_true,↓reduceIte] at m
  · obtain ⟨hb,rb,u,p,e⟩ := m
    refine ⟨(none,u),single.mpr p,single.mpr ?_⟩
    simp [Graph.step,fragment,hb,rb,e]
  · obtain ⟨hb,rb,l,p,e⟩ := m
    refine ⟨(some l,y),both.mpr ⟨p,root⟩,single.mpr ?_⟩
    simp [Graph.step,fragment,hb,rb,e]
  · obtain ⟨⟨ha,ra,l,p,e⟩,hb,rb,u,q,f⟩ := m
    refine ⟨(some l,u),both.mpr ⟨p,q⟩,both.mpr ?_⟩
    simp [Graph.step,fragment,ha,ra,hb,rb,e,f]
  · obtain ⟨⟨ha,ra,u,q,e⟩,hb,rb,l,p,f⟩ := m
    refine ⟨(some l,u),both.mpr ⟨p,q⟩,both.mpr ?_⟩
    simp [Graph.step,fragment,ha,ra,hb,rb,e,f]

theorem Short.mono {n k} (h : Short v g n t) (le : n ≤ k) : Short v g k t := by
  induction n generalizing k t with
  | zero => exact False.elim h
  | succ n ih =>
    cases k with
    | zero => contradiction
    | succ k => exact fun _ m => ih (h _ m) (Nat.le_of_succ_le_succ le)

theorem Bounded.step {j n} (h : Kernel v g j) (ok : Valid g j s) (m : y ∈ s.hi)
    (d : Bounded v g (n+1) s) {neg} (pos : HasChild y neg)
    (ordinary : ∀ k a, y = .field k a → v k = false) :
    Bounded v g n (g.step s neg) := by
  intro t mem
  obtain ⟨p,r,q⟩ := step_cover m mem
  have shape := h.high_shape ok m (fragments r).2
  apply d p r t
  cases eq : p.2 <;> cases y <;> simp [eq,tag,HasChild] at shape pos
  · subst neg
    subst_vars
    simp [next,eq,ordinary _ _ rfl,q]
  · cases neg <;> simp [next,eq,q]

end Fresh.Interval.Rigid.Pair
