import Fresh.EffectRecGraph

namespace Fresh.Effect.Branch.Regular
variable {N A : Type}
abbrev Relation (N A : Type) := N → Head N A → Prop

/-- Edge creation waits for a productive suffix. The other rules
    re-use existing heads. No step creates a new state or tag. -/
def Step (p : Relation N A) : Rule N A → Prop
  | .emit i (.atom a) => p i (.atom a)
  | .emit i (.bit b) => p i (.bit b)
  | .emit i (.edge t j) => ∀ h, p j h → p i (.edge t j)
  | .flow i j f => ∀ h, p j h → f.test h.name h.bool = true → p i h
  | .pop i t j => ∀ k h, p j (.edge t k) → p k h → p i h
  | .visible i j k => ∀ h l, p j h → p k l → l.name = h.name → p i h

def heads (rs : System N A) := rs.filterMap fun r => match r with
  | .emit _ h => some h
  | _ => none

def clauses (hs : List (Head N A)) : Rule N A → List (Horn.Clause (N × Head N A))
  | .emit i (.atom a) => [⟨(i,.atom a),[]⟩]
  | .emit i (.bit b) => [⟨(i,.bit b),[]⟩]
  | .emit i (.edge t j) => hs.map fun h => ⟨(i,.edge t j),[(j,h)]⟩
  | .flow i j f => (hs.filter fun h => f.test h.name h.bool).map fun h => ⟨(i,h),[(j,h)]⟩
  | .pop i t j => hs.flatMap fun e => match e with
    | .edge u k => if t = u then hs.map fun h => ⟨(i,h),[(j,e),(k,h)]⟩ else []
    | _ => []
  | .visible i j k => hs.flatMap fun h =>
    (hs.filter fun l => decide (l.name = h.name)).map fun l => ⟨(i,h),[(j,h),(k,l)]⟩

def compile (rs : System N A) := rs.flatMap (clauses (heads rs))

def solve [DecidableEq N] [DecidableEq A] (rs : System N A) : Table N A :=
  Horn.close (compile rs) []

theorem closed_of_step {p : Relation N A} {rs : System N A}
    (ok : ∀ r ∈ rs, Step p r) : Horn.Closed (compile rs) (fun a => p a.1 a.2) := by
  intro c m h
  obtain ⟨r,mem,b⟩ := List.mem_flatMap.mp m
  have s := ok r mem
  cases r with
  | emit i e =>
    cases e with
    | edge =>
      obtain ⟨e,_,rfl⟩ := List.mem_map.mp b
      exact s e (h _ (.head _))
    | _ => simp only [clauses,List.mem_singleton] at b; subst c; exact s
  | flow =>
    obtain ⟨e,a,rfl⟩ := List.mem_map.mp b
    exact s e (h _ (.head _)) (List.mem_filter.mp a).2
  | pop i t j =>
    obtain ⟨e,_,m⟩ := List.mem_flatMap.mp b
    cases e with
    | edge u k =>
      by_cases a : t = u
      · subst u
        simp only [ite_true] at m
        obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
        exact s k e (h _ (.head _)) (h _ (.tail _ (.head _)))
      · simp [a] at m
    | _ => contradiction
  | visible =>
    obtain ⟨e,_,m⟩ := List.mem_flatMap.mp b
    obtain ⟨l,a,rfl⟩ := List.mem_map.mp m
    exact s e l (h _ (.head _)) (h _ (.tail _ (.head _))) (of_decide_eq_true (List.mem_filter.mp a).2)

variable [DecidableEq N] [DecidableEq A]

theorem induction {p : Relation N A} {rs : System N A}
    (ok : ∀ r ∈ rs, Step p r) {i h} (m : (i,h) ∈ solve rs) : p i h :=
  Horn.least (closed_of_step ok) (by simp) _ m

theorem origin {rs : System N A} {i h} (m : (i,h) ∈ solve rs) : h ∈ heads rs := by
  apply induction (p := fun _ x => x ∈ heads rs) _ m
  intro r mem
  cases r with
  | emit i e =>
    have eq : e ∈ heads rs := List.mem_filterMap.mpr ⟨_,mem,rfl⟩
    cases e with
    | edge => exact fun _ _ => eq
    | _ => exact eq
  | flow => exact fun _ a _ => a
  | pop => exact fun _ _ _ b => b
  | visible => exact fun _ _ a _ _ => a

end Fresh.Effect.Branch.Regular
