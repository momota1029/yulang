import Fresh.IntervalPairTogether

/-! Interpreting pair facts in a final reference graph makes every
    inference rule admissible there. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def Within (v : Labels) (cs : Constraints) : Fact → Prop
  | .le a b => (a,b) ∈ saturate cs
  | .joint a b => Together v cs a b

variable {v : Labels} {cs ds : Constraints}

theorem within (done : Memo.Final v ds) (sub : cs ⊆ ds) :
    Closed v cs (Within v ds) := by
  have cl := saturated ds
  constructor
  · intro f m
    rcases seed_cases m with ⟨a,b,p,rfl⟩|⟨a,p,rfl|rfl⟩
    · exact kept ds (sub p)
    · exact cl.refl _ (Policy.nodes_mono sub p)
    · have n := Policy.nodes_mono sub p
      exact ⟨n,n,_,done.root n,List.Subset.refl _,List.Subset.refl _⟩
  · intro f h t m
    cases f with
    | le a b =>
      obtain ⟨⟨x,y⟩,p,rfl⟩ := List.mem_map.mp m
      exact cl.down h p
    | joint a b =>
      change Together v ds a b at h
      rcases List.mem_append.mp m with u|w
      · obtain ⟨l,r,rfl⟩ := descend_mem.mp u
        exact h.down done l r
      · obtain ⟨k,x,y,rfl,rfl,inv,rfl⟩ := lock_mem.mp w
        exact h.lock inv
  · intro f g h p t m
    cases f <;> cases g <;> simp [combine] at m
    · obtain ⟨rfl,rfl⟩ := m
      exact cl.trans h p
    · change Together v ds _ _ at p
      rcases m with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact p.up h (cl.refl _ p.2.1)
      · exact p.up (cl.refl _ p.1) h

def index (v cs) := graphOf cs (compute v cs).facts

theorem index_sub (done : Memo.Final v ds) (sub : cs ⊆ ds) :
    Memo.Extends (index v cs) (graph ds) := by
  refine ⟨Policy.nodes_mono sub,?_⟩
  rintro ⟨a,b⟩ m
  exact computed (within done sub) _ (edge.mp m)

theorem index_kept (v cs) : cs ⊆ (index v cs).edges := by
  rintro ⟨a,b⟩ m
  exact edge.mpr ((complete v cs).2.seed _
    (List.mem_append_left _ (List.mem_map.mpr ⟨(a,b),m,rfl⟩)))

theorem index_ends (v cs) : ∀ a b, (a,b) ∈ (index v cs).edges → a ∈ nodes cs ∧ b ∈ nodes cs :=
  fun _ _ m => computed (inside v cs) _ (edge.mp m)

theorem index_kernel (ok : accepts v cs = true) :
    Kernel v (index v cs) (fun a b => Fact.joint a b ∈ (compute v cs).facts) := by
  simp only [accepts,Bool.and_eq_true,List.all_eq_true] at ok
  exact (complete v cs).2.kernel ok.1

end Fresh.Interval.Rigid.Pair
