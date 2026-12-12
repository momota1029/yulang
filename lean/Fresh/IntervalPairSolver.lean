import Fresh.IntervalPairClosure

/-! A Boolean satisfiability test over the original finite subterms.
    It never constructs a candidate assignment. -/
namespace Fresh.Interval.Rigid.Pair
open Refine

def graphOf (cs : Constraints) (fs : List Fact) : Graph :=
  ⟨nodes cs,fs.filterMap fun
    | .le a b => some (a,b)
    | .joint .. => none⟩

def accepts (v cs) :=
  let fs := (compute v cs).facts
  fs.all passes && finiteCheck v (graphOf cs fs)

variable {v : Labels} {cs : Constraints} {fs : List Fact} {x y : I}

theorem edge : (x,y) ∈ (graphOf cs fs).edges ↔ Fact.le x y ∈ fs := by
  rw [graphOf]
  simp only [List.mem_filterMap]
  constructor
  · rintro ⟨e,m,p⟩
    cases e <;> simp at p
    obtain ⟨rfl,rfl⟩ := p
    exact m
  · exact fun h => ⟨_,h,rfl⟩

theorem Closed.kernel (h : Closed v cs (· ∈ fs)) (ok : ∀ f ∈ fs, passes f = true) :
    Kernel v (graphOf cs fs) (fun a b => Fact.joint a b ∈ fs) := by
  have root (a) (m : a ∈ nodes cs) : Fact.le a a ∈ fs ∧ Fact.joint a a ∈ fs :=
    ⟨h.seed _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,m,.head _⟩)),
     h.seed _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨a,m,.tail _ (.head _)⟩))⟩
  constructor
  · constructor
    · exact fun a m => edge.mpr (root _ m).1
    · intro a b c l r
      exact edge.mpr (h.two (edge.mp l) (edge.mp r) _ (by simp [combine]))
    · rintro a b m ⟨x,y⟩ p
      exact edge.mpr (h.one (edge.mp m) _ (List.mem_map.mpr ⟨(x,y),p,rfl⟩))
  · exact fun m => below_node m
  · exact fun e => of_decide_eq_true (ok _ (edge.mp e))
  · exact fun m => (root _ m).2
  · intro a b x y p l r
    have left : Fact.joint x b ∈ fs := h.two (edge.mp l) p _ (by simp [combine])
    exact h.two (edge.mp r) left _ (by simp [combine])
  · intro a b p l r
    exact ((of_decide_eq_true (ok _ p)).resolve_left l).resolve_left r
  · intro a b p l r
    exact h.one p _ (List.mem_append_left _ (descend_mem.mpr ⟨l,r,rfl⟩))
  · intro k a b inv p
    exact edge.mpr (h.one p _ (List.mem_append_right _ (lock_mem.mpr ⟨k,a,b,rfl,rfl,inv,rfl⟩)))

theorem exact (v cs) : accepts v cs = true ↔ ∃ ρ, Sat v cs ρ := by
  let fs := (compute v cs).facts
  have close : Closed v cs (· ∈ fs) := (complete v cs).2
  have ends : ∀ a b, (a,b) ∈ (graphOf cs fs).edges →
      a ∈ nodes cs ∧ b ∈ nodes cs :=
    fun _ _ m => computed (inside v cs) _ (edge.mp m)
  simp only [accepts,Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨ok,done⟩
    obtain ⟨ρ,sat⟩ := ((close.kernel ok).finite_exact ends).mp done
    exact ⟨ρ,fun a b m => sat _ _ (edge.mpr (close.seed _
      (List.mem_append_left _ (List.mem_map.mpr ⟨(a,b),m,rfl⟩))))⟩
  · rintro ⟨ρ,sat⟩
    have good := computed (holds sat)
    exact ⟨fun _ m => (good _ m).passes,finite_complete (ρ := ρ)
      (fun _ _ m => good _ (edge.mp m))⟩

theorem equivalent (v cs) : accepts v cs = (Rigid.solve v cs).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [exact,Option.isSome_iff_exists,Rigid.solve_exact]

end Fresh.Interval.Rigid.Pair
