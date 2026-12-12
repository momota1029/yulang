import Fresh.IntervalRigidSolver

/-!
Interleave ordinary positive propagation with extra consequences
drawn from a finite set of subterms. No assignment chosen by the
type solver is used as a premise of a propagation rule.
-/
namespace Fresh.Interval.Policy
open Refine

structure Rules where
  pool : List I
  emit : Constraints → Constraints
  mono : ∀ {g h}, g ⊆ h → emit g ⊆ emit h
  bounded : ∀ {g}, nodes g ⊆ pool → nodes (emit g) ⊆ pool

variable {cs g : Constraints}

theorem nodes_mono (sub : cs ⊆ g) : nodes cs ⊆ nodes g := by
  intro x m
  simp only [nodes,List.mem_eraseDups,List.mem_flatMap] at m ⊢
  obtain ⟨e,h,k⟩ := m
  exact ⟨e,sub h,k⟩

theorem nodes_append {ns} (l : nodes cs ⊆ ns) (r : nodes g ⊆ ns) :
    nodes (cs ++ g) ⊆ ns := by
  simp only [List.subset_def,nodes,List.mem_eraseDups,List.flatMap_append,List.mem_append] at *
  exact fun m => m.elim (fun h => l h) (fun h => r h)

theorem nodes_sat (cs) : nodes (saturate cs) ⊆ nodes cs := by
  intro x m
  rw [nodes,List.mem_eraseDups,List.mem_flatMap] at m
  obtain ⟨⟨a,b⟩,h,t⟩ := m
  obtain ⟨l,r⟩ := ((saturate_iff _ _ _).mp h).valid
  exact (List.mem_append.mp t).elim (fun h => below_node l h) (fun h => below_node r h)

theorem close_sat (cs) : ClosedGraph (nodes (saturate cs)) (saturate cs) :=
  let c := saturated cs
  ⟨fun _ m => c.refl _ (nodes_sat _ m), c.trans, c.down⟩

theorem least_sat (cl : ClosedGraph (nodes g) g) (sub : cs ⊆ g) : saturate cs ⊆ g := by
  rintro ⟨x,y⟩ m
  exact ((saturate_iff _ _ _).mp m).least
    ⟨fun _ h => cl.refl _ (nodes_mono sub h),cl.trans,cl.down⟩ sub

def run (p : Rules) (cs : Constraints) : Constraints :=
  let g := graph cs
  let add := Rigid.fresh p.pool g (p.emit g.edges)
  if _h : add = [] then g.edges else run p (add ++ cs)
termination_by (Rigid.remaining p.pool cs).length
decreasing_by exact Rigid.decreases _h

theorem fixed (p : Rules) {cs : Constraints} (sub : nodes cs ⊆ p.pool) :
    cs ⊆ run p cs ∧ ClosedGraph (nodes (run p cs)) (run p cs) ∧ p.emit (run p cs) ⊆ run p cs := by
  have bound := p.bounded (List.Subset.trans (nodes_sat cs) sub)
  rw [run]
  split
  · rename_i done
    refine ⟨kept cs,close_sat cs,?_⟩
    rintro ⟨x,y⟩ m
    apply Decidable.byContradiction
    intro no
    obtain ⟨l,r⟩ := endpoints m
    have mem : (x,y) ∈ Rigid.fresh p.pool (graph cs) (p.emit (graph cs).edges) :=
      List.mem_filter.mpr ⟨m,decide_eq_true ⟨no,bound l,bound r⟩⟩
    rw [done] at mem; contradiction
  · let add := Rigid.fresh p.pool (graph cs) (p.emit (saturate cs))
    have prev : nodes add ⊆ p.pool :=
      fun _ h => bound (nodes_mono (cs := add) (fun _ m => (List.mem_filter.mp m).1) h)
    have ih := fixed p (nodes_append prev sub)
    exact ⟨fun _ m => ih.1 (List.mem_append_right _ m),ih.2⟩
termination_by (Rigid.remaining p.pool cs).length
decreasing_by exact Rigid.decreases (by assumption)

theorem least (p : Rules) (cl : ClosedGraph (nodes g) g) (done : p.emit g ⊆ g)
    {cs : Constraints} (sub : cs ⊆ g) : run p cs ⊆ g := by
  have sat := least_sat cl sub
  rw [run]
  split
  · exact sat
  · apply least p cl done
    intro e m
    rcases List.mem_append.mp m with l | r
    · exact done (p.mono sat (List.mem_filter.mp l).1)
    · exact sub r
termination_by (Rigid.remaining p.pool cs).length
decreasing_by exact Rigid.decreases (by assumption)

end Fresh.Interval.Policy
