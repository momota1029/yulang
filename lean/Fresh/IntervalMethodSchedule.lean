import Fresh.IntervalMethodScc

/-!
Install one enabled method reference at a time. Every order from
ordinary references to a fixed point gives the same dependency relation,
SCCs and export. A stopped graph can still be ambiguous or ill-typed.
-/
namespace Fresh.Interval.Method.Block
open Components (same same_exact)

def pending (p : Block) (G : Components.Graph) := (p.nextEdges G).filter (fun e => decide (e ∉ G))

inductive Schedule (p : Block) : Components.Graph → Prop where
  | start : Schedule p p.ordinary
  | add : Schedule p G → e ∈ p.pending G → Schedule p (e :: G)

variable {p : Block} {G : Components.Graph} {e : Nat × Nat}

theorem pending_exact (p : Block) (G) : p.pending G = [] ↔ p.nextEdges G ⊆ G := by
  constructor
  · intro nil e m
    by_cases seen : e ∈ G
    · exact seen
    · have h : e ∈ p.pending G := List.mem_filter.mpr ⟨m,decide_eq_true seen⟩
      rw [nil] at h; contradiction
  · intro sub
    cases h : p.pending G with
    | nil => rfl
    | cons e _ =>
      have mem : e ∈ p.pending G := by rw [h]; exact List.mem_cons_self
      obtain ⟨next,fresh⟩ := List.mem_filter.mp mem
      exact False.elim (of_decide_eq_true fresh (sub next))

-- This measure is used only in the termination proof.
def remaining (p : Block) (G : Components.Graph) :=
  p.dependencies.filter fun e => decide (e ∉ G)

theorem step_decreases (h : e ∈ p.pending G) :
    (remaining p (e :: G)).length < (remaining p G).length := by
  have shrink : remaining p (e :: G) = (remaining p G).filter (fun f => decide (f ≠ e)) := by
    simp only [remaining,List.filter_filter]
    apply List.filter_congr
    intro f _
    simp
  rw [shrink]
  obtain ⟨next,fresh⟩ := List.mem_filter.mp h
  exact List.length_filter_lt_length_iff_exists.mpr
    ⟨e,List.mem_filter.mpr ⟨p.next_sound G next,fresh⟩,by simp⟩

def settle (p : Block) (G : Components.Graph) : Components.Graph :=
  match _h : p.pending G with
  | [] => G
  | e :: _ => settle p (e :: G)
termination_by (remaining p G).length
decreasing_by exact step_decreases (by rw [_h]; exact List.mem_cons_self)

theorem settled {G : Components.Graph} (s : p.Schedule G) :
    p.Schedule (p.settle G) ∧ p.nextEdges (p.settle G) ⊆ p.settle G := by
  rw [settle]
  split
  · exact ⟨s,(pending_exact _ _).mp (by assumption)⟩
  · rename_i e es h
    exact settled (.add s (e := e) (by rw [h]; exact List.mem_cons_self))
termination_by (remaining p G).length
decreasing_by
  apply step_decreases
  rename_i h
  rw [h]
  exact List.mem_cons_self

theorem Schedule.bounds (s : p.Schedule G) : p.ordinary ⊆ G ∧ G ⊆ p.dependencies := by
  induction s with
  | start => exact ⟨List.Subset.refl _,fun _ m => List.mem_append_left _ m⟩
  | add _ h ih =>
    refine ⟨fun _ m => List.mem_cons_of_mem _ (ih.1 m),?_⟩
    intro f m
    rcases List.mem_cons.mp m with rfl | old
    · exact p.next_sound _ (List.mem_filter.mp h).1
    · exact ih.2 old

theorem Schedule.complete (s : p.Schedule G) (done : p.nextEdges G ⊆ G) :
    p.dependencies ⊆ G := by
  have all : links (p.routes p.discover) ⊆ G := by rw [← routes_fixed done]; exact done
  exact fun _ m => (List.mem_append.mp m).elim (fun h => s.bounds.1 h) (fun h => all h)

theorem Schedule.components (s : p.Schedule G) (done : p.nextEdges G ⊆ G) (i j) :
    same G i j = same p.dependencies i j := by
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  exact ⟨fun ⟨a,b⟩ => ⟨a.mono s.bounds.2,b.mono s.bounds.2⟩,
    fun ⟨a,b⟩ => ⟨a.mono (s.complete done),b.mono (s.complete done)⟩⟩

theorem Schedule.result (s : p.Schedule G) (done : p.nextEdges G ⊆ G) (b) :
    p.exportAt G b = p.infer b := by
  cases h : p.canClose G with
  | true => exact (stable_export h s.bounds.2 b).symm
  | false =>
    have no : p.canClose p.dependencies = false := by
      exact Bool.eq_false_iff.mpr (fun ok => by
        have yes := stays_ready ok (s.complete done)
        simp [h] at yes)
    simp [infer,exportAt,h,no]

theorem settle_exact (p : Block) (b) : p.exportAt (p.settle p.ordinary) b = p.infer b :=
  let h := settled (p := p) .start
  h.1.result h.2 b

end Fresh.Interval.Method.Block
