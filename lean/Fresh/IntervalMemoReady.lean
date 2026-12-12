import Fresh.IntervalMemoSolver
import Fresh.IntervalPolicy

/-!
At a stable solution, every pair of invariant upper bounds exposed
together is already related in both directions. A smaller graph may
choose a different first upper without leaving this closure.
-/
namespace Fresh.Interval.Rigid.Memo
open Refine Small

structure Final (v : Labels) (cs : Constraints) : Prop where
  solved : ∃ ρ, Sat v cs ρ
  stable : Stable v cs

def Ready (v : Labels) (g : Graph) (s : Span) :=
  ∃ d, Full v g s d ∧ Built v g s d.val ∧ d.extra ⊆ g.edges

variable {v : Labels} {cs : Constraints} {g : Graph} {t : Span} {k : String} {a b : I}

theorem Final.root (done : Final v cs) (m : a ∈ nodes cs) :
    Ready v (graph cs) ((graph cs).span a) := by
  obtain ⟨_,sat⟩ := done.solved
  have ok : Sat v (graph cs).edges _ := closure sat
  exact ⟨_,complete ok,stable_entry ok (saturated _) done.stable m,
    fun _ h => done.stable ((pending_iff _ _ _).mpr ⟨a,m,h⟩)⟩

theorem Ready.tags (ok : Ready v g t) {x y} (l : x ∈ t.hi) (r : y ∈ t.hi) :
    tag x = tag y := by
  obtain ⟨_,_,built,_⟩ := ok
  have forced := built.forces (List.ne_nil_of_mem l)
  exact (forced.2 _ l).trans (forced.2 _ r).symm

theorem Ready.field_step (ok : Ready v g t) (m : I.field k a ∈ t.hi)
    (cov : v k = false) : Ready v g (g.step t false) := by
  cases eq : t.hi with
  | nil => rw [eq] at m; contradiction
  | cons u us =>
    have shape := ok.tags (x := u) (by rw [eq]; exact .head _) m
    cases u <;> simp [tag] at shape
    subst_vars
    obtain ⟨d,h,built,edges⟩ := ok
    cases h with
    | field e child =>
      simp [view,eq,cov] at e
      obtain ⟨rfl,rfl,rfl⟩ := e
      simp [wrap,Built,cov] at built
      exact ⟨_,child,built.2,edges⟩
    | _ => simp_all [view]

theorem Ready.fixed_edges (ok : Ready v g t) (m : I.field k a ∈ t.hi)
    (mem : I.field k a ∈ g.ns) (inv : v k = true) (cl : ClosedGraph g.ns g.edges) :
    ∀ u ∈ t.hi, (u,I.field k a) ∈ g.edges ∧ (I.field k a,u) ∈ g.edges := by
  cases eq : t.hi with
  | nil => simp
  | cons w ws =>
    have shape := ok.tags (x := w) (by rw [eq]; exact .head _) m
    cases w <;> simp [tag] at shape
    subst_vars
    rename_i k b
    obtain ⟨d,h,_,edges⟩ := ok
    have hub (u) (h : u ∈ ws) :
        (u,I.field k b) ∈ g.edges ∧ (I.field k b,u) ∈ g.edges := by
      cases ‹Full v g t d› with
      | field e child =>
        simp [view,eq,inv] at e
        obtain ⟨rfl,rfl,rfl⟩ := e
        exact ⟨edges (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u,h,by simp⟩)),
          edges (List.mem_append_left _ (List.mem_flatMap.mpr ⟨u,h,.head _⟩))⟩
      | _ => simp_all [view]
    rw [eq] at m
    intro u here
    rcases List.mem_cons.mp m with eq' | more <;> rcases List.mem_cons.mp here with rfl | rest
    · rw [← eq']; exact ⟨cl.refl _ mem,cl.refl _ mem⟩
    · rw [eq']; exact hub _ rest
    · exact (hub _ more).symm
    · exact ⟨cl.trans (hub _ rest).1 (hub _ more).2,cl.trans (hub _ more).1 (hub _ rest).2⟩

theorem Ready.arr_step (ok : Ready v g t) (m : I.arr a b ∈ t.hi) :
    Ready v g (g.step t true) ∧ Ready v g (g.step t false) := by
  cases eq : t.hi with
  | nil => rw [eq] at m; contradiction
  | cons u us =>
    have shape := ok.tags (x := u) (by rw [eq]; exact .head _) m
    cases u <;> simp [tag] at shape
    obtain ⟨d,h,built,edges⟩ := ok
    cases h with
    | arr e left right =>
      simp [view,eq] at e
      obtain ⟨rfl,rfl⟩ := e
      exact ⟨⟨_,left,built.2.1,fun _ h => edges (List.mem_append_left _ h)⟩,
        ⟨_,right,built.2.2,fun _ h => edges (List.mem_append_right _ h)⟩⟩
    | _ => simp_all [view]

end Fresh.Interval.Rigid.Memo
