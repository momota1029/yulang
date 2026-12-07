import Yulang.I143CorrelatedRowWitness686

/-! Joint pointwise constraints share one selector for every edge.
Protected flow constraints are separate: projection need not preserve them. -/
namespace Yulang.I143.C686.ConflictWitness
open Common (Occurrence Row)
open CommonSignedChoiceSolver (Problem)
open DisjointRows (Disjoint)

abbrev Edge (n : Nat) := Fin n × Fin n

def Legal (edges : List (Edge n)) (R : Fin n → Row) : Prop :=
  ∀ e ∈ edges, Disjoint (R e.1) (R e.2)

structure Select (edges : List (Edge n)) where
  paint : Occurrence → Fin n → Bool
  valid : ∀ e ∈ edges, ∀ p, paint p e.1 = true → paint p e.2 = false

variable {n : Nat} {edges : List (Edge n)}

def mask (s : Select edges) (R : Fin n → Row) : Fin n → Row :=
  fun i p => s.paint p i = true ∧ R i p

theorem safe (edges : List (Edge n)) (s : Select edges) (R : Fin n → Row) :
    Legal edges (mask s R) := by
  rintro e he p ⟨left,right⟩
  exact Bool.noConfusion (right.1.symm.trans (s.valid e he p left.1))

noncomputable def authoredSelect (edges : List (Edge n)) (R : Fin n → Row) (h : Legal edges R) :
    Select edges := by
  classical
  refine ⟨fun p i => decide (R i p),fun edge has p yes => ?_⟩
  exact decide_eq_false (fun r => h edge has p ⟨of_decide_eq_true yes,r⟩)

theorem exact (edges : List (Edge n)) (R : Fin n → Row) :
    Legal edges R ↔ ∃ s : Select edges, ∃ seed, mask s seed = R := by
  classical
  constructor
  · intro h
    refine ⟨authoredSelect edges R h,R,?_⟩
    funext i p
    apply propext
    exact ⟨And.right,fun yes => ⟨decide_eq_true yes,yes⟩⟩
  · rintro ⟨s,seed,rfl⟩
    exact safe edges s seed

theorem with_flow (p : Problem n) (edges : List (Edge n)) (R : Fin n → Row) :
    (p.Models R ∧ Legal edges R) ↔
      ∃ s : Select edges, ∃ seed, p.Models (mask s seed) ∧ mask s seed = R := by
  constructor
  · rintro ⟨models,valid⟩
    obtain ⟨s,seed,h⟩ := (exact edges R).mp valid
    exact ⟨s,seed,h.symm ▸ models,h⟩
  · rintro ⟨s,seed,model,rfl⟩
    exact ⟨model,safe edges s seed⟩

/-- Strong sufficient preservation condition, not automatic or necessary. -/
def stable (p : Problem n) (s : Select edges) : Prop :=
  (∀ c ∈ p.clauses, ∀ i ∈ c.targets, ∀ u v, c.action.run u = some v →
    s.paint u c.source = true → s.paint v i = true) ∧
  (∀ seed ∈ p.heads, s.paint seed.2 seed.1 = true)

theorem mask_preserves (p : Problem n) (s : Select edges) (h : stable p s) (R : Fin n → Row)
    (model : p.Models R) : p.Models (mask s R) := by
  refine ⟨?_,fun seed hSeed => ⟨h.2 seed hSeed,model.2 seed hSeed⟩⟩
  intro c hC u v seen transport
  obtain ⟨i,hI,belongs⟩ := model.1 c hC u v seen.2 transport
  exact ⟨i,hI,h.1 c hC i hI u v transport seen.1,belongs⟩

def collision : List (Edge 2) := [(0,1)]
def leftOnly : Select collision where
  paint _ i := i.val == 0
  valid e h _ _ := by
    obtain rfl := List.mem_singleton.mp h
    rfl

def copies : Problem 2 := ⟨[⟨0,.identity,[1]⟩],[]⟩

theorem copy_model : copies.Models (fun _ _ => True) := by
  refine ⟨?_,fun _ h => by cases h⟩
  intro c listed u v a transport
  obtain rfl := List.mem_singleton.mp listed
  exact ⟨1,List.mem_cons_self,trivial⟩

theorem projection_can_break_flow :
    ¬ copies.Models (mask leftOnly (fun _ _ => True)) := by
  intro falsified
  let p : Occurrence := (0,[])
  obtain ⟨t,mem,yes⟩ := falsified.1 _ List.mem_cons_self p p ⟨rfl,trivial⟩ rfl
  obtain rfl := List.mem_singleton.mp mem
  exact Bool.noConfusion yes.1

end Yulang.I143.C686.ConflictWitness
