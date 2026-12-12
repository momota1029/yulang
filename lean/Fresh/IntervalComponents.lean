import Fresh.IntervalLetContext
import Fresh.Components

/-!
Resolved references of pure unary functions. A call demands a function
type, so arguments and results can mention any of the caller's centers.
Slots are local to a component, except for the common captured slots.
-/
namespace Fresh.Interval.Scc
open Named (Term Value eval)
open Components (Path same same_exact reachable reach_exact)

structure Call where
  caller : Nat
  target : Nat
  arg : Term
  out : Term
  deriving Repr

def Call.ty (c : Call) : Term := .arr c.arg c.out

structure Program where
  variance : Center.Declarations
  names : List Nat
  captured : List Nat
  arg : Nat → Term
  bounds : Nat → Center.System
  calls : List Call

namespace Program

def ty (p : Program) (i : Nat) : Term := .arr (p.arg i) (.var i)

def graph (p : Program) : Components.Graph := p.calls.map fun c => (c.caller,c.target)

def Closed (p : Program) :=
  ∀ c ∈ p.calls, c.caller ∈ p.names ∧ c.target ∈ p.names

def closed (p : Program) :=
  p.calls.all fun c => decide (c.caller ∈ p.names ∧ c.target ∈ p.names)

theorem closed_exact (p : Program) : p.closed = true ↔ p.Closed := by
  simp [closed,Closed,List.all_eq_true]

def Inside (p : Program) (i j : Nat) :=
  j ∈ p.names ∧ Path p.graph i j ∧ Path p.graph j i

def members (p : Program) (i : Nat) := p.names.eraseDups.filter (same p.graph i)

theorem members_exact (p : Program) (i j) : j ∈ p.members i ↔ p.Inside i j := by
  simp [members,Inside,same_exact]

def support (p : Program) (i : Nat) :=
  p.names.filter fun j => decide (j ∈ reachable p.graph i)

def rank (p : Program) (i : Nat) := (p.support i).length

def order (p : Program) :=
  p.names.mergeSort fun i j => decide (p.rank i ≤ p.rank j)

variable {p : Program} {i j k : Nat} {c : Call}

theorem self (dec : i ∈ p.names) : i ∈ p.members i :=
  (members_exact _ _ _).mpr ⟨dec,.refl,.refl⟩

theorem same_members (h : j ∈ p.members i) : p.members j = p.members i := by
  obtain ⟨_,a,b⟩ := (members_exact _ _ _).mp h
  unfold members
  apply List.filter_congr
  intro k _
  apply Bool.eq_iff_iff.mpr
  rw [same_exact,same_exact]
  exact ⟨fun ⟨l,r⟩ => ⟨a.trans l,r.trans b⟩,fun ⟨l,r⟩ => ⟨b.trans l,r.trans a⟩⟩

theorem same_rank (h : j ∈ p.members i) : p.rank j = p.rank i := by
  obtain ⟨_,a,b⟩ := (members_exact _ _ _).mp h
  unfold rank support
  congr 1
  apply List.filter_congr
  intro k _
  simp only [decide_eq_decide,reach_exact]
  exact ⟨a.trans,b.trans⟩

theorem shorter (dec : i ∈ p.names) (path : Path p.graph i j)
    (no : ¬ Path p.graph j i) : p.rank j < p.rank i := by
  have sub : (p.support j).Sublist (p.support i) := by
    have eq : (p.support i).filter (fun x => decide (x ∈ reachable p.graph j)) =
        p.support j := by
      rw [support,List.filter_filter]
      apply List.filter_congr
      intro x _
      apply Bool.eq_iff_iff.mpr
      simp only [Bool.and_eq_true,decide_eq_true_eq,reach_exact]
      exact ⟨And.left,fun t => ⟨t,path.trans t⟩⟩
    rw [← eq]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro le
  have present : i ∈ p.support i := List.mem_filter.mpr
    ⟨dec,decide_eq_true ((reach_exact _ _ _).mpr .refl)⟩
  rw [← sub.eq_of_length_le le] at present
  exact no ((reach_exact _ _ _).mp (of_decide_eq_true (List.mem_filter.mp present).2))

theorem earlier (ok : p.Closed) (dec : i ∈ p.names) (mem : c ∈ p.calls)
    (src : c.caller ∈ p.members i) (out : c.target ∉ p.members i) :
    p.rank c.target < p.rank i := by
  have path := ((members_exact _ _ _).mp src).2.1
  have edge : (c.caller,c.target) ∈ p.graph := List.mem_map.mpr ⟨_,mem,rfl⟩
  have fwd := path.next edge
  exact shorter dec fwd (fun back =>
    out ((members_exact _ _ _).mpr ⟨(ok c mem).2,fwd,back⟩))

theorem ordered (p : Program) :
    p.order.Pairwise (fun i j => p.rank i ≤ p.rank j) := by
  have sorted := List.pairwise_mergeSort
    (le := fun i j => decide (p.rank i ≤ p.rank j))
    (by simp; exact fun _ _ _ => Nat.le_trans)
    (by simp; exact fun i j => Nat.le_total _ _) p.names
  simpa [order] using sorted

end Program
end Fresh.Interval.Scc
