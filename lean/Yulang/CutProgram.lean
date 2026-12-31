import Yulang.CutObservers

/-!
# Adaptive observations across a default cut

A client can inspect supplier lists and caps, add new links and demands,
and ask for saturation. Its next operation can depend on everything seen
so far. An answer may include the entire history and the final lower
bounds. The two clients need no hypothesis that their decisions coincide.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.CutObservers

open Region (Lower)
open History (Normal)

variable {n : Nat} {read dirty : Nat → Prop} {f g : Graph} {u v : Nat → Cap}

/-- All new operator links have endpoints within the existing graph.
An edit can be a batch of mutually recursive or repeated equations. -/
structure Links (n : Nat) (read dirty : Nat → Prop) where
  more : Nat → List Nat
  bounded : ∀ i j, j ∈ more i → i < n ∧ j < n
  inside : ∀ i j, j ∈ more i → read j
  outside : ∀ i j, j ∈ more i → ¬dirty i

def Links.add (l : Links n read dirty) (g : Graph) : Graph :=
  Array.ofFn (n := g.size) fun i => next g i ++ l.more i

theorem Links.size (l : Links n read dirty) (g : Graph) : (l.add g).size = g.size := by
  simp [add]

theorem Links.row (l : Links n read dirty) (sz : g.size = n) (i : Nat) :
    next (l.add g) i = next g i ++ l.more i := by
  by_cases inside : i < g.size
  · have h : i < (l.add g).size := by rwa [l.size]
    rw [next, Array.getElem?_eq_getElem h, Option.getD_some]
    simp only [add, Array.getElem_ofFn]
  · have h : ¬i < (l.add g).size := by rwa [l.size]
    have nil : l.more i = [] := List.eq_nil_iff_forall_not_mem.mpr fun j e =>
      inside (sz.symm ▸ (l.bounded i j e).1)
    simp [next, Array.getElem?_eq_none (Nat.le_of_not_gt inside),
      Array.getElem?_eq_none (Nat.le_of_not_gt h), nil]

theorem Links.valid (l : Links n read dirty) (sz : g.size = n) (ok : Bounded g) :
    Bounded (l.add g) := by
  intro i j e
  rw [l.row sz, List.mem_append] at e
  rw [l.size]
  exact e.elim (fun old => ok old) fun new => sz.symm ▸ (l.bounded i j new).2

/-- The first mode compares raw executions. The second compares
canonical masks outside the affected set and orders all the others. -/
inductive Paired (read dirty : Nat → Prop) (f g : Graph) : (Nat → Cap) → (Nat → Cap) → Prop where
  | exactRun {u : Nat → Cap} (s : Support f g read) (h : Supported read u) : Paired read dirty f g u u
  | ordered {u v : Nat → Cap} (s : Separation f g read dirty) (r : Related dirty u v)
      (left : ∀ i, i < f.size → Normal (u i)) (right : ∀ i, i < g.size → Normal (v i)) :
      Paired read dirty f g u v

namespace Paired

theorem inputs (a : Paired read dirty f g u v) : Support f g read := by
  cases a with
  | exactRun s _ => exact s
  | ordered s _ _ _ => exact s.toSupport

theorem caps (a : Paired read dirty f g u v) : Related dirty u v := by
  cases a with
  | exactRun _ _ => exact initial _ _
  | ordered _ r _ _ => exact r

theorem extend (a : Paired read dirty f g u v) (sz : g.size = n)
    (l : Links n read dirty) : Paired read dirty (l.add f) (l.add g) u v := by
  have small := a.inputs.size.trans sz
  cases a with
  | exactRun s h =>
    exact .exactRun (s.append l.more (l.size _) (l.size _) (l.row small) (l.row sz) l.inside) h
  | ordered s r x y =>
    exact .ordered (s.append l.more (l.size _) (l.size _) (l.row small) (l.row sz)
        l.inside l.outside) r (by rw [l.size]; exact x) (by rw [l.size]; exact y)

private theorem merged {x y : Cap} (hx : Normal x) (hy : Normal y) : Normal (meet x y) := by
  cases x <;> cases y
  · exact hx
  · exact hy
  · exact hx
  intro z e
  cases e
  exact normal_meet _ _

def tighten (u d : Nat → Cap) (i : Nat) := meet (u i) (d i)

theorem require (a : Paired read dirty f g u v)
    (d : Nat → Cap) (h : Supported read d) (norm : ∀ i, Normal (d i)) :
    Paired read dirty f g (tighten u d) (tighten v d) := by
  cases a with
  | exactRun s old => exact .exactRun s (old.require h)
  | ordered s r x y =>
    exact .ordered s (r.require d) (fun i hi => merged (x i hi) (norm i))
      (fun i hi => merged (y i hi) (norm i))

theorem sweep (a : Paired read dirty f g u v) (ok : Bounded g) :
    Paired read dirty f g (solve f u).read (solve g v).read := by
  cases a with
  | exactRun s h =>
    obtain ⟨eq, supported⟩ := s.solve_eq ok h
    rw [eq]
    exact .exactRun s supported
  | ordered s r x y =>
    exact .ordered s (s.wave ok r x y)
      (fun i _ => (Delta.solved (s.bounded ok) x).normal i)
      (fun i _ => (Delta.solved ok y).normal i)

end Paired

/-- A finite, data-dependent client. The output type is unrestricted.
All choices, including an early failure, can be recorded in it. -/
inductive Program (n : Nat) (read dirty : Nat → Prop) (A : Type) where
  | finish (out : A)
  | inputs (i : Nat) (allowed : read i) (branch : List Nat → Program n read dirty A)
  | cap (i : Nat) (allowed : ¬dirty i) (branch : Cap → Program n read dirty A)
  | append (links : Links n read dirty) (rest : Program n read dirty A)
  | require (d : Nat → Cap) (supported : Supported read d)
      (norm : ∀ i, Normal (d i)) (rest : Program n read dirty A)
  | sweep (rest : Program n read dirty A)

namespace Program

variable {A : Type}

def run : Program n read dirty A → Graph → (Nat → Cap) → A × (Nat → Cap)
  | .finish a, g, u => (a, (solve g u).read)
  | .inputs i _ branch, g, u => run (branch (next g i)) g u
  | .cap i _ branch, g, u => run (branch (u i)) g u
  | .append l p, g, u => run p (l.add g) u
  | .require d _ _ p, g, u => run p g (Paired.tighten u d)
  | .sweep p, g, u => run p g (solve g u).read

theorem same (p : Program n read dirty A) (sz : g.size = n)
    (ok : Bounded g) (a : Paired read dirty f g u v) :
    (p.run f u).1 = (p.run g v).1 ∧ Related dirty (p.run f u).2 (p.run g v).2 := by
  induction p generalizing f g u v with
  | finish => exact ⟨rfl,(a.sweep ok).caps⟩
  | inputs i h _ ih =>
    simp only [run,a.inputs.inputs i h]
    exact ih _ sz ok a
  | cap i h _ ih =>
    simp only [run,a.caps.mask i h]
    exact ih _ sz ok a
  | append l _ ih =>
    exact ih ((l.size g).trans sz) (l.valid sz ok) (a.extend sz l)
  | require d h norm _ ih =>
    exact ih sz ok (a.require d h norm)
  | sweep _ ih =>
    exact ih sz ok (a.sweep ok)

/-- A single successful run validates both checks. Read off the
chosen lower bounds and any further tests from the answer. -/
def passes (n : Nat) (lo : A → Nat → Lower) (test : A → Prop)
    (out : A × (Nat → Cap)) :=
  test out.1 ∧ ∀ i, i < n → Accepts (out.2 i) (lo out.1 i)

theorem single (p : Program n read dirty A) (sz : g.size = n)
    (ok : Bounded g) (a : Paired read dirty f g u v) (lo : A → Nat → Lower) (test : A → Prop) :
    (passes n lo test (p.run f u) ∧ passes n lo test (p.run g v)) ↔
      passes n lo test (p.run g v) := by
  obtain ⟨eq, cap⟩ := p.same sz ok a
  refine ⟨And.right, fun h => ⟨?_,h⟩⟩
  unfold passes
  rw [eq]
  exact ⟨h.1, fun i hi => accepts (cap.relax i) (h.2 i hi)⟩

/-- If one only checks that the ordered *lower* observations are
unaffected, a cap-based choice can reject the open cut even though
the continuation succeeds. No supplier list needs to be read. -/
theorem cap_matters :
    let f : Graph := #[[], []]
    let g : Graph := #[[1], []]
    let seed : Nat → Cap := fun i => if i = 0 then some Lower.empty else none
    let p : Program 2 (fun _ => False) (fun _ => False) Bool :=
      .sweep (.cap 1 (fun h => h) fun c => .finish c.isSome)
    (p.run f seed).1 = false ∧ (p.run g seed).1 = true := by
  decide +kernel

/-- Conversely all caps can agree and yet an ordered lower
observation can change. Reordering even preserves the edge set. -/
theorem order_matters :
    let f : Graph := #[[1,2], [], []]
    let g : Graph := #[[2,1], [], []]
    let seed : Nat → Cap := fun _ => none
    let p : Program 3 (fun _ => True) (fun _ => True) Nat :=
      .inputs 0 trivial fun row => .finish (row.headD 0)
    (solve f seed).table = (solve g seed).table ∧
      (p.run f seed).1 = 1 ∧ (p.run g seed).1 = 2 := by
  decide +kernel

end Program

end Yulang.UnifiedInference.SccProjection.Upper.CutObservers
