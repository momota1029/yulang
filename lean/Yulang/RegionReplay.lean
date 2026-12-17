import Yulang.SccRegion
import Yulang.SccSweep

/-!
# Replay the sparse stack without reducing hash operations

The checker consumes an exact pop count and uses a dense array of marks.
The implementation can retain the sparse set. Acceptance is equivalent
to its counter-free transition relation.
-/
namespace Yulang.UnifiedInference.SccProjection.Region.Replay

def run (g : Graph) : Nat → Array Bool → List Nat → List Nat → Option (List Nat)
  | 0, _, [], out => some out.reverse
  | 0, _, _ :: _, _ | _ + 1, _, [], _ => none
  | n+1, a, i :: todo, out =>
    if a[i]?.getD false then run g n a todo out
    else run g n (a.setIfInBounds i true) ((next g i).reverse ++ todo) (i :: out)

def Marks (g : Graph) (a : Array Bool) (s : Seen) :=
  a.size = g.size ∧ ∀ i, a[i]?.getD false ↔ i ∈ s

variable {g : Graph} {t : Array Bool} {s : Seen} {roots ys out : List Nat} {n : Nat}

theorem set {k : Nat} (h : Marks g t s) (lt : k < g.size) :
    Marks g (t.setIfInBounds k true) (s.insert k) := by
  refine ⟨by simp [h.1], ?_⟩
  intro i
  by_cases hit : i = k
  · subst i
    simp [h.1,lt]
  · simp [Ne.symm hit,h.2]

theorem run_iff (valid : Bounded g) (hs : Starts g roots) (h : Marks g t s) :
    run g n t roots out = some ys ↔ Stack g s roots out n ys := by
  induction n generalizing s t roots out with
  | zero =>
    cases roots with
    | nil =>
      constructor
      · intro ok
        cases Option.some.inj ok
        exact .empty
      · intro e; cases e; rfl
    | cons => constructor <;> intro e <;> cases e
  | succ n ih =>
    cases roots with
    | nil => constructor <;> intro e <;> cases e
    | cons i todo =>
      have small : Starts g todo := fun k m => hs k (.tail _ m)
      rw [run]
      by_cases hit : i ∈ s
      · rw [ite_eq_left ((h.2 i).mpr hit),ih small h]
        constructor
        · exact .skip hit
        · intro e
          cases e with
          | skip _ tail => exact tail
          | push fresh _ => exact (fresh hit).elim
      · have rest : Starts g ((next g i).reverse ++ todo) := by
          intro k m
          rcases List.mem_append.mp m with edge|old
          · exact valid (List.mem_reverse.mp edge)
          · exact small k old
        rw [ite_eq_right (mt (h.2 i).mp hit),ih rest (set h (hs i (.head _)))]
        constructor
        · exact .push hit
        · intro e
          cases e with
          | skip mem _ => exact (hit mem).elim
          | push _ tail => exact tail

def check (g : Graph) (roots : List Nat) (n : Nat) (ys : List Nat) :=
  decide (run g n (Array.replicate g.size false) roots.reverse [] = some ys)

theorem check_iff (valid : Bounded g) (hs : Starts g roots) :
    check g roots n ys ↔ Stack g ∅ roots.reverse [] n ys := by
  have start : Starts g roots.reverse := fun i m => hs i (List.mem_reverse.mp m)
  have empty : Marks g (Array.replicate g.size false) ∅ := by
    refine ⟨by simp, fun i => ?_⟩
    by_cases h : i < g.size <;> simp [h]
  rw [check,decide_eq_true_eq,run_iff valid start empty]

/-- Array equality for two possibly noncanonical enumerations.
A stray address cannot be hidden by an out-of-range update. -/
def bits (limit : Nat) (xs : List Nat) := Sweep.mark (Array.replicate limit false) xs true

def same (limit : Nat) (xs ys : List Nat) :=
  xs.all (fun i => decide (i < limit)) && ys.all (fun i => decide (i < limit)) &&
    decide (bits limit xs = bits limit ys)

theorem bits_iff {limit : Nat} {xs : List Nat} (h : ∀ i ∈ xs, i < limit) (k : Nat) :
    (bits limit xs)[k]?.getD false ↔ k ∈ xs := by
  rw [bits,(Sweep.mark_spec ..).2]
  by_cases lt : k < limit
  · by_cases m : k ∈ xs <;> simp [m,lt]
  · simp [lt,mt (h k) lt]

theorem same_iff {limit : Nat} {xs ys : List Nat} :
    same limit xs ys ↔ (∀ i ∈ xs, i < limit) ∧ ∀ k, k ∈ xs ↔ k ∈ ys := by
  simp only [same,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,b⟩,e⟩
    exact ⟨a, fun k => by rw [← bits_iff a,← bits_iff b,e]⟩
  · rintro ⟨a,h⟩
    have b : ∀ i ∈ ys, i < limit := fun i m => a i ((h i).mpr m)
    refine ⟨⟨a,b⟩,?_⟩
    apply Array.ext
    · simp [bits,(Sweep.mark_spec ..).1]
    intro i hi hj
    have e := (bits_iff a i).trans ((h i).trans (bits_iff b i).symm)
    simpa [hi,hj] using e

end Yulang.UnifiedInference.SccProjection.Region.Replay
