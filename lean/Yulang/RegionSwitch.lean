import Yulang.RegionReplay

/-!
# One-way change of membership store

First use a set when few vertices may be reached. A large batch of
roots can start directly in an array. Later conversion copies only
the discovered keys. Both paths implement exactly the same stack,
including duplicate pops and the order of discovery.
-/
namespace Yulang.UnifiedInference.SccProjection.Region.Switch

inductive Store where
  | sparse (keys : Seen)
  | dense (table : Array Bool)

/-- Number of slots per root or discovered vertex that can pay for
initializing the array. Correctness does not depend on the workload. -/
def ratio := 64

def reserve (g : Graph) (s : Seen) (count : Nat) : Store :=
  if g.size / ratio < count then .dense (Replay.bits g.size s.toList) else .sparse s

def start (g : Graph) (roots : List Nat) := reserve g ∅ roots.length

def hit (i : Nat) : Store → Bool
  | .sparse s => s.contains i
  | .dense t => t[i]?.getD false

def insert (g : Graph) (i : Nat) : Store → Store
  | .sparse s => let r := s.insert i; reserve g r r.size
  | .dense t => .dense (t.setIfInBounds i true)

def Tracks (g : Graph) (t : Store) (s : Seen) : Prop :=
  (∀ i ∈ s, i < g.size) ∧ match t with
  | .sparse keys => keys = s
  | .dense a => Replay.Marks g a s

variable {g : Graph} {s : Seen} {t : Store} {i n : Nat}

theorem reserve_tracks (small : ∀ i ∈ s, i < g.size) (count : Nat) :
    Tracks g (reserve g s count) s := by
  refine ⟨small, ?_⟩
  unfold reserve
  by_cases gap : g.size / ratio < count
  · rw [ite_eq_left gap]
    have h : Starts g s.toList := fun j hj => small j (Std.HashSet.mem_toList.mp hj)
    exact ⟨by simp [Replay.bits,(Sweep.mark_spec ..).1],
      fun j => (Replay.bits_iff h j).trans Std.HashSet.mem_toList⟩
  · rw [ite_eq_right gap]

theorem start_tracks (g : Graph) (roots : List Nat) : Tracks g (start g roots) ∅ :=
  reserve_tracks (by simp) _

theorem Tracks.lookup (ok : Tracks g t s) (k : Nat) : hit k t ↔ k ∈ s := by
  cases t with
  | sparse keys => have h : keys = s := ok.2; simp [hit,h]
  | dense a => exact ok.2.2 k

theorem Tracks.add (ok : Tracks g t s) (lt : i < g.size) :
    Tracks g (insert g i t) (s.insert i) := by
  have small : ∀ k ∈ s.insert i, k < g.size := by
    intro k m
    rcases Std.HashSet.mem_insert.mp m with e|m
    · have h : k = i := by first | exact eq_of_beq e | exact (eq_of_beq e).symm
      exact h ▸ lt
    · exact ok.1 k m
  cases t with
  | sparse keys =>
    have h : keys = s := ok.2
    subst keys
    exact reserve_tracks small _
  | dense a => exact ⟨small,Replay.set ok.2 lt⟩

/-- Additional writes to initialize and populate the destination table. -/
def paid (g : Graph) : Store → Store → Nat
  | .sparse keys, .dense _ => g.size + keys.size + 1
  | _, _ => 0

def initial (g : Graph) (roots : List Nat) :=
  match start g roots with
  | .sparse _ => 0
  | .dense _ => g.size

inductive Loop (g : Graph) : Store → List Nat → List Nat → Nat → List Nat → Nat → Prop
  | empty {t : Store} {out : List Nat} : Loop g t [] out 0 out.reverse 0
  | skip {t : Store} {out todo : List Nat} {i n c : Nat} {xs : List Nat} :
      hit i t → Loop g t todo out n xs c → Loop g t (i :: todo) out (n+1) xs c
  | push {t : Store} {out todo : List Nat} {i n c : Nat} {xs : List Nat} :
      ¬ hit i t → Loop g (insert g i t) ((next g i).reverse ++ todo) (i :: out) n xs c →
      Loop g t (i :: todo) out (n+1) xs (paid g t (insert g i t) + c)

variable {todo out roots xs : List Nat} {c : Nat}

private theorem more (valid : Bounded g) (hs : Starts g (i :: todo)) :
    Starts g ((next g i).reverse ++ todo) := by
  intro k m
  rcases List.mem_append.mp m with edge|old
  · exact valid (List.mem_reverse.mp edge)
  · exact hs k (.tail _ old)

theorem Loop.model (valid : Bounded g) (hs : Starts g todo) (ok : Tracks g t s)
    (e : Loop g t todo out n xs c) : Stack g s todo out n xs := by
  induction e generalizing s with
  | empty => exact .empty
  | skip h _ ih => exact .skip ((ok.lookup _).mp h) (ih (fun k m => hs k (.tail _ m)) ok)
  | push h _ ih =>
    exact .push (mt (ok.lookup _).mpr h)
      (ih (more valid hs) (ok.add (hs _ (.head _))))

theorem realize (valid : Bounded g) (hs : Starts g todo) (ok : Tracks g t s)
    (e : Stack g s todo out n xs) : ∃ c, Loop g t todo out n xs c := by
  induction e generalizing t with
  | empty => exact ⟨_,.empty⟩
  | skip h _ ih =>
    obtain ⟨_,a⟩ := ih (fun k m => hs k (.tail _ m)) ok
    exact ⟨_,.skip ((ok.lookup _).mpr h) a⟩
  | push h _ ih =>
    obtain ⟨_,a⟩ := ih (more valid hs) (ok.add (hs _ (.head _)))
    exact ⟨_,.push (mt (ok.lookup _).mp h) a⟩

theorem loop_iff (valid : Bounded g) (hs : Starts g roots) :
    (∃ c, Loop g (start g roots) roots.reverse [] n xs c) ↔
      n = charges g roots ∧ xs = explore g roots := by
  have h : Starts g roots.reverse := fun i m => hs i (List.mem_reverse.mp m)
  rw [← stack_iff valid hs]
  exact ⟨fun ⟨_,e⟩ => e.model valid h (start_tracks ..), realize valid h (start_tracks ..)⟩

theorem check_iff (valid : Bounded g) (hs : Starts g roots) :
    Replay.check g roots n xs ↔ ∃ c, Loop g (start g roots) roots.reverse [] n xs c := by
  rw [Replay.check_iff valid hs,stack_iff valid hs,loop_iff valid hs]

private def budget (n : Nat) : Store → Nat
  | .sparse s => (ratio + 1) * (s.size + n)
  | .dense _ => 0

private theorem pay (t : Store) (fresh : ¬ hit i t) :
    paid g t (insert g i t) + budget n (insert g i t) ≤ budget (n+1) t := by
  cases t with
  | dense => exact Nat.le_refl 0
  | sparse s =>
    have a : i ∉ s := by simpa [hit] using fresh
    have b : (s.insert i).size = s.size + 1 := by simp [Std.HashSet.size_insert,a]
    simp only [insert,reserve,b,ratio]
    split
    · simp only [paid,budget,ratio]
      omega
    · simp only [paid,budget,ratio,b]
      omega

private theorem Loop.cost (h : Loop g t todo out n xs c) : c ≤ budget n t := by
  induction h with
  | empty => exact Nat.zero_le _
  | @skip t _ _ _ _ _ _ _ _ ih =>
    cases t <;> simp only [budget,ratio] at * <;> omega
  | push fresh _ ih =>
    exact Nat.le_trans (Nat.add_le_add_left ih _) (pay _ fresh)

/-- A short walk in a huge graph need not pay for an array of the
entire graph. Count initialization and copy, not just stack operations. -/
theorem writes (e : Loop g (start g roots) roots.reverse [] n xs c) :
    initial g roots + c ≤ (ratio + 1) * (roots.length + n) := by
  have h := e.cost
  by_cases a : g.size / ratio < roots.length
  · simp [initial,start,reserve,a,budget] at h ⊢
    unfold ratio at *
    omega
  · simp [initial,start,reserve,a,budget] at h ⊢
    unfold ratio at *
    omega

private def Before (g : Graph) : Store → Prop
  | .sparse keys => keys.size ≤ g.size / ratio
  | .dense _ => True

private def total (g : Graph) (extra : Nat) : Store → Nat
  | .sparse keys =>
    if g.size / ratio < keys.size + extra then g.size + g.size / ratio + 1 else 0
  | .dense _ => 0

private theorem next_store (ok : Before g t) (fresh : ¬ hit i t) (extra : Nat) :
    Before g (insert g i t) ∧
    paid g t (insert g i t) + total g extra (insert g i t) = total g (extra + 1) t := by
  cases t with
  | dense => exact ⟨trivial,rfl⟩
  | sparse s =>
    have a : i ∉ s := by simpa [hit] using fresh
    have b : (s.insert i).size = s.size + 1 := by simp [Std.HashSet.size_insert,a]
    change s.size ≤ g.size / ratio at ok
    simp only [insert,reserve,b]
    split <;> simp only [Before,paid,total,b] <;> try split
    all_goals (try simp only [true_and]) <;> (repeat split) <;> omega

private theorem Loop.exact (ok : Before g t) (h : Loop g t todo out n xs c) :
    out.length ≤ xs.length ∧ c = total g (xs.length - out.length) t := by
  induction h with
  | @empty t out =>
    cases t with
    | sparse keys => simp [Before] at ok; simp [total,Nat.not_lt.mpr ok]
    | dense => simp [total]
  | skip _ _ ih => exact ih ok
  | @push t out todo i n c xs fresh _ ih =>
    obtain ⟨small,e⟩ := next_store ok fresh (xs.length - (i :: out).length)
    obtain ⟨bound,cost⟩ := ih small
    have rem : xs.length - out.length = xs.length - (i :: out).length + 1 := by
      simp only [List.length_cons] at bound ⊢
      omega
    exact ⟨Nat.le_trans (by simp) bound, by rw [rem,cost,e]⟩

/-- Exact amount of initialization and copying, observable in a replay. -/
def allocation (size batch visits : Nat) : Nat :=
  if size / ratio < batch then size
  else if size / ratio < visits then size + size / ratio + 1 else 0

theorem allocation_eq (e : Loop g (start g roots) roots.reverse [] n xs c) :
    initial g roots + c = allocation g.size roots.length xs.length := by
  have ok : Before g (start g roots) := by
    unfold start reserve
    split <;> simp [Before]
  rw [(e.exact ok).2]
  by_cases a : g.size / ratio < roots.length <;>
    simp [initial,start,reserve,a,allocation,total]

end Yulang.UnifiedInference.SccProjection.Region.Switch
