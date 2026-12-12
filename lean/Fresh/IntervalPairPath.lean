import Fresh.IntervalPairFrame

/-! Follow only the selected path. The trace includes the last
    observation, even when that node has no requested child. -/
namespace Fresh.Interval.Rigid.Pair
open Refine Small Indexed.Projection

def atPath (x : Input) : List Bool → Option Input
  | [] => some (head x)
  | b::bs => (branch x b).bind fun t => atPath t bs

def depth : Input → Nat
  | .arr a b => max (depth a) (depth b) + 1
  | .field _ a => depth a + 1
  | _ => 1

structure Reading where
  shape : Option Input
  log : List Request

variable {ds : Constraints} {v : Labels} {x : Input} {g : Graph} {cs : Constraints}

def inspect (c : Indexed.Closed ds) (v : Labels) (q : Request) : List Bool → Reading
  | [] => ⟨some (frame v (q.eval c)).shape,[q]⟩
  | b::bs =>
    match (frame v (q.eval c)).next b with
    | none => ⟨none,[q]⟩
    | some r =>
      let t := inspect c v r bs
      ⟨t.shape,q::t.log⟩

theorem depth_pick (v g n s) : depth (pick v g n s) ≤ n+1 := by
  induction n generalizing s with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [pick]
    split
    · simp [depth]
    · exact Nat.succ_le_succ (ih _)
    · exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _,ih _⟩)
    · simp [depth]

theorem depth_decode (v g i) : depth (decode v g i) ≤ heightLimit g + 1 := by
  rw [decode]
  split
  · exact depth_pick _ _ _ _
  · simp [depth]

private theorem pos (x) : 1 ≤ depth x := by cases x <;> simp [depth]

private theorem decrease {b y} (m : branch x b = some y) : depth y < depth x := by
  cases x <;> cases b <;> simp [branch] at m
  all_goals subst y; simp [depth] <;> omega

theorem inspect_correct {c : Indexed.Closed ds} {q : Request}
    (ok : Built v (graph ds) (q.eval c) x) (path) :
    (inspect c v q path).shape = atPath x path ∧
    (inspect c v q path).log.length ≤ min (path.length+1) (depth x) := by
  induction path generalizing q x with
  | nil =>
    exact ⟨congrArg some (frame_correct c ok).1,Nat.le_min.mpr ⟨Nat.le_refl _,pos _⟩⟩
  | cons b bs ih =>
    have h := (frame_correct c ok).2 b
    rw [inspect,atPath]
    cases next : (frame v (q.eval c)).next b <;> cases sub : branch x b <;>
      simp only [next,sub,Option.bind_none,Option.bind_some,List.length_cons,List.length_nil] at h ⊢
    · exact ⟨trivial,Nat.le_min.mpr ⟨by omega,pos _⟩⟩
    · obtain ⟨eq,len⟩ := ih h
      have lt := decrease sub
      exact ⟨eq,by omega⟩

theorem path_exact (ok : prepare v cs = some g) (c : Indexed.Closed g.edges) (i path) :
    (inspect c v (seed (.hole i)) path).shape =
      atPath ((result v cs).witness i) path := by
  rw [← witness_eq ok]
  exact (inspect_correct (c := c) (q := seed (.hole i))
    (by rw [root_eq]; exact root_built ok i) path).1

end Fresh.Interval.Rigid.Pair
