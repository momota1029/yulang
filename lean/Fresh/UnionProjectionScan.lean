import Fresh.UnionProjection

/-! Instantiating a consumer traverses a finite list of projections.
    One cell reads one actual parameter and writes at most one result. -/
namespace Fresh.Interval.UnionFlow.Projection
open Fresh.Mono (Index)
open Fresh.Mono.Index (height)

variable {α M U : Type}

structure Report (M : Type) where
  masks : Option (Index M)
  visits : Nat
  probes : Nat

def Cell.budget (c : Cell M U) := c.dest.elim 0 fun j => 2 * height j

namespace Storage
variable (s : Storage α M U)

def update (c : Cell M U) (xs : Nat → M) (out : Index M) : Index M × Nat :=
  match c.dest with
  | none => (out,0)
  | some j =>
    let old := out.readMetered j
    let write := out.writeMetered j (s.add (s.gives c xs) (old.1.getD s.empty))
    (write.1,old.2 + write.2)

theorem meter (c : Cell M U) (xs out) :
    (s.update c xs out).1 = s.insert c xs out ∧ (s.update c xs out).2 ≤ c.budget := by
  unfold update insert Cell.budget
  cases c.dest with
  | none => exact ⟨rfl,Nat.le_refl _⟩
  | some j =>
    simp only [Index.writeMetered_eq,Index.readMetered_fst,mask,Option.elim_some]
    have h := out.readCost_le j
    unfold Index.readCost at h
    exact ⟨trivial, by omega⟩

def scan (xs : Nat → M) (out : Index M) : List (Cell M U) → Report M
  | [] => ⟨some out,0,0⟩
  | c :: cs =>
    if s.check c xs then
      let step := s.update c xs out
      let next := scan xs step.1 cs
      ⟨next.masks,1 + next.visits,step.2 + next.probes⟩
    else ⟨none,1,0⟩

def Below (xs : Nat → M) (cs : List (Cell M U)) (r : Env α) := ∀ c ∈ cs, s.Accepts c xs r

theorem scan_exact (xs cs out r) :
    (∃ t, (s.scan xs out cs).masks = some t ∧ s.Contains t r) ↔
      s.Below xs cs r ∧ s.Contains out r := by
  induction cs generalizing out with
  | nil => simp [scan,Below]
  | cons c cs ih =>
    have eq : s.Below xs (c::cs) r ∧ s.Contains out r ↔
        s.check c xs = true ∧ (s.Below xs cs r ∧ s.Contains (s.insert c xs out) r) := by
      rw [and_left_comm (a := s.check c xs = true),s.step]
      simp only [Below,List.forall_mem_cons,and_assoc,and_left_comm]
    rw [eq,scan]
    split
    next ok => simp only [ok,true_and,ih,(s.meter c xs out).1]
    next bad => simp [bad]

theorem scan_bound (xs cs out) :
    let run := s.scan xs out cs
    run.visits ≤ cs.length ∧ run.probes ≤ (cs.map Cell.budget).sum := by
  induction cs generalizing out with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    simp only [scan,List.length_cons,List.map_cons,List.sum_cons]
    split
    · have h := ih (s.update c xs out).1
      exact ⟨by simpa only [Nat.add_comm 1] using Nat.succ_le_succ h.1,
        Nat.add_le_add (s.meter c xs out).2 h.2⟩
    exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _⟩

def instantiate (xs : Nat → M) (cs : List (Cell M U)) := s.scan xs .empty cs

theorem principal (xs cs r) :
    (∃ t, (s.instantiate xs cs).masks = some t ∧ s.Contains t r) ↔ s.Below xs cs r := by
  rw [instantiate,s.scan_exact]
  simp [Contains,Sub,mask,ty,s.empty_eq]

end Storage
end Fresh.Interval.UnionFlow.Projection
