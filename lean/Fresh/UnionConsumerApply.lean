import Fresh.UnionConsumerMask

/-! Instantiating a consumer traverses a finite list of projections.
    One cell reads one actual parameter and writes at most one result. -/
namespace Fresh.Interval.UnionFlow.Returns.Consumer
open Fresh.Mono (Index)
open Fresh.Mono.Index (height)

structure Report where
  masks : Option Masks
  visits : Nat
  probes : Nat

def Cell.update (c : Cell) (xs : Args) (out : Masks) : Masks × Nat :=
  match c.dest with
  | none => (out,0)
  | some j =>
    let old := out.readMetered j
    let write := out.writeMetered j ((old.1.getD blank).add (c.gives xs))
    (write.1,old.2 + write.2)

def Cell.budget (c : Cell) := c.dest.elim 0 fun j => 2 * height j

theorem Cell.meter (c : Cell) (xs out) :
    (c.update xs out).1 = c.add xs out ∧ (c.update xs out).2 ≤ c.budget := by
  unfold update add budget
  cases c.dest with
  | none => exact ⟨rfl,Nat.le_refl _⟩
  | some j =>
    simp only [Index.writeMetered_eq,Index.readMetered_fst,mask,Option.elim_some]
    have h := out.readCost_le j
    unfold Index.readCost at h
    exact ⟨trivial, by omega⟩

def scan (xs : Args) (out : Masks) : List Cell → Report
  | [] => ⟨some out,0,0⟩
  | c :: cs =>
    if c.check xs then
      let step := c.update xs out
      let next := scan xs step.1 cs
      ⟨next.masks,1 + next.visits,step.2 + next.probes⟩
    else ⟨none,1,0⟩

def Below (xs : Args) (cs : List Cell) (r : Row) := ∀ c ∈ cs, c.Accepts xs r

theorem scan_exact (xs cs out r) :
    (∃ t, (scan xs out cs).masks = some t ∧ Contains t r) ↔
      Below xs cs r ∧ Contains out r := by
  induction cs generalizing out with
  | nil => simp [scan,Below]
  | cons c cs ih =>
    have eq : Below xs (c::cs) r ∧ Contains out r ↔
        c.check xs = true ∧ (Below xs cs r ∧ Contains (c.add xs out) r) := by
      rw [and_left_comm (a := c.check xs = true),Cell.step]
      simp only [Below,List.forall_mem_cons,and_assoc,and_left_comm]
    rw [eq,scan]
    split
    next ok => simp only [ok,true_and,ih,(c.meter xs out).1]
    next bad => simp [bad]

theorem scan_bound (xs cs out) :
    let run := scan xs out cs
    run.visits ≤ cs.length ∧ run.probes ≤ (cs.map Cell.budget).sum := by
  induction cs generalizing out with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons c cs ih =>
    simp only [scan,List.length_cons,List.map_cons,List.sum_cons]
    split
    · have h := ih (c.update xs out).1
      exact ⟨by simpa only [Nat.add_comm 1] using Nat.succ_le_succ h.1,
        Nat.add_le_add (c.meter xs out).2 h.2⟩
    exact ⟨Nat.succ_le_succ (Nat.zero_le _),Nat.zero_le _⟩

def instantiate (xs : Args) (cs : List Cell) := scan xs .empty cs

theorem principal (xs cs r) :
    (∃ t, (instantiate xs cs).masks = some t ∧ Contains t r) ↔ Below xs cs r := by
  rw [instantiate,scan_exact]
  simp [Contains,Sub,mask,Bits.ty,blank]

end Fresh.Interval.UnionFlow.Returns.Consumer
