import Yulang.MethodBudget

/-!
# Termination of the graph part of resolution

`choose` is arbitrary, possibly partial about which sites it can
settle. Its only restriction is that an answer names a real vertex.
Each round sees the *same* input for all its lookups. An unsuccessful
round with sites left is a diagnostic, not a license to publish.

`terminates` needs neither a successful trace nor a guessed fuel
bound. The cost of deciding which method to use lies outside it.
-/
namespace Yulang.UnifiedInference.SccProjection.MethodWave

open Publication (Ready)
open Partition (Output Verified)
open Local (arcCount)

/-- The last argument is a site number. A caller can have several
distinct occurrences of the same method. -/
abbrev Choices := (g : Graph) → List Nat → Output → Nat → Option (Fin g.size)

def proposed (choose : Choices) (g : Graph) (p : List Nat) (out : Output) :=
  p.zipIdx.map fun (caller,k) => Site.mk caller ((choose g p out k).map Fin.val)

variable {g f : Graph} {choose : Choices} {p r : List Nat} {k m : Nat} {o u : Output}

@[simp] theorem same_sites (choose : Choices) (g : Graph) (p : List Nat) (o : Output) :
    pending (proposed choose g p o) = p := by
  simp [proposed,pending,Function.comp_def]

theorem proposed_legal (hp : ∀ i ∈ p, i < g.size) :
    legal g (proposed choose g p o) := by
  intro s hs
  obtain ⟨⟨x,j⟩,mem,rfl⟩ := List.mem_map.mp hs
  refine ⟨hp _ ?_,?_⟩
  · have found := List.mem_map_of_mem (f:=Prod.fst) mem
    simpa using found
  · intro y hy
    obtain ⟨z,_,rfl⟩ := Option.map_eq_some_iff.mp hy
    exact z.isLt

/-- In the final round either `r` is empty or every remaining
site is unresolved on the last observable graph. -/
inductive Ends (choose : Choices) : Graph → List Nat → Graph → List Nat → Output →
    Nat → Nat → Prop where
  | halt {g p n o} (run : Partition.Run g p n o)
      (stuck : ¬Progress (proposed choose g p o)) : Ends choose g p g p o 1 n
  | step {g p n o ss f r u k m}
      (run : Partition.Run g p n o)
      (sites : ss = proposed choose g p o) (hit : Progress ss)
      (tail : Ends choose (applyAll g ss) (remaining ss) f r u k m) :
      Ends choose g p f r u (k+1) (n+m)

theorem stops (choose : Choices) {g : Graph} {p : List Nat} (ok : Bounded g) (hp : ∀ i ∈ p, i < g.size) :
    ∃ f r u k m, Ends choose g p f r u k m := by
  obtain ⟨n,o,run⟩ := Partition.terminates ok p
  let ss := proposed choose g p o
  have site : pending ss = p := same_sites ..
  have valid : legal g ss := proposed_legal hp
  by_cases hit : Progress ss
  · have less : (remaining ss).length < p.length := by
      rw [← site]; exact progress_iff.mp hit
    have small : ∀ i ∈ remaining ss, i < (applyAll g ss).size :=
      fun i mem => by rw [size];exact hp _ (site ▸ remains mem)
    obtain ⟨_,_,_,_,_,nextRound⟩ := stops choose (bounded valid ok) small
    exact ⟨_,_,_,_,_,.step run rfl hit nextRound⟩
  · exact ⟨_,_,_,_,_,.halt run hit⟩
termination_by p.length

theorem Ends.valid (ok : Bounded g) (hp : ∀ i ∈ p, i < g.size)
    (ended : Ends choose g p f r u k m) :
    Rebuild g p f r k m ∧ Verified f r u ∧ ¬Progress (proposed choose f r u) := by
  induction ended with
  | halt run no => exact ⟨.stop run,(Partition.guarantee ok hp run).1,no⟩
  | @step g p n o ss f r u k m run proposedEq hit _ ih =>
    have ps : pending ss = p := by rw [proposedEq,same_sites]
    have legalNow : legal g ss := proposedEq.symm ▸ proposed_legal hp
    obtain ⟨follow,rest⟩ := ih (bounded legalNow ok)
      (fun _ mem => by rw [size];exact hp _ (ps ▸ remains mem))
    refine ⟨?_,rest⟩
    rw [← ps]
    exact .again (ps.symm ▸ run) legalNow hit follow

theorem terminates (choose : Choices) (ok : Bounded g) (hp : ∀ i ∈ p, i < g.size) :
    ∃ f r u k m, Ends choose g p f r u k m ∧ Verified f r u ∧
      ¬Progress (proposed choose f r u) ∧ Later g p f r ∧
      k ≤ p.length+1 ∧ m ≤ (p.length+1) * per g p := by
  obtain ⟨f,r,u,k,m,endRun⟩ := stops choose ok hp
  obtain ⟨h,checked,no⟩ := endRun.valid ok hp
  obtain ⟨later,_,_,limit,amount⟩ := total ok hp h
  exact ⟨_,_,_,_,_,endRun,checked,no,later,limit,Nat.le_trans amount
    (Nat.mul_le_mul_right _ limit)⟩

end Yulang.UnifiedInference.SccProjection.MethodWave
