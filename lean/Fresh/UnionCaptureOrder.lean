import Fresh.UnionSchedule

/-! §2.1 for a resolved module. A stage seeds the worklist with the
    references in its right hand side. Completed searches are shared
    by all later stages, including recursive components. -/
namespace Fresh.Interval.UnionFlow.Capture

/-- Reuse the declaration scheduler's graph. Its per-body targets
    supply the seeds even before starting the first traversal. -/
class Calls (α : Type) where
  deps : α → Scc.Program
  targets : α → Nat → List Nat

instance : Calls Module where
  deps := Module.deps
  targets m i := (m.defs i).body.targets

variable {α : Type} [Calls α]

/- A path has to use at least one dependency edge. This includes
   self-reads through an arbitrary number of recursive calls. -/
def Ready (m : α) (i : Nat) (pending : List Nat) :=
  ∀ j ∈ (Calls.targets m i), ∀ k ∈ pending, ¬ Components.Path (Calls.deps m).graph j k

def Ordered (m : α) : List Nat → Prop
  | [] => True
  | i :: is => i ∉ is ∧ Ready m i (i::is) ∧ Ordered m is

def sweep (m : α) (seen : List Nat) : List Nat → Bool × Nat
  | [] => (true,0)
  | i :: is =>
    let scan := walk (Calls.deps m).graph seen (Calls.targets m i)
    let ok := decide (i ∉ is) && (i::is).all (fun k => decide (k ∉ scan.seen))
    let rest := sweep m scan.seen is
    (ok && rest.1,scan.pops + rest.2)

def check (m : α) (jobs : List Nat) := (sweep m [] jobs).1

def Clear (seen pending : List Nat) := ∀ k ∈ pending, k ∉ seen

theorem sweep_exact (m : α) (seen jobs : List Nat)
    (closed : Closed (Calls.deps m).graph seen) (clear : Clear seen jobs) :
    (sweep m seen jobs).1 = true ↔ Ordered m jobs := by
  induction jobs generalizing seen with
  | nil => simp [sweep,Ordered]
  | cons i is ih =>
    let g := (Calls.deps m).graph
    let seeds := (Calls.targets m i)
    let scan := walk g seen seeds
    obtain ⟨_,base,cl⟩ := finish g seen seeds (fun a h b e => .inl (closed a h b e))
    have atStage : Clear scan.seen (i::is) ↔ Ready m i (i::is) := by
      constructor
      · intro good j mem k later p
        apply good k later
        clear later
        induction p with
        | refl => exact base mem
        | next _ e hyp => exact cl _ hyp _ e
      · intro good k later hit
        have found : k ∈ seen ∨ k ∈ reach g seeds := by
          apply least (p := fun j => j ∈ seen ∨ j ∈ reach g seeds) _ seen seeds
            (fun _ h => .inl h) (fun j h => .inr ((path ..).mpr ⟨j,h,.refl⟩)) k hit
          intro a b e reached
          rcases reached with old | new
          · exact .inl (closed a old b e)
          obtain ⟨j,mem,p⟩ := (path ..).mp new
          exact .inr ((path ..).mpr ⟨j,mem,.next p e⟩)
        rcases found with old | new
        · exact clear k later old
        obtain ⟨j,mem,p⟩ := (path ..).mp new
        exact good j mem k later p
    simp only [sweep,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Ordered,and_assoc]
    refine and_congr_right' ?_
    constructor
    · rintro ⟨h,rest⟩
      exact ⟨atStage.mp h,(ih _ cl (fun k mem => h k (.tail _ mem))).mp rest⟩
    · rintro ⟨h,rest⟩
      have good := atStage.mpr h
      exact ⟨good,(ih _ cl (fun k mem => good k (.tail _ mem))).mpr rest⟩

theorem checked (m : α) (is) : check m is = true ↔ Ordered m is :=
  sweep_exact m [] is (by simp [Closed]) (by simp [Clear])

def roots (m : α) (jobs : List Nat) :=
  (jobs.map fun i => (Calls.targets m i).length).sum

theorem budget (m : α) (seen jobs : List Nat) :
    (sweep m seen jobs).2 ≤ roots m jobs + (remaining (Calls.deps m).graph seen).length := by
  induction jobs generalizing seen with
  | nil => simp [sweep]
  | cons i is ih =>
    have h := amortized (Calls.deps m).graph seen (Calls.targets m i)
    have t := ih (walk (Calls.deps m).graph seen (Calls.targets m i)).seen
    simp only [sweep,roots,List.map_cons,List.sum_cons] at t ⊢
    omega

theorem cost (m : α) (jobs) : (sweep m [] jobs).2 ≤ roots m jobs + (Calls.deps m).calls.length := by
  refine Nat.le_trans (budget m [] jobs) (Nat.add_le_add_left ?_ _)
  exact Nat.le_trans (List.length_filter_le ..) (by simp [Scc.Program.graph])

end Fresh.Interval.UnionFlow.Capture
