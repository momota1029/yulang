import Yulang.DemandPlan

/-!
# Distributing an independently instantiated binding

The supplier must admit *some* typing even on a path with no uses.
Carry this obligation through one child of a conjunction, through both
alternatives of a disjunction, and through the chosen witness. Other
children need only justify the uses they actually see.
-/

namespace Yulang.Demand.Plan

variable {C : Type}

/-- Group the demands outside all alternatives before comparing them.
The accumulator avoids appending the entire left prefix at every joint. -/
def gather : Plan C → Trace C × Plan C → Trace C × Plan C
  | .done t, (u, r) => (t ++ u, r)
  | .joint p q, rest => p.gather (q.gather rest)
  | p, (u, r) => (u, .joint p r)

private def valid (E : Env C) (rest : Trace C × Plan C) :=
  Covers E rest.1 ∧ Holds E rest.2

private theorem gather_iff (E : Env C) (p : Plan C) (rest : Trace C × Plan C) :
    valid E (p.gather rest) ↔ Holds E p ∧ valid E rest := by
  induction p generalizing rest with
  | joint p q hp hq => rw [gather, hp, hq, joint_iff, and_assoc]
  | done t => simp only [valid, gather, done_iff, Covers, List.forall_mem_append, and_assoc]
  | _ => simp [valid, gather, and_left_comm]

def group (p : Plan C) : Plan C :=
  let (t, r) := p.gather ([], .done [])
  if (localDemands t).isEmpty then .joint r (.done t) else .joint (.done t) r

theorem group_iff (E : Env C) (p : Plan C) : Holds E p.group ↔ Holds E p := by
  have h := gather_iff E p ([], .done [])
  unfold group
  generalize p.gather ([], .done []) = rest at *
  cases rest
  dsimp only
  split <;> simpa [valid, Covers, and_comm] using h

def scatter (k : List C → Plan C) : Bool → Plan C → Plan C
  | _, .no => .no
  | required, .done t =>
    let ds := localDemands t
    if required || !ds.isEmpty then .joint (.done (outer t)) (k ds) else .done (outer t)
  | required, .joint p q => .joint (scatter k required p) (scatter k false q)
  | required, .fork f => .fork fun b => scatter k required (f b)
  | required, .need f => .need fun c => scatter k required (f c)

theorem scatter_iff (E : Env C) (R : C → Prop) (I : Prop) (k : List C → Plan C)
    (spec : ∀ ds, Holds E (k ds) ↔ I ∧ ∀ c ∈ ds, R c)
    (used : ∀ c, R c → I) (required : Bool) (p : Plan C) :
    Holds E (scatter k required p) ↔ (required = true → I) ∧ Holds (push R E) p := by
  induction p generalizing required with
  | no => simp [scatter]
  | done t =>
    simp only [scatter, done_iff, covers_push]
    cases eq : localDemands t with
    | nil => cases required <;> simp [spec, and_comm]
    | cons c ds =>
      have h := used c
      simp [spec]
      grind
  | joint p q hp hq => simp [scatter, hp, hq, and_assoc]
  | fork f ih => simp [scatter, ih, and_or_left]
  | need f ih => simp [scatter, ih, exists_and_left]

end Yulang.Demand.Plan
