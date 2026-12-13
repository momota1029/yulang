import Fresh.UnionProgramJudgment

/-! Initializers have a private calling convention. Check the argument
    at every original call and the order of transitive reads, before
    resolving any result heads or distributing any handlers. -/
namespace Fresh.Interval.UnionFlow
open Returns.Cells (dummy scalarCalls calls)
variable {n : Nat}

def Tail.Tree.Reads (jobs : List Nat) : Tail.Tree n → Prop
  | .leaf .. => True
  | .jump _ i a _ => if i ∈ jobs then dummy a = true else scalarCalls jobs a = true
  | .split _ t a b => scalarCalls jobs t = true ∧ a.Reads jobs ∧ b.Reads jobs

def Tail.Part.Reads (jobs : List Nat) : Tail.Part n → Prop
  | .scalar e => scalarCalls jobs e = true
  | .dispatch x => scalarCalls jobs x.code = true
  | .producer _ t _ => t.Reads jobs

theorem Tail.Tree.reads_iff (t : Tail.Tree n) (jobs fuel hs fs ks) :
    scalarCalls jobs (t.lower fuel hs fs ks) = true ↔ t.Reads jobs := by
  induction t with
  | leaf => simp [lower,scalarCalls,Reads]
  | jump _ i => by_cases h : i ∈ jobs <;> simp [lower,scalarCalls,Reads,h]
  | split => simp only [lower,scalarCalls,Reads,Bool.and_eq_true_iff, *,and_assoc]

theorem Tail.Part.reads_iff (t : Tail.Part n) (jobs fuel c fs) :
    scalarCalls jobs (t.lower fuel c fs) = true ↔ t.Reads jobs := by
  cases t <;> simp only [lower,Reads,Tail.Tree.reads_iff]

namespace Returns
open Tail (Choices)

def Heads.Raw.Reads (jobs : List Nat) : Heads.Raw → Prop
  | .scalar e | .abort _ e | .make _ _ _ (some e) => scalarCalls jobs e = true
  | .read _ | .make _ _ _ none => True
  | .bind a b => a.Reads jobs ∧ b.Reads jobs
  | .jump _ i e => if i ∈ jobs then dummy e = true else scalarCalls jobs e = true
  | .branch _ t a b => scalarCalls jobs t = true ∧ a.Reads jobs ∧ b.Reads jobs
  | .cases _ _ fs a => (∀ i ∈ fs.toList, i ∉ jobs) ∧ a.Reads jobs

private theorem Heads.adapt_reads (jobs h x out t) :
    calls jobs (adapt h x out t) = calls jobs t := by unfold adapt; split <;> rfl

theorem Heads.Raw.reads_iff (a : Heads.Raw) (jobs m h) :
    calls jobs (a.lower m h) = true ↔ a.Reads jobs := by
  induction a with
  | make _ _ _ e => cases e <;> simp [lower,calls,Reads]
  | jump _ i => by_cases ok : i ∈ jobs <;> simp [lower,calls,Reads,ok]
  | _ => simp only [lower,calls,Reads,adapt_reads,Bool.and_eq_true_iff,List.all_eq_true,
      decide_eq_true_eq, *,and_assoc]

def Body.Reads (jobs : List Nat) : Body n → Prop
  | .value a => a.Reads jobs
  | .tail t => t.Reads jobs

namespace Program
variable (p : Program n)

instance : Capture.Calls (Program n) where
  deps := Program.deps
  targets p i := (p.decl i).body.targets

def Available (jobs : List Nat) :=
  0 ∉ jobs ∧ Capture.Ordered p jobs ∧ ∀ i ∈ p.names, (p.decl i).body.Reads jobs

def Main (jobs k r) :=
  ∃ c, p.Selected c ∧ ∃ h, Heads.Least p.Rules h ∧ p.Available jobs ∧
    (∀ j ∈ jobs, ∃ l u, p.Offered c h j l .bool u) ∧ p.Offered c h 0 k .bool r

theorem ordered_iff (c h jobs) :
    Capture.Ordered ((p.lower c).lower h) jobs ↔ Capture.Ordered p jobs := by
  have ready (i xs) : Capture.Ready ((p.lower c).lower h) i xs ↔ Capture.Ready p i xs := by
    simp only [Capture.Ready,Capture.Calls.targets,Capture.Calls.deps,p.targets_eq,p.deps_eq]
  induction jobs with
  | nil => exact Iff.rfl
  | cons _ _ ih => simp only [Capture.Ordered,ready,ih]

theorem available_iff (c h jobs) :
    Cells.Available ((p.lower c).lower h) jobs ↔ p.Available jobs := by
  rw [Cells.Available,Available,p.ordered_iff]
  refine and_congr_right' (and_congr_right' (forall_congr' fun i => forall_congr' fun _ => ?_))
  simp only [Heads.Source.lower,lower]
  cases (p.decl i).body <;>
    simp only [Body.lower,Body.Reads,Heads.Raw.reads_iff,Heads.Raw.lower,calls,Tail.Part.reads_iff]

theorem main_iff (jobs k r) : p.Main jobs k r ↔
    ∃ c, p.Selected c ∧ Cells.Supports (p.lower c) jobs k r := by
  simp only [Main,Cells.Supports,p.rules_eq,p.available_iff]
  refine exists_congr fun c => and_congr_right' (exists_congr fun _ => and_congr_right fun h => ?_)
  simp only [p.offered_iff c h.1]

end Program
end Returns
end Fresh.Interval.UnionFlow
