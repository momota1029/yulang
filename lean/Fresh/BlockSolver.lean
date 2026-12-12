import Fresh.BlockBound
import Fresh.BlockCycle

/-!
Solve a resolved component. The concrete witness certifies the defining
block. Keep its original scheme for later uses at unrelated types.
-/
namespace Fresh.RecBlock
open Fresh.Refine

namespace Problem

def search (b : Problem) (quota : Option Nat) :=
  if BlockCycle.conflict b.members || BlockCycle.localConflict b then .rejected
  else findModel b.test (2 * b.capacity) b.slots quota

def solve (b : Problem) : Option Witness :=
  match b.search none with
  | .found xs => some (b.decode xs)
  | .rejected | .pending => none

theorem search_ok (b : Problem) (quota) :
    match b.search quota with
    | .found xs => b.Model xs
    | .rejected => ¬ b.Solvable
    | .pending => quota ≠ none := by
  have spec := findModel_ok (b.test_ok)
    (fun ⟨_,h⟩ => b.small_model (accepted h)) quota
  unfold search
  by_cases bad : (BlockCycle.conflict b.members || BlockCycle.localConflict b) = true
  · rw [ite_eq_left bad]
    intro sat
    have localOk := BlockCycle.no_local_conflict sat
    obtain ⟨σ,typed,_⟩ := sat
    rw [BlockCycle.no_conflict typed,localOk] at bad
    contradiction
  rw [ite_eq_right bad]
  cases h : findModel b.test (2 * b.capacity) b.slots quota with
  | found xs => rw [h] at spec; exact spec
  | pending => rw [h] at spec; exact spec
  | rejected =>
    rw [h] at spec
    intro sat
    obtain ⟨xs,hx,_⟩ := b.small_model sat
    exact spec ⟨xs,hx⟩

theorem solve_sound {b : Problem} {w} (ok : b.solve = some w) : b.Accepts w := by
  have h := b.search_ok none
  unfold solve at ok
  cases he : b.search none <;> rw [he] at h ok <;> try contradiction
  cases ok
  exact h

theorem solve_exact (b : Problem) : (∃ w, b.solve = some w) ↔ b.Solvable := by
  constructor
  · rintro ⟨w,ok⟩
    exact accepted (solve_sound ok)
  · intro sat
    have h := b.search_ok none
    unfold solve
    cases he : b.search none <;> rw [he] at h
    · exact ⟨_,rfl⟩
    · exact False.elim (h sat)
    · exact False.elim (h rfl)

theorem rejection (b : Problem) : b.solve = none ↔ ¬ b.Solvable := by
  rw [← b.solve_exact]
  cases b.solve <;> simp

end Problem

/-- No expected type or candidate list is needed at the definition. -/
def solveBlock (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) :=
  Problem.solve ⟨Δ,ms,ρ,[]⟩

theorem solve_checked {Δ ms ρ w} (h : solveBlock Δ ms ρ = some w) :
    (compile Δ ms).check ρ w = true := (Problem.solve_sound (b := ⟨Δ,ms,ρ,[]⟩) h).1

theorem solve_block_exact (Δ ms ρ) :
    (∃ w, solveBlock Δ ms ρ = some w) ↔ ∃ σ, Typed Δ ms ρ σ := by
  simp [solveBlock, Problem.solve_exact, Problem.Solvable, Meets]

def inferBlock (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) : Option Scheme :=
  (solveBlock Δ ms ρ).map fun _ => compile Δ ms

theorem infer_block_exact (Δ ms ρ s) :
    inferBlock Δ ms ρ = some s ↔ (∃ σ, Typed Δ ms ρ σ) ∧ s = compile Δ ms := by
  simp only [inferBlock, Option.map_eq_some_iff, ← solve_block_exact, ← exists_and_right]
  exact exists_congr fun _ => and_congr_right fun _ => eq_comm

/-- The solver's particular witness does not restrict the external types
    denoted by the exported scheme, even for arbitrary Ty goals. -/
theorem principal (Δ ms ρ gs) :
    (∃ s, inferBlock Δ ms ρ = some s ∧ s.Admits ρ gs) ↔
      (∃ σ, Typed Δ ms ρ σ) ∧ ∀ g ∈ gs, Offers Δ ms ρ g := by
  simp only [infer_block_exact, and_assoc, exists_and_left, exists_eq_left, let_exact,
    and_self_left]

/-- A concrete query for an exported member. Each call starts a new
    search over the whole component, keeping the outer assignment. -/
def solveUse (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) (q : Request) :
    Option Witness :=
  if q.1 ∈ ms.map Member.id then Problem.solve ⟨Δ,ms,ρ,[q]⟩ else none

def goal (q : Request) : Goal := (q.1,q.2.ty)

theorem use_checked {Δ ms ρ q w} (ok : solveUse Δ ms ρ q = some w) :
    (compile Δ ms).instantiate ρ (q.1,w) = some (w.types q.1).ty ∧
      Below (w.types q.1).ty q.2.ty := by
  unfold solveUse at ok
  split at ok
  · rename_i mem
    obtain ⟨check,wants⟩ := Problem.solve_sound ok
    have yes : (compile Δ ms).entries.any (fun b => b.id == q.1) = true := by
      simpa [compile, List.any_eq_true] using mem
    exact ⟨by rw [Scheme.instantiate, yes, show (compile Δ ms).check ρ w = true from check]; rfl,
      wants q (by simp)⟩
  · contradiction

theorem solve_use_exact (Δ ms ρ q) :
    (∃ w, solveUse Δ ms ρ q = some w) ↔ Offers Δ ms ρ (goal q) := by
  unfold solveUse
  by_cases mem : q.1 ∈ ms.map Member.id
  · simp [mem,Problem.solve_exact,Problem.Solvable,Meets,Offers,goal]
  · simp [mem,Offers,goal]

/-- Produce the very evidence consumed by Scheme.run, in caller order. -/
def solveUses (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) :
    List Request → Option (List Use)
  | [] => some []
  | q :: qs => do
    let w ← solveUse Δ ms ρ q
    return (q.1,w) :: (← solveUses Δ ms ρ qs)

def realize (Δ : List Symbolic) (ms : List Member) (ρ : Assignment) (qs : List Request) :
    Option (List Ty) := do
  let _ ← solveBlock Δ ms ρ
  let us ← solveUses Δ ms ρ qs
  return us.map (fun u => (u.2.types u.1).ty)

private theorem uses_checked {Δ ms ρ qs us} (ok : solveUses Δ ms ρ qs = some us) :
    us.map Prod.fst = qs.map Prod.fst ∧
    us.mapM ((compile Δ ms).instantiate ρ) = some (us.map (fun u => (u.2.types u.1).ty)) ∧
    Capture.Fits (us.map (fun u => (u.2.types u.1).ty)) (qs.map (fun q => q.2.ty)) := by
  induction qs generalizing us with
  | nil =>
    cases ok
    exact ⟨rfl,rfl,.nil⟩
  | cons q qs ih =>
    simp [solveUses, Option.bind_eq_some_iff] at ok
    obtain ⟨w,hw,us,hu,rfl⟩ := ok
    obtain ⟨eq,sub⟩ := use_checked hw
    obtain ⟨ids,inst,fits⟩ := ih hu
    exact ⟨by simp [ids],by simp [List.mapM_cons, eq, inst],.cons sub fits⟩

theorem replay {Δ ms ρ qs ts} (ok : realize Δ ms ρ qs = some ts) :
    ∃ rhs us, (compile Δ ms).run ρ rhs us = some ts ∧
      us.map Prod.fst = qs.map Prod.fst ∧ Capture.Fits ts (qs.map (fun q => q.2.ty)) := by
  simp [realize, Option.bind_eq_some_iff] at ok
  obtain ⟨⟨rhs,hr⟩,us,hu,rfl⟩ := ok
  obtain ⟨ids,inst,fits⟩ := uses_checked hu
  exact ⟨rhs,us,by simp [Scheme.run,solve_checked hr,inst],ids,fits⟩

private theorem uses_exist (Δ ms ρ qs) :
    (∃ us, solveUses Δ ms ρ qs = some us) ↔ ∀ q ∈ qs, Offers Δ ms ρ (goal q) := by
  induction qs with
  | nil => simp [solveUses]
  | cons q qs ih =>
    rw [List.forall_mem_cons, ← ih, ← solve_use_exact]
    constructor
    · rintro ⟨us,h⟩
      simp [solveUses,Option.bind_eq_some_iff] at h
      obtain ⟨w,hw,us,hu,_⟩ := h
      exact ⟨⟨w,hw⟩,us,hu⟩
    · rintro ⟨⟨w,hw⟩,us,hu⟩
      exact ⟨(q.1,w) :: us,by simp [solveUses,hw,hu]⟩

theorem realize_exact (Δ ms ρ qs) :
    (∃ ts, realize Δ ms ρ qs = some ts) ↔ (compile Δ ms).Admits ρ (qs.map goal) := by
  rw [let_exact, List.forall_mem_map, ← uses_exist, ← solve_block_exact]
  constructor
  · rintro ⟨ts,h⟩
    simp [realize,Option.bind_eq_some_iff] at h
    obtain ⟨⟨rhs,hr⟩,us,hu,_⟩ := h
    exact ⟨⟨rhs,hr⟩,us,hu⟩
  · rintro ⟨⟨rhs,hr⟩,us,hu⟩
    exact ⟨us.map (fun u => (u.2.types u.1).ty),by simp [realize,hr,hu]⟩

end Fresh.RecBlock
