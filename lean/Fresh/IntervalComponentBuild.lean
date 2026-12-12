import Fresh.IntervalComponentScheme

/-!
A recursive use compares the local arrow directly. Each other use
imports the projection of a previously solved component. The imported
scheme can see only its captured centers in the current assignment.
-/
namespace Fresh.Interval.Scc
open Named (eval)
open LetPoly (Formula Offers)

structure Frame where
  ids : List Nat
  table : Formula
  deriving Repr

abbrev Cache := List Frame

def fetch : Cache → Nat → Option Formula
  | [], _ => none
  | f :: rest, i => if i ∈ f.ids then some f.table else fetch rest i

namespace Program

def read (p : Program) (cache : Cache) (i : Nat) :=
  match fetch cache i with
  | some q => project p.captured (p.ty i) q
  | none => LetPoly.reject

def call (p : Program) (ids : List Nat) (cache : Cache) (c : Call) : Formula :=
  if c.target ∈ ids then .free [.le (p.ty c.target) c.ty]
  else demand (p.read cache c.target) c.ty

def build (p : Program) (ids : List Nat) (cache : Cache) : Formula :=
  let uses := p.calls.filter (fun c => decide (c.caller ∈ ids))
  (Formula.free (ids.flatMap p.bounds)).both (conjoin (uses.map (p.call ids cache)))

def frame (p : Program) (i : Nat) (cache : Cache) : Frame :=
  let ids := p.members i
  ⟨ids,LetPoly.save p.variance (p.build ids cache)⟩

/-- The contract holds at every depth large enough for this component. -/
def Exact (p : Program) (cache : Cache) (i : Nat) :=
  ∀ n, p.rank i < n → ∀ ρ t, Offers (p.read cache i) p.variance ρ t ↔ p.At n i ρ t

def Inputs (p : Program) (cache : Cache) (i : Nat) :=
  ∀ c ∈ p.calls, c.caller ∈ p.members i → c.target ∉ p.members i → p.Exact cache c.target

variable {p : Program} {i n : Nat} {cache : Cache}

theorem exact_instance (h : p.Exact cache i) (ρ t) :
    Offers (p.read cache i) p.variance ρ t ↔ p.Instance i ρ t := by
  constructor
  · intro o
    exact ⟨_,(h _ (Nat.lt_succ_self _) ρ t).mp o⟩
  · rintro ⟨k,ty⟩
    exact (h (p.rank i + k + 1) (by omega) ρ t).mpr (higher ty (by omega))

theorem call_exact (ok : p.Closed) (dec : i ∈ p.names) (inputs : p.Inputs cache i)
    (height : p.rank i ≤ n) {c} (mem : c ∈ p.calls) (src : c.caller ∈ p.members i) (σ) :
    (p.call (p.members i) cache c).Sat p.variance σ ↔ p.Accepts i (p.At n) σ c := by
  unfold call Accepts
  rw [← members_exact]
  by_cases inside : c.target ∈ p.members i
  · simp [inside,Formula.free_exact,Center.Satisfies,Center.Meaning]
  · have lt := Nat.lt_of_lt_of_le (earlier ok dec mem src inside) height
    simp only [inside,↓reduceIte,demand_exact,inputs c mem src inside n lt,
      false_and,false_or,not_false_eq_true,true_and]

theorem build_exact (ok : p.Closed) (dec : i ∈ p.names) (inputs : p.Inputs cache i)
    (height : p.rank i ≤ n) (σ) :
    (p.build (p.members i) cache).Sat p.variance σ ↔ p.Checks i (p.At n) σ := by
  simp only [build,Formula.both_exact,Formula.free_exact,Center.Satisfies,List.forall_mem_flatMap,
    conjoin_exact,List.forall_mem_map,List.forall_mem_filter,decide_eq_true_eq,Checks,← members_exact]
  apply and_congr_right
  intro _
  exact forall_congr' fun c => forall_congr' fun e => forall_congr' fun src =>
    call_exact ok dec inputs height e src σ

theorem frame_exact (ok : p.Closed) (inputs : p.Inputs cache i)
    {j} (mem : j ∈ p.members i) : p.Exact (p.frame i cache :: cache) j := by
  have dj := ((members_exact _ _ _).mp mem).1
  have eq := same_members mem
  have later : p.Inputs cache j := by unfold Inputs; rw [eq]; exact inputs
  rintro (_|n) height ρ t
  · exact False.elim (Nat.not_lt_zero _ height)
  simp only [read,fetch,frame,self dj,↓reduceIte,project_exact,LetPoly.save_exact,
    ← eq,build_exact ok dj later (Nat.le_of_lt_succ height),At,dj,true_and]

end Program
end Fresh.Interval.Scc
