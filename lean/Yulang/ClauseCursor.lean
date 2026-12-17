import Yulang.RequestSearch

/-!
The abstract search numbers every clause and then drops a prefix. Dispatch
instead starts at a cursor in the original table. The cursor returned on a
hit is absolute, including after any number of failed payloads or guards.
A miss reads only the remaining entries, a hit only through the first match.
-/
namespace Yulang.ClauseCursor

open RequestCrossing (Clause Frame State)
open RequestSearch (Choice hit First Accepts)

/-- Read the operation and code address at the current position. -/
def scan (op owner : Nat) : Nat → List Clause → Option Choice
  | _, [] => none
  | i, (key, pc) :: cs =>
    if key == op then some (owner, i, pc) else scan op owner (i + 1) cs

def probe (op start : Nat) (s : State) (f : Frame) : Option Choice :=
  match f.mode with
  | .active clauses =>
    if s.hidden.contains f.owner then none
    else scan op f.owner start (clauses.drop start)
  | _ => none

theorem number_suffix (cs : List Clause) (i start : Nat) :
    (cs.zipIdx i).drop start = (cs.drop start).zipIdx (i + start) := by
  induction cs generalizing i start with
  | nil => simp
  | cons c cs ih =>
    cases start with
    | zero => simp
    | succ n =>
      simp only [List.zipIdx_cons, List.drop_succ_cons]
      rw [ih, show i + 1 + n = i + (n + 1) by omega]

theorem scan_eq (op owner i : Nat) (cs : List Clause) :
    scan op owner i cs =
      ((cs.zipIdx i).find? fun a => a.1.1 == op).map
        (fun ((_,pc), index) => (owner, index, pc)) := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨k,pc⟩ := c
    by_cases e : k = op <;> simp [scan, e, ih]

theorem probe_eq (op start : Nat) (s : State) (f : Frame) :
    probe op start s f = hit op start s f := by
  cases h : f.mode <;> simp [probe, hit, h, number_suffix, scan_eq]

theorem first (op start : Nat) (s : State) (f : Frame) (c : Choice) :
    probe op start s f = some c ↔ First op start s f c := by
  rw [probe_eq, RequestSearch.first_iff]

theorem miss (op start : Nat) (s : State) (f : Frame) :
    probe op start s f = none ↔ ¬Accepts op start s f := by
  rw [probe_eq, RequestSearch.miss_iff]

/-- Number of clause comparisons in the cursor loop. -/
def reads (op : Nat) : List Clause → Nat
  | [] => 0
  | (k,_) :: cs => if k == op then 1 else 1 + reads op cs

theorem reads_exact (op owner i : Nat) (cs : List Clause) :
    match scan op owner i cs with
    | none => reads op cs = cs.length
    | some (_,j,_) => i ≤ j ∧ j + 1 = i + reads op cs ∧ reads op cs ≤ cs.length := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨k,pc⟩ := c
    by_cases e : k = op
    · simp [scan, e, reads]
    · specialize ih (i + 1)
      simp [scan, e, reads]
      cases h : scan op owner (i + 1) cs <;> simp [h] at ih ⊢ <;> omega

theorem reads_le (op start : Nat) (cs : List Clause) :
    reads op (cs.drop start) ≤ cs.length - start := by
  have h := reads_exact op 0 start (cs.drop start)
  cases e : scan op 0 start (cs.drop start) <;> simp [e] at h <;> omega

/-- When a clause rejects the payload, searching again at `j+1`
cannot charge any entry twice. The bound applies just as well to a
resumed search that started at a nonzero offset. -/
theorem retry_budget {op owner start j pc : Nat} {cs : List Clause}
    (matchAt : scan op owner start (cs.drop start) = some (owner,j,pc)) :
    start ≤ j ∧ j < cs.length ∧
      reads op (cs.drop start) + (cs.length - (j + 1)) = cs.length - start := by
  have h := reads_exact op owner start (cs.drop start)
  simp [matchAt] at h
  omega

end Yulang.ClauseCursor
