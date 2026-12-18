import Yulang.DispatchKernel

/-! An output operation without a matching active clause reaches the
    host for every activation mask. The test ignores visibility and so
    may conservatively leave a hidden handler on the full search path. -/
namespace Yulang.DispatchKernel

open RequestCrossing (Frame Clause)
open ActivationMask (Local state advance)
open ClauseCursor (scan probe)

def absent (op : Nat) (f : Frame) : Prop :=
  match f.mode with
  | .active cs => ∀ c ∈ cs, c.1 ≠ op
  | _ => True

private theorem noClause (op owner : Nat) (cs : List Clause) (i : Nat)
    (h : ∀ c ∈ cs, c.1 ≠ op) : scan op owner i cs = none := by
  induction cs generalizing i with
  | nil => rfl
  | cons c cs ih =>
    obtain ⟨key, pc⟩ := c
    have ne : key ≠ op := h _ (List.mem_cons_self ..)
    simp [scan, ne, ih _ (fun c mem => h c (List.mem_cons_of_mem _ mem))]

theorem seek_absent (op : Nat) (x : Local) (seen : Nat) (fs : List Frame)
    (h : ∀ f ∈ fs, absent op f) : (seek op 0 x seen fs).choice = none := by
  induction fs generalizing x seen with
  | nil => rfl
  | cons f fs ih =>
    have a := h f (List.mem_cons_self ..)
    have miss : probe op 0 (state (advance op x f)) f = none := by
      cases m : f.mode with
      | active cs =>
        simp only [absent, m] at a
        simp [probe, m, noClause op f.owner cs 0 a]
      | shallow => simp [probe, m]
      | idle => simp [probe, m]
    simp only [seek, miss]
    exact ih _ _ (fun g mem => h g (List.mem_cons_of_mem _ mem))

end Yulang.DispatchKernel
