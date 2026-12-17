import Yulang.GuardActivation

/-!
Handler arguments belong to the reinstated delimiter. A later resumption
can write them even if the *present* interrupted body has no overlap.
Consequently this theorem takes arbitrary reader states, with no premise
about past or future writes. Sharing the immutable snapshot has the same
observations as a private lexical store.
-/
namespace Yulang.GuardActivation

open Fresh Fresh.ScriptHandler ResumerRegisters
variable {α β : Type}

def install (a : Layer α) : Option (Snapshot α) :=
  if a.span.size = 0 then none else some (Snapshot.take a.span a.store)

theorem install_exact (a : Layer α) (t : Trial α β) : Ready a (install a) t := by
  unfold install
  split
  · rename_i empty
    apply (omit_iff a t).mpr
    intro i inside
    simp [Span.owns, empty] at inside
    omega
  · simp [Ready, resume_cons, Snapshot.restore_take, show ∀ c : Cells α, resume [] c = c from fun _ => rfl]

/-- Arbitrary writes by other resumers, an arbitrary number of guard
failures and any final reader, including the normal return arm. -/
theorem installed (a : Layer α) (ts : List (Trial α β)) :
    retry (install a) ts = decideWith a ts :=
  retry_exact _ _ _ fun t _ => install_exact a t

theorem storage (a : Layer α) :
    ((install a).map fun s => s.data.size).getD 0 = a.span.size := by
  unfold install
  split <;> simp_all [-List.toArray_ofFn, Snapshot.take]

/-- Any choice of cells to keep and directly restore that is universally
correct must keep every parameter. This says nothing about compressed
representations or program analyses that rule out some future writes. -/
theorem necessary (w : Span) (keep : Nat → Bool)
    (correct : ∀ saved live : Cells Bool,
      ScriptFair.restore keep saved live = ScriptFair.restore w.owns saved live) :
    keep = w.owns := by
  funext i
  have same := congrFun (correct (fun _ => true) (fun _ => false)) i
  simpa [ScriptFair.restore] using same

/-- A current overlap test alone cannot justify omitting any nonempty
argument range. The witness needs just one subsequent read and no
current overlapping layer. -/
theorem immediate_miss (w : Span) (ls : List (Layer Bool)) (nonempty : 0 < w.size)
    (miss : touches w (freeze ls) = false) :
    let a : Layer Bool := ⟨w, fun _ => true⟩
    ∃ t : Trial Bool Bool, retry (protect false w (freeze ls) a.store) [t] ≠
        retry (install a) [t] := by
  intro a
  have inside : a.span.owns w.first = true := by
    simp [a, Span.owns, nonempty]
  obtain ⟨t, _, bad⟩ := omitted_observable a (fun _ => false) _ inside (by simp [a])
  exact ⟨t, by simpa [protect, miss, installed] using bad⟩

end Yulang.GuardActivation
