import Yulang.SpineProjection

/-!
# Applying the arguments already stored in a local binding

A direct stage checks the original value port. Its only consumer is
this application. All other constraints on arguments and rows remain
in the retained relation. At the first retained callee the ordinary
continuation gets the exact unconsumed list, including site metadata.
-/
namespace Yulang.LocalPrefix

open SignedStructural SpineProjection

variable {ι : Type u} {κ : Type v} {Arg : Type w} {k d : Nat} {K : Type}
local notation "M" => model d K
local notation "T" => Ty d K
local notation "F" => Directed.Row d K

/-- Stage zero is the innermost application. -/
def ordered (args : Fin k → Arg) : List Arg := (List.ofFn args).reverse

variable (p : Spine ι κ k) (port : Arg → ι) (now : κ)

def Check (u : ι ⊕ Fin k → T) (r : κ → F) (j : Fin k) (x : Arg) :=
  Subtype (u (.inr j)) (.arrow (u (.inl (port x))) [] (u (stage p j).output) (r now))

/-- The ordinary continuation can fail. Running out of arguments while
a private stage is still exposed is always a failure. -/
def Consume (u : ι ⊕ Fin k → T) (r : κ → F) (ordinary : ι → List Arg → Prop) :
    ι ⊕ Fin k → List Arg → Prop
  | .inl f, xs => ordinary f xs
  | .inr _, [] => False
  | .inr j, x :: xs =>
      Check p port now u r j x ∧ Consume u r ordinary (stage p j).output xs

/-- No successful application can expose an unconsumed private stage. -/
theorem enough {u : ι ⊕ Fin k → T} {r : κ → F} {ordinary : ι → List Arg → Prop}
    (n : Nat) (h : n ≤ k) (xs : List Arg)
    (ok : Consume p port now u r ordinary (start p n h) xs) : n ≤ xs.length := by
  induction n generalizing xs with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    cases xs with
    | nil => exact False.elim ok
    | cons x xs =>
      rw [start, Consume] at ok
      exact Nat.succ_le_succ (ih (Nat.le_of_lt h) xs ok.2)

theorem split_iff (u : ι ⊕ Fin k → T) (r : κ → F) (ordinary : ι → List Arg → Prop)
    (args : Fin k → Arg) (tail : List Arg) (n : Nat) (h : n ≤ k) :
    Consume p port now u r ordinary (start p n h)
      (ordered (fun j : Fin n => args (j.castLE h)) ++ tail) ↔
    (∀ j : Fin k, j.val < n → Check p port now u r j (args j)) ∧ ordinary p.result tail := by
  induction n with
  | zero => simp [ordered, start, Consume]
  | succ n ih =>
    rw [ordered, List.ofFn_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.cons_append, start, Consume]
    have prev := ih (Nat.le_of_lt h)
    change Check p port now u r ⟨n, h⟩ (args ⟨n, h⟩) ∧
      Consume p port now u r ordinary (start p n (Nat.le_of_lt h))
        (ordered (fun j : Fin n => args (j.castLE (Nat.le_of_lt h))) ++ tail) ↔ _
    rw [prev]
    constructor
    · rintro ⟨last, earlier, done⟩
      refine ⟨fun j lt => ?_, done⟩
      by_cases eq : j.val = n
      · have same : j = ⟨n, h⟩ := Fin.ext eq
        exact same ▸ last
      exact earlier j (by omega)
    · exact fun ⟨all, done⟩ =>
        ⟨all ⟨n, h⟩ (Nat.lt_succ_self _), fun j lt => all j (Nat.lt_succ_of_lt lt), done⟩

/-- Only k declarations are private. The ordinary computation starts
with the live result and can itself contain further applications. -/
theorem consume_iff (e : Fin k → F) (R : (ι → T) → (κ → F) → Prop)
    (v : ι → T) (r : κ → F) (ordinary : (ι → T) → (κ → F) → ι → List Arg → Prop)
    (args : Fin k → Arg) (tail : List Arg) :
    (∃ u, restrict u = v ∧ Expanded p M e R r u ∧
      Consume p port now u r (ordinary (restrict u) r) (start p k (Nat.le_refl _))
        (ordered args ++ tail)) ↔
    R v r ∧ (∀ j, Subtype (v (port (args j))) (v (p.input j)) ∧
      RowLe (r (p.latent j)) (r now)) ∧ ordinary v r p.result tail := by
  have split (u : ι ⊕ Fin k → T) :
      Consume p port now u r (ordinary (restrict u) r) (start p k (Nat.le_refl _))
        (ordered args ++ tail) ↔
      (∀ j, Check p port now u r j (args j)) ∧ ordinary (restrict u) r p.result tail := by
    exact (split_iff p port now u r _ args tail k (Nat.le_refl _)).trans
      (and_congr_left' ⟨fun all j => all j j.isLt, fun all j _ => all j⟩)
  have eq := emit_iff p e R v r (fun j => port (args j)) (fun _ => now)
  constructor
  · rintro ⟨u, hv, hu, calls⟩
    obtain ⟨edges, rest⟩ := (split u).mp calls
    have ok := eq.mp ⟨u, hv, hu, edges⟩
    exact ⟨ok.1, ok.2, hv ▸ rest⟩
  · rintro ⟨ok, edges, rest⟩
    obtain ⟨u, hv, hu, calls⟩ := eq.mpr ⟨ok, edges⟩
    exact ⟨u, hv, hu, (split u).mpr ⟨calls, hv.symm ▸ rest⟩⟩

/-- Reopening at different sites shares the specified argument
ports. The values of other ports and rows can vary with the use. The
external relation can additionally correlate any retained witnesses,
including shared effect rows and observed results. -/
theorem uses_iff {Site : Type z} (count : Site → Nat)
    (spine : ∀ s, Spine ι κ (count s)) (current : Site → κ)
    (e : ∀ s, Fin (count s) → F) (R : Site → (ι → T) → (κ → F) → Prop)
    (ordinary : Site → (ι → T) → (κ → F) → ι → List Arg → Prop)
    (stored : List Arg) (args : ∀ s, Fin (count s) → Arg) (tail : Site → List Arg)
    (cut : ∀ s, ordered (args s) ++ tail s = stored)
    (value : ι → T) (observe : (Site → ι → T) → (Site → κ → F) → Prop) :
    (∃ v r, observe v r ∧ (∀ s x, x ∈ stored → v s (port x) = value (port x)) ∧
      ∀ s, ∃ u, restrict u = v s ∧ Expanded (spine s) M (e s) (R s) (r s) u ∧
        Consume (spine s) port (current s) u (r s) (ordinary s (restrict u) (r s))
          (start (spine s) (count s) (Nat.le_refl _)) stored) ↔
    ∃ v r, observe v r ∧ (∀ s x, x ∈ stored → v s (port x) = value (port x)) ∧
      ∀ s, R s (v s) (r s) ∧
        (∀ j, Subtype (value (port (args s j))) (v s ((spine s).input j)) ∧
          RowLe (r s ((spine s).latent j)) (r s (current s))) ∧
        ordinary s (v s) (r s) (spine s).result (tail s) := by
  refine exists_congr fun v => exists_congr fun r => and_congr_right fun _ =>
    and_congr_right fun shared => forall_congr' fun s => ?_
  have pin (j : Fin (count s)) : v s (port (args s j)) = value (port (args s j)) := by
    apply shared
    rw [← cut s]
    exact List.mem_append_left _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨j, rfl⟩))
  rw [← cut s, consume_iff]
  simp only [pin]

end Yulang.LocalPrefix
