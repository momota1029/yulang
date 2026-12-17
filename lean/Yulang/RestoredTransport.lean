import Yulang.RestoredFrames

/-! Replaying suspended callbacks with credits in any order. The runtime
consumes one matching credit per barrier, preserving the relative order
of the other credits. Equality of operational values, rather than the
layout of their windows, is the invariant needed under permutation.
As in ReturnedVisibility.Transfer, identities have stable permission
masks and the input is the selected history of suspended groups. -/
namespace Yulang.RestoredTransport

open Directed OperationalTyping
open UnifiedInference.SignedHandler (back cross cross_back)
open ReturnedVisibility.Transfer (State guards wrap_perm denote replay replayRequest
  result argument argument_exact result_exact roundtrip)
open RestoredFrames

variable {α Key Atom : Type} {n : Nat} {s : Shape}
variable (coord : Nat → Fin n) (grant : Nat → Permission Key)

/-- Crossing independent signed releases in a different order is exact
also on requests that already have nonzero weights at those coordinates. -/
theorem back_perm {xs ys : List Nat} (p : xs.Perm ys) (o : Occurrence n Key) :
    back (guards coord grant xs) o = back (guards coord grant ys) o := by
  induction p generalizing o with
  | nil => rfl
  | cons x _ ih => exact ih (release (coord x) (grant x) o)
  | swap x y zs =>
    apply congrArg (back (guards coord grant zs))
    exact shifts_commute _ _ _ _ _ _ _
  | trans _ _ ih ij => exact (ih o).trans (ij o)

private theorem back_append (xs ys : List Nat) (o : Occurrence n Key) :
    back (guards coord grant (xs ++ ys)) o =
      back (guards coord grant ys) (back (guards coord grant xs) o) := by
  induction xs generalizing o with
  | nil => rfl
  | cons i xs ih => exact ih (release (coord i) (grant i) o)

theorem pay_request (xs cs rest : List Nat) (h : multisetPay xs cs = some rest)
    (o : Occurrence n Key) :
    cross (guards coord grant xs) (back (guards coord grant cs) o) =
      back (guards coord grant rest) o := by
  rw [back_perm coord grant (multisetPay_perm xs cs rest h), back_append, cross_back]

theorem pay_value (xs cs rest : List Nat) (h : multisetPay xs cs = some rest)
    (st : State) (v : Value n Key Atom s) :
    denote coord grant (result xs (argument cs st)) v =
      denote coord grant (argument rest st) v := by
  have p := ((List.reverse_perm cs).trans (multisetPay_perm xs cs rest h)).trans
    (List.reverse_perm (rest ++ xs)).symm
  rw [result_exact, argument_exact, wrap_perm coord grant .release p,
    ← argument_exact, ← result_exact]
  have split : argument (rest ++ xs) st = argument xs (argument rest st) := by
    simp [argument]
  rw [split, roundtrip]

private theorem replay_congr (groups : List (List Nat)) (st st' : State) (v : Value n Key Atom s)
    (eq : denote coord grant st v = denote coord grant st' v) :
    denote coord grant (groups.foldl (fun t xs => result xs t) st) v =
      denote coord grant (groups.foldl (fun t xs => result xs t) st') v := by
  induction groups generalizing st st' with
  | nil => exact eq
  | cons xs groups ih =>
    apply ih
    rw [result_exact, result_exact, eq]

/-- All successful groups disappear from the signed request and latent
value actions simultaneously. Mismatched groups retain the entire
remaining suffix. No uniqueness, freshness or positivity is required. -/
theorem restore_exact (gs : History α) (cs : List Nat) (fs : Frames α)
    (st : State) (v : Value n Key Atom s) (o : Occurrence n Key) :
    let r := restore multisetPay gs cs fs
    let ids := gs.map Prod.fst
    let rest := r.1.map Prod.fst
    denote coord grant (replay ids cs st) v =
      denote coord grant (replay rest r.2.1 st) v ∧
    replayRequest coord grant ids cs o =
      replayRequest coord grant rest r.2.1 o := by
  induction gs generalizing cs fs with
  | nil => exact ⟨rfl, rfl⟩
  | cons g gs ih =>
    obtain ⟨xs, outside⟩ := g
    cases h : multisetPay xs cs with
    | none => simp [restore, h]
    | some left =>
      obtain ⟨values, requests⟩ := ih left (overlay outside fs)
      simp only [restore, h, List.map_cons, replay, replayRequest, List.foldl_cons,
        pay_request coord grant xs cs left h]
      exact ⟨(replay_congr coord grant (gs.map Prod.fst) _ _ v
        (pay_value coord grant xs cs left h st v)).trans values, requests⟩

end Yulang.RestoredTransport
