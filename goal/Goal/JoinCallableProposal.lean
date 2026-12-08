import Goal.SubtypeWitness
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.JoinCallableProposal

open Lexical

/-- Count the callable arms of a written producer join. The empty join
(built out of bottom leaves) does not itself identify a callable input.
A parameter or any other non-callable written leaf defers this proposal. -/
def arrowLeaves {α : Type} : Ty α .producer → Option Nat
  | .never => some 0
  | .arrow _ _ => some 1
  | .union l r => do
    let a ← arrowLeaves l
    let b ← arrowLeaves r
    some (a+b)
  | _ => none

def joinedArgumentKey {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .accepts p@(.union _ _) (.param k) =>
    if (arrowLeaves p).any (fun n => 2 ≤ n) then some k else none
  | _ => none

private def install {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) : Assignment n :=
  fun p i => if i.val = key.val then
    match p with
    | .producer => value
    | .demand => PolarView.demandView value
  else a p i

private theorem install_compatible {n : Nat} (a : Assignment n) (key : Fin n)
    (value : MonoTy) (good : Intro.Compatible a) :
    Intro.Compatible (install a key value) := by
  intro i c depth q seen
  by_cases here : i.val = key.val
  · simp only [install, here, ite_true] at seen ⊢
    exact PolarView.demandView_guarantees _ _ _ _ seen
  · simp only [install, here, ite_false] at seen ⊢
    exact good _ _ _ _ seen

/-- Seed one common callable view before any identity relay. The simple
arrow is a guess, not an assertion that every joined function accepts it. -/
def seed {n : Nat} (a : Assignment n) (b : Bound (Fin n)) : Assignment n :=
  match joinedArgumentKey b with
  | none => a
  | some i => install a i (.arrow .any .any)

private theorem seed_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (seed a b) := by
  unfold seed
  split
  · exact good
  · exact install_compatible _ _ _ good

/-- The shared formal slot has both polarities in the written identity
edge. Replay the same callable at the formal and result endpoints;
never change the actual producer/demand constraints or returned scheme. -/
def replay {n : Nat} (a : Assignment n) : Bound (Fin n) → Assignment n
  | .subtype (.arrow (.param formal) (.param result)) (.arrow (.param input) (.param output)) =>
    if formal.val = result.val then
      match a .producer input with
      | f@(.arrow _ _) => install (install a formal f) output f
      | _ => a
    else a
  | _ => a

private theorem replay_compatible {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (good : Intro.Compatible a) : Intro.Compatible (replay a b) := by
  unfold replay
  split
  · split
    · split
      · exact install_compatible _ _ _ (install_compatible _ _ _ good)
      · exact good
    · exact good
  · exact good

private theorem fold_compatible {n : Nat} (f : Assignment n → Bound (Fin n) → Assignment n)
    (step : ∀ a b, Intro.Compatible a → Intro.Compatible (f a b))
    (bounds : List (Bound (Fin n))) (a : Assignment n) (good : Intro.Compatible a) :
    Intro.Compatible (bounds.foldl f a) := by
  induction bounds generalizing a with
  | nil => exact good
  | cons b bs ih => exact ih _ (step _ _ good)

def propose (s : Scheme) (initial : Assignment s.parameters) : Assignment s.parameters :=
  s.bounds.foldl replay (s.bounds.foldl seed initial)

theorem propose_compatible (s : Scheme) (initial : Assignment s.parameters)
    (good : Intro.Compatible initial) : Intro.Compatible (propose s initial) :=
  fold_compatible replay replay_compatible _ _ (fold_compatible seed seed_compatible _ _ good)

def eligible (s : Scheme) : Bool :=
  s.parameters ≤ 128 && s.bounds.length ≤ 96 &&
    s.bounds.any (fun edge => (joinedArgumentKey edge).isSome)

end Yulang.Goal.JoinCallableProposal
