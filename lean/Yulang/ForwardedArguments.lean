import Yulang.CallbackArguments

/-!
# A callback forwarded through an opened scheme (§4.7, §6.5)

An output is the union of its listed input sets and a fixed lower
bound. We characterize when it can be treated as one of those inputs
for every instantiation. Each step of a chain checks this property
against its own parameters. A checked assignment of singleton
callback sets then permits using the same arrow plan at the eventual
call. Forwarding alone introduces no conversion.

The projected input lists are duplicate-free. The equations, the
resolution of the pure plans in the caller's module and the extraction
of a chain from a program are premises.
-/
namespace Yulang.ForwardedArguments

universe u
variable {α : Type u}

def join (lower : α → Prop) (args : List Nat) (ρ : Nat → α → Prop) (x : α) :=
  lower x ∨ ∃ i ∈ args, ρ i x

def origin (empty : Bool) (args : List Nat) : Option Nat :=
  match empty, args with
  | true, [i] => some i
  | _, _ => none

theorem origin_iff [Nonempty α] (lower : α → Prop) (args : List Nat) (i : Nat)
    (unique : args.Nodup) (empty : Bool) (ok : empty = true ↔ ∀ x, ¬ lower x) :
    origin empty args = some i ↔ ∀ ρ, join lower args ρ = ρ i := by
  constructor
  · intro h ρ
    have exact : empty = true ∧ args = [i] := by
      revert h
      cases empty <;> cases args with
      | nil => simp [origin]
      | cons _ rest => cases rest <;> simp [origin]
    obtain ⟨e, rfl⟩ := exact
    funext x
    simp [join, ok.mp e x]
  · intro h
    have e : empty = true := ok.mpr fun x hx =>
      (congrFun (h fun _ _ => False) x).mp (.inl hx)
    obtain ⟨x⟩ := ‹Nonempty α›
    have mem : i ∈ args := by
      have proof := (congrFun (h (fun j _ => j = i)) x).mpr rfl
      simpa [join, ok.mp e x] using proof
    have single (j : Nat) (hj : j ∈ args) : j = i :=
      ((congrFun (h (fun k _ => k = j)) x).mp (.inr ⟨j, hj, rfl⟩)).symm
    cases args with
    | nil => contradiction
    | cons a rest =>
      have ai := single a (by simp)
      have missing : a ∉ rest := (List.nodup_cons.mp unique).1
      cases rest with
      | nil => simp [origin, e, ai]
      | cons b tail =>
        have bi := single b (by simp)
        exact False.elim (missing (List.mem_cons.mpr (.inl (ai.trans bi.symm))))

/-- Each equation may refer to a different instance. The edge points
from the result back to the parameter that determines it. -/
inductive Route (sets : Nat → α → Prop) : Nat → Nat → Prop where
  | here (i) : Route sets i i
  | step {out via src} (ρ : Nat → α → Prop) (args : List Nat) (i : Nat)
      (single : origin true args = some i)
      (output : sets out = join (fun _ => False) args ρ)
      (input : ρ i = sets via)
      (rest : Route sets via src) : Route sets out src

theorem Route.same {sets : Nat → α → Prop} {out src} (r : Route sets out src) :
    sets out = sets src := by
  induction r with
  | here => rfl
  | step ρ args i single output input _ ih =>
    rw [output, ← ih, ← input]
    have one : args = [i] := by
      revert single
      cases args with
      | nil => simp [origin]
      | cons _ rest => cases rest <;> simp [origin]
    rw [one]
    funext x
    simp [join]

theorem Route.singleton {values : Nat → α} {out src}
    (r : Route (fun i x => x = values i) out src) : values out = values src :=
  (congrFun r.same (values out)).mp rfl

open Directed Directed.Computation PureCasts CallbackArguments

variable {n : Nat} {Key Payload Response A B C D : Type u}

theorem at_call (arg : Plan n Key Payload Response B A) (result : Plan n Key Payload Response C D)
    (f : Nat → A → Computation n Key Payload Response C) (out src : Nat)
    (r : Route (fun i g => g = f i) out src) (xs : List B) :
    ((Plan.arrow arg result).run (f out)).bind (fun g => collect g xs) =
      mapValue (List.map result.value) (collect (f src) (xs.map arg.value)) := by
  rw [r.singleton]
  exact supplied ..

end Yulang.ForwardedArguments
