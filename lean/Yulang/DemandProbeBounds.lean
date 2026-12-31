import Yulang.DemandProject

/-!
# Testing a constant number of lower bounds before building a table

One forced lower bound, or one forced disjunction of two lower bounds,
covers all solutions by at most two upward cones. Test each cone at its
base. If testing fails, erase all lower tests and retain upper tests at
the base. Failure of this relaxation rules out the entire cone.
-/

namespace Yulang.Demand.Symbolic

open SignedStructural
open Inference (Comp)

variable {d : Nat} {K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "B" => Bound Unit C

def Accept (p : Circuit B) (a : C) := p.Holds (Bound.Holds (fun _ => a))

def anchors : Circuit B → Option (C × Option C)
  | .atom (.lo _ a) => some (a, none)
  | .both p q => anchors p <|> anchors q
  | .either p q =>
    match anchors p, anchors q with
    | some (a, none), some (b, none) => some (a, some b)
    | _, _ => none
  | _ => none

theorem anchors_cover (p : Circuit B) {a b x} (pick : anchors p = some (a, b))
    (ok : Accept p x) : Comp.le M a x ∨ ∃ y, b = some y ∧ Comp.le M y x := by
  unfold Accept at ok
  induction p generalizing a b with
  | atom t => cases t <;> simp [anchors] at pick; cases pick.1; exact .inl ok
  | both p q ip iq =>
    cases left : anchors p with
    | none => exact iq (by simpa [anchors, left] using pick) ok.2
    | some z =>
      have h : z = (a,b) := by simpa [anchors, left] using pick
      exact ip (h ▸ left) ok.1
  | either p q ip iq =>
    rw [anchors] at pick
    split at pick <;> try contradiction
    rename_i u v l r
    cases pick
    rcases ok with hp | hq
    · exact .inl ((ip l hp).resolve_right (by simp))
    · exact .inr ⟨_, rfl, (iq r hq).resolve_right (by simp)⟩
  | yes | no => contradiction

variable [DecidableEq K]

def test (a : C) : B → Bool
  | .lo _ l => checkComp l a
  | .hi _ u => checkComp a u

def relaxed (a : C) : B → Bool
  | .lo _ _ => true
  | .hi _ u => checkComp a u

theorem test_iff (p : Circuit B) (a : C) : p.eval (test a) = true ↔ Accept p a := by
  rw [Circuit.eval_iff, Accept]
  have h : (fun b : B => test a b = true) = Bound.Holds (fun _ : Unit => a) := by
    funext b
    cases b <;> simp [Bound.Holds, test]
  rw [h]

theorem relaxed_of (p : Circuit B) {a x : C} (le : Comp.le M a x)
    (ok : Accept p x) : p.eval (relaxed a) = true := by
  apply (Circuit.eval_iff ..).mpr
  refine p.Holds_mono (fun b hb => ?_) ok
  cases b with
  | lo => rfl
  | hi i u =>
    change Comp.le M x u at hb
    exact (checkComp_iff ..).mpr ⟨.trans le.1 hb.1, fun o h => hb.2 o (le.2 o h)⟩

def probe (p : Circuit B) : Option Bool :=
  match anchors p with
  | none => none
  | some (a, other) =>
    if p.eval (test a) || other.any (fun b => p.eval (test b)) then some true
    else if p.eval (relaxed a) || other.any (fun b => p.eval (relaxed b)) then none
    else some false

theorem probe_iff {p : Circuit B} {b : Bool} (h : probe p = some b) :
    b = true ↔ ∃ a, Accept p a := by
  unfold probe at h
  split at h <;> try contradiction
  rename_i a other pick
  split at h
  · rename_i yes
    cases h
    apply iff_of_true rfl
    rcases Bool.or_eq_true_iff.mp yes with left | right
    · exact ⟨_, (test_iff ..).mp left⟩
    · cases other with
      | none => contradiction
      | some t => exact ⟨t, (test_iff ..).mp right⟩
  · split at h <;> try contradiction
    rename_i impossible
    cases h
    refine iff_of_false (by decide) ?_
    rintro ⟨x, sat⟩
    apply impossible
    rw [Bool.or_eq_true]
    rcases anchors_cover p pick sat with le | ⟨y, rfl, le⟩
    · exact .inl (relaxed_of p le sat)
    · exact .inr (relaxed_of p le sat)

end Yulang.Demand.Symbolic
