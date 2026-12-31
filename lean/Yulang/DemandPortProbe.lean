import Yulang.DemandPorts
import Yulang.DemandProbeCost

/-!
# Probing a reusable interface before splitting its slots

A mandatory lower test supplies one sparse assignment. A mandatory
choice of two lower tests supplies two, possibly at different slots.
Every solution is above at least one assignment. With no such anchor,
the all-bottom assignment gives a universal fallback.

A full test can prove existence. Dropping lower tests and retaining
upper tests at the smaller assignment can prove impossibility. An
inconclusive result leaves the complete original circuit to the solver.
-/
namespace Yulang.Demand.Interface

open Inference (Comp)
open SignedStructural
open StructuralDecisions (checkSigned checkSigned_exact signedRowCheck signedRowCheck_exact)

variable {d : Nat} {ι K : Type}
local notation "M" => model d K
local notation "C" => Comp M
local notation "T" => Test ι d K
local notation "Val" => ι → C

def Test.check [DecidableEq K] (v : Val) : T → Bool
  | .lo i c => checkComp c (v i)
  | .value i t => checkSigned (v i).1 t
  | .row i r => signedRowCheck (v i).2 r

theorem Test.check_iff [DecidableEq K] (v : Val) (x : T) : x.check v = true ↔ x.Holds v := by
  cases x with
  | lo => exact checkComp_iff ..
  | value => exact checkSigned_exact ..
  | row => exact signedRowCheck_exact ..

private def anchors : Circuit T → Option ((ι × C) × Option (ι × C))
  | .atom (.lo i c) => some ((i, c), none)
  | .both p q => anchors p <|> anchors q
  | .either p q =>
    match anchors p, anchors q with
    | some (a, none), some (b, none) => some (a, some b)
    | _, _ => none
  | _ => none

private theorem cover (q : Circuit T) {v : Val} {a : ι × C} {b : Option (ι × C)}
    (pick : anchors q = some (a, b)) (ok : q.Holds (Test.Holds v)) :
    Comp.le M a.2 (v a.1) ∨ ∃ y, b = some y ∧ Comp.le M y.2 (v y.1) := by
  induction q generalizing a b with
  | atom x =>
    cases x <;> simp [anchors] at pick
    obtain ⟨rfl, rfl⟩ := pick
    exact .inl ok
  | both p q ip iq =>
    cases left : anchors p with
    | none => exact iq (by simpa [anchors, left] using pick) ok.2
    | some z =>
      have eq : z = (a,b) := by simpa [anchors, left] using pick
      exact ip (eq ▸ left) ok.1
  | either p q ip iq =>
    rw [anchors] at pick
    split at pick <;> try contradiction
    rename_i u w l r
    cases pick
    rcases ok with hp | hq
    · exact .inl ((ip l hp).resolve_right (by simp))
    · exact .inr ⟨_, rfl, (iq r hq).resolve_right (by simp)⟩
  | yes | no => contradiction

variable [DecidableEq ι] [DecidableEq K]

private def base (a : ι × C) : Val :=
  fun i => if i = a.1 then a.2 else (.bottom, [])

private def bases (q : Circuit T) : (Val) × Option (Val) :=
  match anchors q with
  | none => (fun _ => (.bottom, []), none)
  | some (a, b) => (base a, b.map base)

omit [DecidableEq K] in
private theorem base_le {a : ι × C} {v : Val} (le : Comp.le M a.2 (v a.1)) :
    ∀ i, Comp.le M (base a i) (v i) := by
  intro i
  unfold base
  split
  · subst i; exact le
  · exact ⟨.bottom _, row_bottom _⟩

omit [DecidableEq K] in
private theorem bases_cover (q : Circuit T) {v : Val} (ok : q.Holds (Test.Holds v)) :
    (∀ i, Comp.le M ((bases q).1 i) (v i)) ∨
    ∃ u, (bases q).2 = some u ∧ ∀ i, Comp.le M (u i) (v i) := by
  unfold bases
  cases pick : anchors q with
  | none => exact .inl fun _ => ⟨.bottom _, row_bottom _⟩
  | some pair =>
    obtain ⟨a, b⟩ := pair
    rcases cover q pick ok with le | ⟨y, rfl, le⟩
    · exact .inl (base_le le)
    · exact .inr ⟨_, rfl, base_le le⟩

private def relaxed (v : Val) : T → Bool
  | .lo _ _ => true
  | x => x.check v

omit [DecidableEq ι] in
private theorem full_iff (q : Circuit T) (v : Val) :
    q.eval (Test.check v) = true ↔ q.Holds (Test.Holds v) := by
  rw [Circuit.eval_iff]
  exact ⟨q.Holds_mono (fun t => (Test.check_iff v t).mp),
    q.Holds_mono (fun t => (Test.check_iff v t).mpr)⟩

omit [DecidableEq ι] in
private theorem relaxed_of {q : Circuit T} {u v : Val} (le : ∀ i, Comp.le M (u i) (v i))
    (ok : q.Holds (Test.Holds v)) : q.eval (relaxed u) = true := by
  apply (Circuit.eval_iff ..).mpr
  refine q.Holds_mono (fun x hx => ?_) ok
  cases x with
  | lo => rfl
  | value i t => exact (checkSigned_exact ..).mpr (.trans (le i).1 hx)
  | row i r => exact (signedRowCheck_exact ..).mpr (fun o h => hx o ((le i).2 o h))

def probe (q : Circuit T) : Option Bool :=
  let (v, other) := bases q
  if q.eval (Test.check v) || other.any (fun w => q.eval (Test.check w)) then some true
  else if q.eval (relaxed v) || other.any (fun w => q.eval (relaxed w)) then none
  else some false

theorem probe_iff {q : Circuit T} {b : Bool} (h : probe q = some b) :
    b = true ↔ ∃ v, q.Holds (Test.Holds v) := by
  simp only [probe] at h
  split at h
  · rename_i yes
    cases h
    apply iff_of_true rfl
    rcases Bool.or_eq_true_iff.mp yes with left | right
    · exact ⟨_, (full_iff ..).mp left⟩
    · cases e : (bases q).2 with
      | none => simp [e] at right
      | some w => exact ⟨w, (full_iff ..).mp (by simpa [e] using right)⟩
  · split at h <;> try contradiction
    rename_i impossible
    cases h
    refine iff_of_false (by decide) ?_
    rintro ⟨v, sat⟩
    apply impossible
    rw [Bool.or_eq_true]
    rcases bases_cover q sat with left | ⟨w, eq, right⟩
    · exact .inl (relaxed_of left sat)
    · exact .inr (by rw [eq]; exact relaxed_of right sat)

omit [DecidableEq ι] [DecidableEq K] in
private theorem no_anchor (q : Circuit T) (upper : ∀ i c, Test.lo i c ∉ q.atoms) :
    anchors q = none := by
  induction q with
  | yes | no => rfl
  | atom t =>
    cases t with
    | lo i c => exact False.elim (upper i c (.head _))
    | _ => rfl
  | both p q ip iq | either p q ip iq =>
    simp only [Circuit.atoms_both, Circuit.atoms_either, List.mem_append] at upper
    have l := ip fun i c h => upper i c (.inl h)
    have r := iq fun i c h => upper i c (.inr h)
    simp [anchors, l, r]

/-- Upper tests alone are decided at the bottom valuation, even when
there are no slots at all. -/
theorem probe_no_lower (q : Circuit T) (upper : ∀ i c, Test.lo i c ∉ q.atoms) :
    probe q = some (q.eval (Test.check (fun _ => (.bottom, [])))) := by
  let bot : Val := fun _ => (.bottom, [])
  have good (ok : q.eval (relaxed bot) = true) : q.eval (Test.check bot) = true := by
    apply (Circuit.eval_iff ..).mpr
    refine Circuit.holds_of_atoms (fun a ha h => ?_) ((Circuit.eval_iff ..).mp ok)
    cases a with
    | lo i c => exact False.elim (upper i c ha)
    | _ => exact h
  change _ = some (q.eval (Test.check bot))
  have eq : bases q = (bot, none) := by rw [bases, no_anchor q upper]
  simp only [probe, eq, Option.any, Bool.or_false]
  cases h : q.eval (Test.check bot) with
  | true => rfl
  | false =>
    have no := Bool.eq_false_iff.mpr (fun ok => Bool.false_ne_true (h.symm.trans (good ok)))
    simp [no]

omit [DecidableEq ι] [DecidableEq K] in
private def rounds (q : Circuit T) (f : (Val) → T → Bool) (a : Val) (other : Option (Val)) :
    Bool × Nat :=
  let (ok, n) := q.measure (f a)
  if ok then (true, n) else
    match other with
    | none => (false, n)
    | some b =>
      let (y, m) := q.measure (f b)
      (y, n+m)

omit [DecidableEq ι] [DecidableEq K] in
private theorem rounds_exact (q : Circuit T) (f : (Val) → T → Bool)
    (a : Val) (other : Option (Val)) :
    (rounds q f a other).1 = (q.eval (f a) || other.any (fun b => q.eval (f b))) ∧
    (rounds q f a other).2 ≤ 2 * q.atomCount := by
  have ha := Circuit.measure_exact (f a) q
  cases other with
  | none =>
    simp only [rounds, ← ha.1]
    cases (q.measure (f a)).1 <;> simp [Option.any] <;> omega
  | some b =>
    have hb := Circuit.measure_exact (f b) q
    simp only [rounds, Option.any, ← ha.1, ← hb.1]
    cases (q.measure (f a)).1 <;> simp <;> omega

/-- Count atom visits with the same short circuits as probe. Anchor
selection and the internal cost of each comparison are separate. -/
def survey (q : Circuit T) : Option Bool × Nat :=
  let (v, other) := bases q
  let (ok, n) := rounds q Test.check v other
  if ok then (some true, n) else
    let (possible, m) := rounds q relaxed v other
    (if possible then none else some false, n+m)

theorem survey_exact (q : Circuit T) :
    (survey q).1 = probe q ∧ (survey q).2 ≤ 4 * q.atomCount := by
  unfold survey probe
  cases bases q with
  | mk v other =>
    have t := rounds_exact q Test.check v other
    have u := rounds_exact q relaxed v other
    simp only [← t.1, ← u.1]
    cases (rounds q Test.check v other).1 <;> simp <;> omega

end Yulang.Demand.Interface
