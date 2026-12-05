import Yulang.GeneralDeclarativeI65I74SurfaceA2I125ScopeProbe642
import Yulang.GeneralDeclarativeI65I74SurfaceA2I126RawProof635

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125RolePriority643
open I125ScopeProbe642

/-- Identity of one actually applicable written impl. Role names alone are not
members, and the owning source row is retained, not just the spelling. -/
def WrittenApplicable (f : Source2) (l r : Shape) (roleRow declRow : Nat) : Prop :=
  WrittenRoleSeat f l r roleRow declRow

/-- The old pooled ordinary scan is legitimate in this scope only now that
I-129 has selected impls and K2 before cross-role ambiguity. Metadata and
projection checks remain separate, as in the repaired I-127 checker. -/
def priorityRole (f : Source2) (l r : InputSite) : Option Result :=
  inspectResult [l,r] (actualPairTape632 f l r)

theorem role_priority_written (f : Source2) (l r : InputSite)
    (nd : ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) → (d.heads.flatMap Pat.vars).Nodup)
    (v : Option Result) :
    priorityRole f l r = v ↔ ElectionWritten635 f l.shape r.shape v :=
  election_written_exact635 f l r nd v

theorem role_priority_any_written_return (f : Source2) (l r : InputSite)
    (nd : ∀ (j : Nat) (d : Impl2), f.rows[j]? = some (.impl d) → (d.heads.flatMap Pat.vars).Nodup) :
    priorityRole f l r = some .rejectedK2 ↔ RawCycleAtPosition f l.shape r.shape :=
  paired_k2_before_election_exact632 f l r nd

theorem applicable_owned_positions (f : Source2) (l r : InputSite) (owner decl : Nat) :
    (∃ s ∈ actualPairTape632 f l r,
        s.roleRow = owner ∧ s.owner = decl ∧ eligible s.visits = true) ↔
      WrittenApplicable f l.shape r.shape owner decl :=
  role_seat_exact642 f l r owner decl

theorem a_returning_impl_vetoes_other_roles (f : Source2) (l r : InputSite)
    (roleRow declRow : Nat)
    (seat : WrittenApplicable f l.shape r.shape roleRow declRow)
    (inspects : PairInspectsCycle f l.shape r.shape declRow) :
    priorityRole f l r = some .rejectedK2 := by
  obtain ⟨s, hs, _, _, hit⟩ :=
    (role_head_return_exact642 f l r roleRow declRow).mpr ⟨seat, inspects⟩
  unfold priorityRole inspectResult
  have anyReturns : (actualPairTape632 f l r).any
      (fun t => !(positionalReturns t.visits).isEmpty || !t.whereReturns.isEmpty) = true := by
    apply List.any_eq_true.mpr
    exact ⟨s, hs, by simp [hit]⟩
  simp [anyReturns]

/-- The two quantifier orders for the positive return relation remain
equal on the fresh principal graph in every accepted role-stage input.
This is not an identification of raw inequalities with solver equality. -/
theorem accepted_role_fresh_readings (bytes : ByteArray) (q : Nat)
    (c : Report635) (w : Wire635) (ok : check635 bytes q c w = true) :
    ∃ f, decodeTrial bytes = some f ∧ ∀ n, PerModelReturn f.shadow n ↔ CommonReturn f.shadow n := by
  obtain ⟨f,decoded,ran⟩ := Option.bind_eq_some_iff.mp (of_decide_eq_true ok)
  obtain ⟨_,p,x,l,r,raw,_,_,_⟩ := replay_recovers_written635 ran
  obtain ⟨z,_,_⟩ := rawProducer_constructs_legacy raw.2.1
  exact ⟨f,decoded,fun n => repaired_principal_readings_agree f.shadow
    (expectedRead f.shadow z) rfl n⟩

/-- Internal result for the dispatch boundary only. An upper branch does not
contain a role result, even when that result would have been an error. -/
inductive MethodTier (upper : Type) where
  | first (m : upper)
  | second (election : Option Result)
  deriving DecidableEq, Repr

/-- A thunk separates the two operational branches. This lemma layer is
conditional on the upper lookup; its source provenance is a separate gate. -/
def selectTier {α : Type} (upper : Option α) (role : Unit → Option Result) : MethodTier α :=
  match upper with
  | some m => .first m
  | none => .second (role ())

theorem select_first_without_role {α : Type} (m : α) (s t : Unit → Option Result) :
    selectTier (some m) s = .first m ∧ selectTier (some m) s = selectTier (some m) t :=
  ⟨rfl, rfl⟩

theorem select_role_iff_upper_absent {α : Type} (upper : Option α)
    (role : Unit → Option Result) (v : Option Result) :
    selectTier upper role = .second v ↔ upper = none ∧ role () = v := by
  cases upper <;> simp [selectTier]

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125RolePriority643
