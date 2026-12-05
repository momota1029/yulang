import Yulang.GeneralDeclarativeI65I74SurfaceA2I125UpperReplay643

set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643

/-- The older canonical grammar contains no companion declaration. A
non-callable existing record field still precludes role fallback; this
slice does not implement the resulting application-type diagnostic. -/
def NoCoreUpper (f : Source2) : Prop :=
  ∀ l c n, f.consumer.first = .record l c n → l ≠ f.consumer.method

def coreMayReachRole (f : Source2) : Bool :=
  match f.consumer.first with
  | .record l _ _ => l != f.consumer.method
  | _ => true

theorem ordinary_old_upper_absence (f : Source2) :
    coreMayReachRole f = true ↔ NoCoreUpper f := by
  unfold coreMayReachRole NoCoreUpper
  cases h : f.consumer.first <;> simp [h]

inductive MethodReport where
  | first (r : UpperReport)
  | second (r : Report635)
  deriving DecidableEq, Repr

inductive MethodWire where
  | first (w : UpperWire)
  | second (w : Wire635)
  deriving DecidableEq, Repr

/-- A single original goes through a single branch. The presence of a
recognized upper form, not the success of a body or of a later type
check, stops fallback. The old source has no added with/field grammar. -/
def runKnown643 (bytes : ByteArray) (q : Nat) : Option (MethodReport × MethodWire) :=
  match readUpperDoc bytes with
  | some d => (runUpperFor d q).map fun (c,w) => (.first c,.first w)
  | none => do
    let f ← decodeTrial bytes
    if !(coreMayReachRole f) then none else
      let (c,w) ← run635 f q
      return (.second c,.second w)

def checkKnown643 (bytes : ByteArray) (q : Nat) (r : MethodReport) (w : MethodWire) : Bool :=
  decide (runKnown643 bytes q = some (r,w))

theorem upper_dispatch_does_not_fall_through {bytes : ByteArray} {d : UpperDoc}
    (h : readUpperDoc bytes = some d) (q : Nat) :
    runKnown643 bytes q = (runUpperFor d q).map (fun (c,w) => (.first c,.first w)) := by
  simp [runKnown643,h]

theorem accepted_role_replay_only_after_upper_absence {bytes : ByteArray} {q : Nat}
    {c : Report635} {w : Wire635} (ok : checkKnown643 bytes q (.second c) (.second w) = true) :
    readUpperDoc bytes = none ∧ ∃ f, decodeTrial bytes = some f ∧ NoCoreUpper f ∧
      run635 f q = some (c,w) := by
  have h := of_decide_eq_true ok
  unfold runKnown643 at h
  cases lane : readUpperDoc bytes with
  | some d =>
    have impossible : (runUpperFor d q).map (fun (c,w) => (MethodReport.first c,MethodWire.first w))
        = some (.second c,.second w) := by simpa [lane] using h
    cases hw : runUpperFor d q with
    | none => simp [hw] at impossible
    | some a => simp [hw] at impossible
  | none =>
    refine ⟨rfl,?_⟩
    rw [lane] at h
    obtain ⟨f,decoded,h⟩ := Option.bind_eq_some_iff.mp h
    by_cases absent : coreMayReachRole f = true
    · simp only [absent,Bool.not_true,Bool.false_eq_true,ite_false] at h
      obtain ⟨⟨r,s⟩,ran,h⟩ := Option.bind_eq_some_iff.mp h
      have es := Prod.mk.inj (Option.some.inj h)
      have rEq : r = c := MethodReport.second.inj es.1
      have sEq : s = w := MethodWire.second.inj es.2
      subst r s
      exact ⟨f,decoded,(ordinary_old_upper_absence f).mp absent,ran⟩
    · have e : coreMayReachRole f = false := by cases hh : coreMayReachRole f <;> simp_all
      simp [e] at h

theorem accepted_upper_replay {bytes : ByteArray} {q : Nat}
    {c : UpperReport} {w : UpperWire} (ok : checkKnown643 bytes q (.first c) (.first w) = true) :
    checkUpper bytes q c w = true := by
  have h := of_decide_eq_true ok
  unfold runKnown643 at h
  cases lane : readUpperDoc bytes with
  | some d =>
    rw [lane] at h
    cases hw : runUpperFor d q with
    | none => simp [hw] at h
    | some a =>
      obtain ⟨r,s⟩ := a
      have eq : r = c ∧ s = w := by simpa [hw] using h
      obtain ⟨rfl,rfl⟩ := eq
      simp [checkUpper,runUpper,lane,hw]
  | none =>
    rw [lane] at h
    obtain ⟨f,_,h⟩ := Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    obtain ⟨⟨r,s⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I125Upper643
