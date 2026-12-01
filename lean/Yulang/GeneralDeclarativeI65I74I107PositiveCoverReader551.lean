import Yulang.GeneralDeclarativeI65I74I107PhantomCover551

namespace Yulang.I107FixedGoals550
open GeneralDeclarativeI65 (State Fits Model)
open CommonDeclaredNominalInspection (Parameter)
open CommonRecursiveNominalIntervals (Endpoint)

structure FiniteK2Snapshot551 where
  n : Nat
  root : Fin n
  edge : Fin n → Fin n → Bool

/-- An exact model-indexed interpretation of a single source-level snapshot.
This asks for original edge provenance, not the K2 judgement itself. -/
structure OriginalFiniteCoverReader551 (s : State)
    (extra : Endpoint Nat → Endpoint Nat → Prop) where
  read : Endpoint Nat → Option FiniteK2Snapshot551
  interprets : ∀ {x snap}, read x = some snap →
    ∀ m : Model, Fits s m →
      ∃ cov : FixedModelQuotientCover551 s.modes m.assignment extra snap.n,
        cov.support x ∧ cov.key x = snap.root ∧ cov.edge = snap.edge

def checkPositiveFiniteCover551 {s : State} {extra : Endpoint Nat → Endpoint Nat → Prop}
    (reader : OriginalFiniteCoverReader551 s extra) (x : Endpoint Nat) : Bool :=
  match reader.read x with
  | none => false
  | some snap => !(finiteCoverReturn551 snap.edge snap.root)

def originalFiniteCoverAsPositiveBoundary551 {s : State}
    (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (reader : OriginalFiniteCoverReader551 s extra) : PositiveK2Boundary s where
  extraOriginal := extra
  extraOrdinary := oldEdges
  check := checkPositiveFiniteCover551 reader
  noReturn := by
    intro x usable m fit actual
    unfold checkPositiveFiniteCover551 at usable
    split at usable
    next => contradiction
    next snap atSource =>
      obtain ⟨cov,covered,key,edge⟩ := reader.interprets atSource m fit
      have found := (computed_cycle_in_a_faithful_finite_cover_is_exact_for_one_model551 cov x covered).mpr actual
      rw [key,edge] at found
      simp [found] at usable

def emptySingletonSnapshot551 : FiniteK2Snapshot551 := ⟨1,0,fun _ _ => false⟩

def readAllUnusedNominalSnapshot551 (key : Nat) : Endpoint Nat → Option FiniteK2Snapshot551
  | .ordinary _ => none
  | .nominal got _ => if got = key then some emptySingletonSnapshot551 else none

def originalAllUnusedNominalCoverReader551 (s : State)
    (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (key : Nat) (ps : List Parameter)
    (registered : s.modes[key]? = some ps) (unused : ∀ p ∈ ps, p.variance = .unused) :
    OriginalFiniteCoverReader551 s extra where
  read := readAllUnusedNominalSnapshot551 key
  interprets := by
    intro x snap h m fit
    cases x with
    | ordinary _ => simp [readAllUnusedNominalSnapshot551] at h
    | nominal got xs =>
      by_cases matchKey : got = key
      · subst got
        have same : emptySingletonSnapshot551 = snap := by
          simpa [readAllUnusedNominalSnapshot551] using h
        subst snap
        exact ⟨allUnusedNominalCover551 s.modes m.assignment extra oldEdges key ps registered unused xs,
          .nil _,rfl,rfl⟩
      · simp [readAllUnusedNominalSnapshot551,matchKey] at h

theorem a_real_unused_declared_root_yields_positive_k2_without_accepting_an_unsupported_ordinary_slot551
    (s : State) (extra : Endpoint Nat → Endpoint Nat → Prop)
    (oldEdges : ∀ a b, extra a b → ∃ t, a = .ordinary t)
    (key name : Nat) (registered : s.modes[key]? = some [⟨.value,.unused⟩]) :
    let r := originalAllUnusedNominalCoverReader551 s extra oldEdges key [⟨.value,.unused⟩] registered
      (fun p mem => by have e := List.mem_singleton.mp mem; cases e; rfl)
    let k := originalFiniteCoverAsPositiveBoundary551 extra oldEdges r
    k.check (.nominal key [.inl (.point (.ordinary (.var name)))]) = true ∧
      k.check (.ordinary (.var name)) = false := by
  dsimp only [originalFiniteCoverAsPositiveBoundary551,checkPositiveFiniteCover551,
    originalAllUnusedNominalCoverReader551,readAllUnusedNominalSnapshot551]
  constructor
  · have yes : (if key = key then some emptySingletonSnapshot551 else none) =
        some emptySingletonSnapshot551 := by simp
    rw [yes]
    rfl
  · trivial

end Yulang.I107FixedGoals550
