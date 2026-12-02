import Yulang.GeneralDeclarativeI65I74SurfaceS3Lower578
import Yulang.GeneralDeclarativeI65I74OriginalSourceLedgerGoal561

/-! Preserve the physical prefix when entering the old FullProblem.
This is only the authored equation part of C561, not the finite source
stage, child readback, resolver result, or ledger. -/
namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.RawHandoff578
open RetainedFull445 (FullProblem)
open InputCoordinates475 (rawAt registryAt)
open SourceSupport502 (AuthoredEquationEvent561 AuthoredRows561)
open GeneralDeclarativeWitnessDeclaredState357 (Current)
open GeneralDeclarativeHead320 (Equation)

private def noUnfolding : GeneralDeclarativeWitnessSparseVariance357.Source 0 0 0 :=
  ⟨[],Fin.elim0,Fin.elim0⟩

private def noUnfoldingGraph : GeneralDeclarativeWitnessSparseVariance357.Made noUnfolding :=
  ⟨⟨Fin.elim0,Fin.elim0⟩,rfl,fun i => i.elim0,by
     refine ⟨by simp [noUnfolding],by simp [noUnfolding],fun i => i.elim0,by rfl⟩⟩

/-- C570's ordinary scaffold has no inferred constructor mode, native
origin, B6 annotation, or retained output row. -/
def current (p : TypedPrefix) (s : Stage) : Current :=
  ⟨⟨0,0,0,noUnfolding,noUnfoldingGraph,s.bundle⟩,
    ⟨⟨[],s.intervals⟩,p.equations⟩,[]⟩

def atWrittenRoot (p : TypedPrefix) (s : Stage) (roleIndex : Nat) : FullProblem :=
  let core : GeneralDeclarativeI65.State := ⟨current p s,[],[],[]⟩
  let base : I72.State := ⟨core,⟨fun _ _ _ _ => none⟩⟩
  let slot := p.call.receiverSlot
  ⟨⟨base,[]⟩,⟨[p.call.owner],⟨key roleIndex,[⟨slot,slot,slot⟩],[]⟩⟩⟩

/-- Multiple lexical roles with the same method do not give a unique
old root, even though they are retained by the static S3a stage. -/
def withWrittenRoot (p : TypedPrefix) (s : Stage) : Option FullProblem :=
  p.call.rootRole.map fun r => atWrittenRoot p s r.1

theorem registry_at_root_is_the_written_registry {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (hs : ExactStage f q c p s) (i : Nat) :
    WholeRegistry f (atWrittenRoot p s i) := by
  change s.bundle.declarations.length = (registryOrigins f).length ∧
    ∀ j src d, LookupImpl f j src d →
      ∃ row, s.bundle.declarations[j]? = some row ∧ RegistryRow f src d row
  rw [hs.bundleDeclarations]
  refine ⟨by rw [List.length_map,hs.registryLength],?_⟩
  intro j src d written
  have bound : j < s.registry.length := by
    rw [hs.registryLength]
    exact (List.getElem?_eq_some_iff.mp written).choose
  have get : s.registry[j]? = some s.registry[j] := List.getElem?_eq_getElem bound
  obtain ⟨a,loc,ha,_,_⟩ := hs.exactRegistry j _ get
  obtain ⟨e,same⟩ := Prod.mk.inj (Option.some.inj (loc.symm.trans written))
  subst a
  exact ⟨s.registry[j].declaration,by simp [List.getElem?_map,get],same ▸ ha⟩

theorem old_source_context_after_unique_written_root {f : File} {q : Nat} {c : Call}
    {t : Tape} {p : TypedPrefix} {s : Stage} {i : Nat} {n : String}
    (ep : ExactPrefix f q c t p) (hs : ExactStage f q c p s)
    (role : RootRole f c i n) :
    withWrittenRoot p s = some (atWrittenRoot p s i) ∧
      SourceContext f q c (atWrittenRoot p s i) := by
  have read := (ep.exactOccurrence.uniqueRootRole i n).mpr role
  refine ⟨by simp [withWrittenRoot,read],⟨i,n,role,rfl⟩,?_,?_,rfl,rfl,
    registry_at_root_is_the_written_registry hs i,rfl,ep.allEquations,?_⟩
  · change [p.call.owner] = [q]
    rw [ep.exactOccurrence.owner]
  · change [(⟨p.call.receiverSlot,p.call.receiverSlot,p.call.receiverSlot⟩ : GeneralDeclarativeWhere319.Capture)] = _
    rw [ep.exactOccurrence.receiverSlot]
  · intro edge
    change edge ∈ s.intervals ↔ SourceInterval f q c edge
    rw [hs.originalIntervals]
    exact ep.allIntervals edge

theorem no_old_root_choice {f : File} {q : Nat} {c : Call} {t : Tape}
    {p : TypedPrefix} (ep : ExactPrefix f q c t p)
    (no : ∀ i n, ¬ RootRole f c i n) (s : Stage) : withWrittenRoot p s = none := by
  cases e : p.call.rootRole with
  | none => simp [withWrittenRoot,e]
  | some r => exact False.elim (no r.1 r.2 ((ep.exactOccurrence.uniqueRootRole r.1 r.2).mp e))

/-- Construct physically placed authors from the source-emission list,
not by a search for equal formula payloads in a solver's raw state. -/
def authoredEquations (p : TypedPrefix) (s : Stage) (i : Nat)
    (located : ∀ a ∈ s.equationSeeds, p.equations[a.ordinal]? = some a.row) :
    List (AuthoredEquationEvent561 (atWrittenRoot p s i)) :=
  s.equationSeeds.attach.map fun a => ⟨a.1.ordinal,a.1.row,located a.1 a.2⟩

theorem authored_equations_exact {f : File} {q : Nat} {c : Call}
    {p : TypedPrefix} {s : Stage} (hs : ExactStage f q c p s) (i : Nat) :
    ∃ events : List (AuthoredEquationEvent561 (atWrittenRoot p s i)),
      AuthoredRows561 events = p.equations ∧
      events.map (fun a => (a.row,a.rawOrdinal)) = p.equations.zipIdx ∧
      ∀ e ∈ events, ∃ a ∈ s.equationSeeds, OriginalRawEquationSeed f q c p a ∧
        e.rawOrdinal = a.ordinal ∧ e.row = a.row := by
  let loc (a) (ha) := (hs.exactEquationSources a ha).1
  let ev := authoredEquations p s i loc
  have ord : ev.map (fun a => (a.row,a.rawOrdinal)) = p.equations.zipIdx := by
    simp only [ev,authoredEquations,List.map_map]
    change s.equationSeeds.attach.map (fun a => (a.1.row,a.1.ordinal)) = p.equations.zipIdx
    exact (List.attach_map_val (f := fun (a : RawEquationSeed) => (a.row,a.ordinal))).trans hs.exactEquationOrder
  refine ⟨ev,?_,ord,?_⟩
  · have e := congrArg (List.map Prod.fst) ord
    simp only [List.map_map] at e
    change AuthoredRows561 ev = (p.equations.zipIdx.map Prod.fst) at e
    have aux : ∀ (xs : List Equation) (k : Nat), (xs.zipIdx k).map Prod.fst = xs := by
      intro xs
      induction xs with
      | nil => intro k; rfl
      | cons a as ih =>
        intro k
        simp [ih]
    exact e.trans (aux _ _)
  · intro e hm
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp hm
    exact ⟨a.1,a.2,hs.exactEquationSources a.1 a.2,rfl,rfl⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA1Goal570.S1.S2.S3.RawHandoff578
