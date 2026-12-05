import Yulang.GeneralDeclarativeI65I74SurfaceA2I134Graph652

namespace Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652

/-- Receipt-local slot numbers are not shared solver IDs. The keys shared
over a roster retain their distinct source role and original byte window. -/
inductive RowKey where
  | seed (atSite : FileSite)
  | copiedSource (atSite : FileSite)
  | argument (atSite : FileSite)
  | head (atSite : FileSite)
  | binder (atSite : FileSite)
  deriving DecidableEq, Repr

def positionKey (a : ArgumentRead) (h : HeadRead) : Slot → RowKey
  | .seed => .seed a.callbackSite
  | .source => .copiedSource a.constructorSite
  | .argument => .argument a.argumentSite
  | .head => .head h.headerSite
  | .binder => .binder h.binderSite

theorem position_key_injective (a : ArgumentRead) (h : HeadRead) :
    Function.Injective (positionKey a h) := by
  intro x y e
  cases x <;> cases y <;> first | rfl | contradiction

theorem distinct_original_binders (a : ArgumentRead) (h₁ h₂ : HeadRead)
    (distinct : h₁.binderSite ≠ h₂.binderSite) :
    positionKey a h₁ .binder ≠ positionKey a h₂ .binder := by
  intro same
  exact distinct (RowKey.binder.inj same)

abbrev GlobalRows := RowKey → RowSet

def sourceTriplet (a : ArgumentRead) (r : GlobalRows) : Prop :=
  r (.seed a.callbackSite) = a.body.seed ∧
  subRow a.body.seed (r (.copiedSource a.constructorSite)) ∧
  r (.argument a.argumentSite) = r (.copiedSource a.constructorSite)

def SourceRosterRows (p : InputRead) (r : GlobalRows) : Prop :=
  let a := p.argument
  sourceTriplet a r ∧ ∀ h ∈ p.loaded,
    r (.head h.headerSite) = r (.binder h.binderSite) ∧
    subRow (r (.argument a.argumentSite)) (r (.head h.headerSite))

def commonFlows (a : ArgumentRead) : List (RowKey × RowKey) :=
  let s := RowKey.seed a.callbackSite
  let x := RowKey.copiedSource a.constructorSite
  let l := RowKey.argument a.argumentSite
  [(s,x),(x,l),(l,x)]

def headFlows (a : ArgumentRead) (h : HeadRead) : List (RowKey × RowKey) :=
  let l := RowKey.argument a.argumentSite
  let u := RowKey.head h.headerSite
  let b := RowKey.binder h.binderSite
  [(u,b),(b,u),(l,u)]

def rosterFlows (p : InputRead) : List (RowKey × RowKey) :=
  commonFlows p.argument ++ p.loaded.flatMap (headFlows p.argument)

def GlobalModel (flows : List (RowKey × RowKey)) (r : GlobalRows) : Prop :=
  ∀ e ∈ flows, subRow (r e.1) (r e.2)

theorem roster_model_exact (p : InputRead) (r : GlobalRows) :
    SourceRosterRows p r ↔
      r (.seed p.argument.callbackSite) = p.argument.body.seed ∧
      GlobalModel (rosterFlows p) r := by
  have common : GlobalModel (commonFlows p.argument) r ↔
      subRow (r (.seed p.argument.callbackSite)) (r (.copiedSource p.argument.constructorSite)) ∧
      r (.argument p.argument.argumentSite) = r (.copiedSource p.argument.constructorSite) := by
    have f := @subRow_antisymm (r (.argument p.argument.argumentSite))
      (r (.copiedSource p.argument.constructorSite))
    simp only [GlobalModel, commonFlows, List.mem_cons, List.not_mem_nil, or_false,
      or_imp, forall_and, forall_eq]
    constructor
    · rintro ⟨seed,sa,as⟩
      exact ⟨seed,f as sa⟩
    · rintro ⟨seed,same⟩
      exact ⟨seed,fun x hx => same.symm ▸ hx,fun x hx => same ▸ hx⟩
  have heads (h : HeadRead) : GlobalModel (headFlows p.argument h) r ↔
      r (.head h.headerSite) = r (.binder h.binderSite) ∧
      subRow (r (.argument p.argument.argumentSite)) (r (.head h.headerSite)) := by
    simp only [GlobalModel, headFlows, List.mem_cons, List.not_mem_nil, or_false, or_imp,
      forall_and, forall_eq]
    constructor
    · rintro ⟨ab,ba,lo⟩
      exact ⟨subRow_antisymm ab ba,lo⟩
    · rintro ⟨same,lo⟩
      exact ⟨fun x hx => same ▸ hx,fun x hx => same.symm ▸ hx,lo⟩
  have splitFlows :
      GlobalModel (rosterFlows p) r ↔
        GlobalModel (commonFlows p.argument) r ∧
        ∀ h ∈ p.loaded, GlobalModel (headFlows p.argument h) r := by
    constructor
    · intro h
      exact ⟨fun e he => h e (List.mem_append_left _ he),
        fun j hj e he => h e (List.mem_append_right _ (List.mem_flatMap.mpr ⟨j,hj,he⟩))⟩
    · rintro ⟨front,back⟩ e he
      rcases List.mem_append.mp he with h|h
      · exact front e h
      · obtain ⟨j,hj,he⟩ := List.mem_flatMap.mp h
        exact back j hj e he
  rw [splitFlows,common]
  constructor
  · rintro ⟨⟨seed,lower,actual⟩,each⟩
    exact ⟨seed,⟨seed.symm ▸ lower,actual⟩,fun h hh => (heads h).mpr (each h hh)⟩
  · rintro ⟨seed,⟨lower,actual⟩,each⟩
    exact ⟨⟨seed,seed ▸ lower,actual⟩,fun h hh => (heads h).mp (each h hh)⟩

/-- Neither source admission nor which alternative is visited may depend on
the existence of enough room in the fresh head rows. Any actual row with
the authored lower effect extends simultaneously to all loaded fresh heads. -/
theorem extend_actual_row_to_loaded_roster (p : InputRead) (actual : RowSet)
    (lower : subRow p.argument.body.seed actual) :
    ∃ r, SourceRosterRows p r ∧ r (.argument p.argument.argumentSite) = actual := by
  let r : GlobalRows := fun k => match k with | .seed _ => p.argument.body.seed | _ => actual
  refine ⟨r,⟨⟨rfl,lower,rfl⟩,?_⟩,rfl⟩
  intro _ _
  exact ⟨rfl,fun _ h => h⟩

end Yulang.GeneralDeclarativeI65.I72.SurfaceA2Goal594.I119.I123.I124.Multi.I131.I134C652
