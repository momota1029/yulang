import Yulang.MethodWaves

/-!
# Persistence of generalized graph information

Incoming calls may be added to a published SCC. Its numerical index
can change. All rows reachable from it, including the order and
multiplicity of calls, its component as a set, and each support in
a least solution are unchanged. These are graph properties. A type
inferred using further information requires a separate stability proof
for that information.
-/
namespace Yulang.UnifiedInference.SccProjection.MethodWave

open Publication (Ready)
open Partition (Output Verified)

variable {g f : Graph} {i j : Nat} {p r : List Nat} {u w : Output}

theorem reach (later : Later g p f r) (ready : Ready g p i) :
    Path f i j ↔ Path g i j := by
  constructor <;> intro path
  · induction path with
    | start => exact .start
    | @step k v _ edge ih =>
      rw [later.same _ (fun mark => ready _ mark ih)] at edge
      exact .step ih edge
  · induction path with
    | start => exact .start
    | @step k v old edge ih =>
      exact .step ih (by rw [later.same _ (fun mark => ready _ mark old)];exact edge)

theorem point (ready : Ready g p i) (path : Path g i j) : Ready g p j :=
  fun _ site more => ready _ site (path.trans more)

theorem mutual_iff (later : Later g p f r) (ready : Ready g p i) :
    Mutual f i j ↔ Mutual g i j := by
  rw [Mutual,Mutual,reach later ready]
  exact ⟨fun h => ⟨h.1,(reach later (point ready h.1)).mp h.2⟩,
    fun h => ⟨h.1,(reach later (point ready h.1)).mpr h.2⟩⟩

theorem published (later : Later g p f r) (ready : Ready g p i) : Ready f r i :=
  fun j site path => ready j (later.subset site) ((reach later ready).mp path)

def Stable (g : Graph) (p : List Nat) (i : Nat) :=
  ∀ f r, Later g p f r → ∀ j, Path g i j → next f j = next g j

theorem unchanged (ready : Ready g p i) : Stable g p i :=
  fun _ _ later j path => later.same j (fun site => ready j site path)

/-- Sharpness. Even adding a duplicate self-call at a reachable
unfinished site changes the ordered sequence of dependency uses. -/
theorem stable_iff (bounded : ∀ j ∈ p, j < g.size) : Stable g p i ↔ Ready g p i := by
  refine ⟨?_,unchanged⟩
  intro stable j here path
  let ss : List Site := [⟨j,some j⟩]
  have ok : legal g ss := by simp [legal,ss,bounded j here]
  have changed : Later g p (applyAll g ss) [] := by
    refine ⟨size _ _,List.nil_subset _,fun k absent => retained ok ?_⟩
    have diff : k ≠ j := fun eq => absent (eq.symm ▸ here)
    simp [pending,ss,diff]
  have eq := congrArg List.length (stable _ _ changed j path)
  simp [changes ok,added,ss] at eq

theorem cached (old : Verified g p u) (new : Verified f r w) (later : Later g p f r)
    (hi : i < g.size) (ready : u.mayPublish i) :
    w.mayPublish i ∧ Stable g p i ∧
    (∀ j, Path f i j ↔ Path g i j) ∧
    (∀ j, j < g.size → (w.slot i = w.slot j ↔ u.slot i = u.slot j)) := by
  have ok := (old.exact i hi).mp ready
  have inside : i < f.size := by rwa [later.size]
  refine ⟨(new.exact i inside).mpr (published later ok),unchanged ok,
    fun _ => reach later ok,?_⟩
  intro j hj
  rw [new.components _ _ inside (by rwa [later.size]),old.components _ _ hi hj]
  exact mutual_iff later ok

/-- Reuse is valid for every support-indexed fact, including a signed
effect occurrence. The same inputs at reachable sites suffice. -/
theorem least_iff {α : Type} {a : α} {x y : Trace} {left right : Nat → α → Prop}
    (later : Later x.before p y.before r) (ready : Ready x.before p i)
    (agree : ∀ j, Path x.before i j →
      (j ∈ x.seeds ∧ left j a ↔ j ∈ y.seeds ∧ right j a)) :
    x.least left i a ↔ y.least right i a := by
  constructor
  · rintro ⟨j,seed,path,value⟩
    obtain ⟨mem,h⟩ := (agree j path).mp ⟨seed,value⟩
    exact ⟨j,mem,(reach later ready).mpr path,h⟩
  · rintro ⟨j,seed,path,value⟩
    have pth := (reach later ready).mp path
    obtain ⟨mem,h⟩ := (agree j pth).mpr ⟨seed,value⟩
    exact ⟨j,mem,pth,h⟩

end Yulang.UnifiedInference.SccProjection.MethodWave
