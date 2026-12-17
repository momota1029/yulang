import Yulang.PublicationSweep
import Yulang.RustCollect

/-!
# Index and pending-path certificates without an external certificate

The theorem `correct` starts with just the graph and a pending list.
Neither the components, their indices, their order nor the initial
marks are assumptions. The dependency comparison also justifies the
debug assertion in the old implementation.
-/
namespace Yulang.UnifiedInference.SccProjection.Publication

open Sweep (Group Next extend Schedule)

variable {g : Graph} {slot : Slots} {as : List Group} {pending : List Nat}
    {done : Nat → Prop} {t : Array Bool} {a : Group} {id i j : Nat}

def Indexed (g : Graph) (slot : Slots) (start : Nat) (gs : List Group) :=
  ∀ k a, gs[k]? = some a → SlotAt g slot (start+k) a

theorem process (ok : Bounded g) (hp : ∀ j ∈ pending, j < g.size)
    (order : Schedule g done as) (ids : Indexed g slot id as)
    (len : t.size = id + as.length) (inv : Correct g slot pending done t id) :
    (∀ i, i < g.size → (safe (scan g slot t id (as.map Group.members)) (slot i) ↔
      Ready g pending i)) ∧
    (∀ i, i < g.size → ¬done i → ∀ j ∈ next g i, slot j ≤ slot i) := by
  induction order generalizing t id with
  | complete all =>
    exact ⟨fun i hi => inv.earlier _ hi (all _ hi),fun _ hi no => (no (all _ hi)).elim⟩
  | @more prev rest a nextA _ ih =>
    have atId : SlotAt g slot id a := ids 0 a (by simp)
    have later : Indexed g slot (id+1) rest := by
      intro k u eq
      simpa [Nat.add_assoc,Nat.add_comm 1 k] using ids (k+1) u (by simpa using eq)
    rw [List.length_cons] at len
    have more := inv.next nextA ok hp atId (by omega)
    have recd := ih later (by rw [advance_size];omega) more
    refine ⟨recd.1,?_⟩
    intro i hi fresh j edge
    by_cases inside : i ∈ a.members
    · rw [(atId i hi).mpr inside]
      exact eligible inside edge inv.cursor nextA ok atId
    · exact recd.2 _ hi (fun seen => seen.elim fresh inside) j edge

theorem indexed (ok : Bounded g) (hp : ∀ j ∈ pending, j < g.size)
    (order : Schedule g (fun _ => False) as) (ids : Indexed g slot 0 as)
    (bound : ∀ i, i < g.size → slot i < as.length) :
    (∀ i, i < g.size → (safe (publish g slot pending (as.map Group.members)) (slot i) ↔
      Ready g pending i)) ∧
    (∀ i, i < g.size → ∀ j ∈ next g i, slot j ≤ slot i) := by
  let t := marks as.length slot pending
  have begin : Correct g slot pending (fun _ => False) t 0 :=
    ⟨by simp,by simp,fun k _ hk => marks_iff (by simpa [t] using hk)⟩
  obtain ⟨result,back⟩ := process ok hp order ids (by simp [t]) begin
  refine ⟨?_,fun i hi => back i hi id⟩
  intro i hi
  rw [publish,List.length_map]
  split
  · rename_i h
    rw [marks_iff (bound _ hi)]
    cases pending <;> simp_all [Ready,clean]
  · exact result i hi

open Kosaraju (partition)
open Kosaraju.RustCollect (collect)

def indexOf (st : Kosaraju.RustCollect.State) : Slots :=
  fun i => st.index[i]?.join.getD 0

theorem at_group (ok : Bounded g) (hi : i < g.size) (k : Nat) :
    indexOf (collect g) i = k ↔ ∃ a, (partition g)[k]? = some a ∧ i ∈ a.members := by
  rw [← Kosaraju.RustCollect.index ok hi k]
  obtain ⟨_,hit,_⟩ := Kosaraju.RustCollect.assigned ok hi
  simp [indexOf,hit]

theorem index_bound (ok : Bounded g) (hi : i < g.size) :
    indexOf (collect g) i < (collect g).members.size := by
  obtain ⟨_,hit,lt⟩ := Kosaraju.RustCollect.assigned ok hi
  simpa [indexOf,hit] using lt

theorem correct (ok : Bounded g) (hp : ∀ j ∈ pending, j < g.size) :
    let st := collect g
    let flags := publish g (indexOf st) pending st.members.toList
    (∀ i, i < g.size → (safe flags (indexOf st i) ↔ Ready g pending i)) ∧
    (∀ i, i < g.size → ∀ j ∈ next g i, indexOf st j ≤ indexOf st i) := by
  dsimp only
  rw [Kosaraju.RustCollect.members ok]
  apply indexed ok hp (Kosaraju.schedule ok)
  · intro k a found i hi
    rw [Nat.zero_add,at_group ok hi]
    simp [found]
  · intro i hi
    have size := congrArg List.length (Kosaraju.RustCollect.members ok)
    simp at size
    rw [← size]
    exact index_bound ok hi

end Yulang.UnifiedInference.SccProjection.Publication
