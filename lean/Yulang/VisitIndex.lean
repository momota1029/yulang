import Yulang.ReachCertificate

/-!
First-visit numbers for a worklist with arbitrary keys. Each record
contains the visited key and the evidence used to compute its successors.
An unknown key has index records.length, so any reachable missing key
violates closure of the range of visit numbers.
-/
namespace Yulang.VisitIndex

open ReachCertificate (Reaches)

inductive RawReach {α : Type} (seeds : List α) (edge : α → α → Prop) : α → Prop
  | seed {s} : s ∈ seeds → RawReach seeds edge s
  | step {s t} : RawReach seeds edge s → edge s t → RawReach seeds edge t

variable {α β : Type} [BEq α]

def next (records : List (α × β)) (succ : β → List α) (i : Nat) : List Nat :=
  ((records[i]?.map (fun p => succ p.2)).getD []).map (records.map Prod.fst).idxOf

variable [LawfulBEq α] {records : List (α × β)}

/-- The row selected by a key is the very record carrying its payload. -/
theorem record_at {s : α} {b : β} (nd : (records.map Prod.fst).Nodup)
    (mem : (s, b) ∈ records) :
    records[(records.map Prod.fst).idxOf s]? = some (s, b) := by
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp mem
  have idx := nd.idxOf_getElem i (by simpa using hi)
  rw [List.getElem_map, eq] at idx
  rw [idx, List.getElem?_eq_getElem hi, eq]

theorem visits_iff (succ : β → List α) {seeds : List α}
    (nd : (records.map Prod.fst).Nodup)
    (complete : ∀ i, i < records.length ↔
      Reaches (next records succ) (seeds.map (records.map Prod.fst).idxOf) i)
    (s : α) :
    s ∈ records.map Prod.fst ↔
      RawReach seeds (fun t u => ∃ b, (t, b) ∈ records ∧ u ∈ succ b) s := by
  let keys := records.map Prod.fst
  let edge := fun t u => ∃ b, (t, b) ∈ records ∧ u ∈ succ b
  let seen := Reaches (next records succ) (seeds.map keys.idxOf)
  have visited (a : α) : a ∈ keys ↔ seen (keys.idxOf a) := by
    rw [← List.idxOf_lt_length_iff, show keys.length = records.length from List.length_map _]
    exact complete _
  have decode (i : Nat) (path : seen i) :
      ∃ t, keys.idxOf t = i ∧ RawReach seeds edge t := by
    induction path with
    | seed mem =>
      obtain ⟨t, ht, eq⟩ := List.mem_map.mp mem
      exact ⟨t, eq, .seed ht⟩
    | step path link ih =>
      obtain ⟨t, rfl, reached⟩ := ih
      obtain ⟨⟨_, b⟩, mem, rfl⟩ := List.mem_map.mp ((visited t).mpr path)
      simp only [keys, next, record_at nd mem, Option.map_some, Option.getD_some] at link
      obtain ⟨u, hu, eq⟩ := List.mem_map.mp link
      exact ⟨u, eq, .step reached ⟨b, mem, hu⟩⟩
  constructor
  · intro mem
    obtain ⟨t, eq, reached⟩ := decode _ ((visited s).mp mem)
    have hs := List.idxOf_lt_length_iff.mpr mem
    have ht : keys.idxOf t < keys.length := eq.symm ▸ hs
    have got : keys[keys.idxOf t]? = some t := by
      rw [List.getElem?_eq_getElem ht, List.getElem_idxOf ht]
    rw [eq, List.getElem?_eq_getElem hs, List.getElem_idxOf hs] at got
    exact (Option.some.inj got).symm ▸ reached
  · intro path
    apply (visited s).mpr
    induction path with
    | seed mem => exact .seed (List.mem_map_of_mem mem)
    | step _ link ih =>
      obtain ⟨b, mem, hu⟩ := link
      apply Reaches.step ih
      simp only [keys, next, record_at nd mem, Option.map_some, Option.getD_some]
      exact List.mem_map_of_mem hu

end Yulang.VisitIndex
