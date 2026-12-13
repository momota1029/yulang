import Fresh.ScriptReinstall

/-! An intercepted operation inside a call can transfer control to
    an arm even before reaching the next instruction. At a fresh call,
    all arm transfers are possible. At a resumed call, ask the child
    which transfers are still possible after the selected sends. -/
namespace Fresh.ScriptTransfer
open Components ScriptOrder ScriptSlice
open Interval.UnionFlow (walk reach linear path)

structure Gate where
  slot : Nat
  arm : Nat

structure Site where
  row : Row
  select : Select
  gates : List Gate

/-- Each site is an active source not already reached by ordinary
    positive reachability. The child is the current, possibly sliced row. -/
def extra (op : Nat) (s : Site) :=
  let remaining := slots (cut op s.select s.row)
  (s.gates.filter fun r => remaining.contains r.slot).map Gate.arm

def Fires (op : Nat) (s : Site) (j : Nat) :=
  ∃ gate ∈ s.gates, gate.arm = j ∧
    ∃ q y, After s.row s.select op q y ∧ y.slot = gate.slot

theorem enabled (op s j) : j ∈ extra op s ↔ Fires op s j := by
  simp only [extra,List.mem_map,List.mem_filter,List.contains_iff_mem,exported,local_cut,Fires]
  constructor
  · rintro ⟨a,⟨m,h⟩,rfl⟩
    exact ⟨a,m,rfl,h⟩
  · rintro ⟨a,m,rfl,h⟩
    exact ⟨a,⟨m,h⟩,rfl⟩

def targets (op : Nat) (ss : List Site) := ss.flatMap (extra op)

def seen (g : Graph) (pc : List Nat) (op : Nat) (ss : List Site) :=
  (scanFrom g pc).seen ++ reach g (targets op ss)

theorem reached (g pc op ss j) : j ∈ seen g pc op ss ↔
    (∃ i ∈ pc, Strict g i j) ∨ (∃ s ∈ ss, ∃ k, Fires op s k ∧ Path g k j) := by
  rw [seen,List.mem_append,live,path]
  apply or_congr Iff.rfl
  simp only [targets,List.mem_flatMap,enabled]
  constructor
  · rintro ⟨k,⟨s,m,h⟩,p⟩
    exact ⟨s,m,k,h,p⟩
  · rintro ⟨s,m,k,h,p⟩
    exact ⟨k,⟨s,m,h⟩,p⟩

/-- On re-entry from an arm, restore the full set of routes at that
    position. The partial result is relevant only on the local path. -/
def merge (live : List Nat) (base partialRows : List (Nat × Nat)) :=
  partialRows.filter (fun r => !(live.contains r.1)) ++
    base.filter (fun r => live.contains r.1)

theorem restore (xs full part i j) : (i,j) ∈ merge xs full part ↔
    (i ∈ xs ∧ (i,j) ∈ full) ∨ (i ∉ xs ∧ (i,j) ∈ part) := by
  by_cases h : i ∈ xs <;> simp [merge,h]

theorem count (op ss) : (targets op ss).length ≤ (ss.map fun s => s.gates.length).sum := by
  induction ss with
  | nil => simp [targets]
  | cons s ss ih =>
    simp only [targets,List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons] at ih ⊢
    apply Nat.add_le_add _ ih
    rw [extra,List.length_map]
    exact List.length_filter_le ..

theorem work (g pc op ss) :
    (scanFrom g pc).pops + (walk g [] (targets op ss)).pops ≤
      3 * g.length + (ss.map fun s => s.gates.length).sum := by
  have first : (scanFrom g pc).pops ≤ 2 * g.length := per_op _ _
  have second := linear g (targets op ss)
  have := count op ss
  omega

end Fresh.ScriptTransfer
