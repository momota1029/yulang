import Fresh.ScriptHandler

/-! Parallel argument passing on the back edge of a tail call.
    Registers are shared with the caller's live environment. Sources
    may overlap destinations and can be read more than once. -/
namespace Fresh.ScriptTail
open ScriptHandler

variable {α : Type}
abbrev Move := Nat × Nat

def stage (r : Cells α) (args : List Move) :=
  args.map fun a => (a.1,r a.2)

def transfer (r : Cells α) (args : List Move) := writes r (stage r args)

theorem outside (r : Cells α) (ws : List (Nat × α)) (i : Nat)
    (miss : i ∉ ws.map Prod.fst) : writes r ws i = r i := by
  induction ws generalizing r with
  | nil => rfl
  | cons a tail ih =>
    obtain ⟨j,x⟩ := a
    simp only [List.map_cons,List.mem_cons,not_or] at miss
    rw [writes,ih _ miss.2]
    simp [miss.1]

theorem install (r : Cells α) (ws : List (Nat × α))
    (unique : (ws.map Prod.fst).Nodup) (i : Nat) (x : α) (m : (i,x) ∈ ws) :
    writes r ws i = x := by
  induction ws generalizing r with
  | nil => cases m
  | cons a tail ih =>
    obtain ⟨j,y⟩ := a
    have h := List.nodup_cons.mp unique
    rw [writes]
    rcases List.mem_cons.mp m with eq | mem
    · cases eq
      rw [outside _ _ _ h.1]
      simp
    · exact ih _ h.2 mem

theorem parallel (r : Cells α) (args : List Move)
    (unique : (args.map Prod.fst).Nodup) :
    (∀ i j, (i,j) ∈ args → transfer r args i = r j) ∧
    (∀ i, i ∉ args.map Prod.fst → transfer r args i = r i) := by
  have keys : (stage r args).map Prod.fst = args.map Prod.fst := by
    simp [stage,Function.comp_def]
  constructor
  · intro i j mem
    exact install r _ (keys.symm ▸ unique) i _ (List.mem_map.mpr ⟨(i,j),mem,rfl⟩)
  · intro i miss
    exact outside _ _ _ (by rw [keys]; exact miss)

/-- Swapping two suspended computations on a back edge does not
    overwrite the second argument with the first. -/
theorem rotate (r : Cells α) (l h k : Nat) (ne : l ≠ h) :
    let next := transfer r [(l,h),(h,k)]
    next l = r h ∧ next h = r k := by
  have a := (parallel r [(l,h),(h,k)] (by simp [ne])).1
  exact ⟨a l h (by simp), a h k (by simp)⟩

/-- Each argument has a separate temporary slot. Count the transfer
    instructions only, excluding evaluation of the arguments. -/
inductive Instruction where
  | save (src : Nat)
  | put (dst : Nat)
  | jump (pc : Nat)

def emit (args : List Move) (pc : Nat) : List Instruction :=
  args.map (fun a => .save a.2) ++ args.map (fun a => .put a.1) ++ [.jump pc]

theorem cost (args : List Move) (pc : Nat) :
    (emit args pc).length = 2 * args.length + 1 := by
  simp [emit,Nat.two_mul,Nat.add_assoc]

end Fresh.ScriptTail
