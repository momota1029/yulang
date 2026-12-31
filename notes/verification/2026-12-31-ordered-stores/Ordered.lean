import Std

/-! Addresses include the identity of the cell, independent of shared storage.
    The list at a load is the prefix visible to that name. -/
namespace Yulang.LoopMemory.Ordered

abbrev Address := Nat × Nat
abbrev Bank := Address → Int64
abbrev Store := Address × Int64

def write (b : Bank) (s : Store) : Bank := fun a => if a = s.1 then s.2 else b a

def forward (a : Address) (old : Int64) (visible : List Store) :=
  visible.foldl (fun x s => if a = s.1 then s.2 else x) old

theorem read (a : Address) (b : Bank) (visible : List Store) :
    forward a (b a) visible = (visible.foldl write b) a := by
  induction visible generalizing b with
  | nil => rfl
  | cons s ss ih => exact ih (write b s)

theorem latest (a : Address) (x : Int64) (old : Int64) (before after : List Store) :
    forward a old (before ++ (a, x) :: after) = forward a x after := by
  simp [forward, List.foldl_append]

def run (ok : Store → Bool) (b : Bank) : List Store → Option Bank
  | [] => some b
  | s :: ss => if ok s then run ok (write b s) ss else none

theorem preflight (ok : Store → Bool) (b : Bank) (ss : List Store) :
    run ok b ss = if ss.all ok then some (ss.foldl write b) else none := by
  induction ss generalizing b with
  | nil => rfl
  | cons s ss ih =>
    rw [run, List.all_cons, List.foldl_cons, ih]
    by_cases h : ok s = true
    · rw [ite_eq_left h, h, Bool.true_and]
    · rw [ite_eq_right h, Bool.eq_false_iff.mpr h, Bool.false_and]; rfl

theorem reuse (checked : Int64 → Int64 → Option Int64) (x y : Int64)
    (next : Int64 → Int64 → Option Int64) :
    (checked x y).bind (fun a => (checked x y).bind (next a)) =
    (checked x y).bind (fun a => next a a) := by
  cases checked x y <;> rfl

#print axioms reuse
#print axioms read
#print axioms latest
#print axioms preflight
end Yulang.LoopMemory.Ordered
