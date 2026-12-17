import Yulang.Exposure
import Yulang.WeakExecution

/-!
# All exposed receivers before the two bounds passes

Each of the two weak display roles owns one bit. The two walks may
share every site. The reference set is defined by paths in the former
interface, not by the new queue or its marks.
-/
namespace Yulang.UnifiedInference.SccProjection.Exposure

open WeakDisplays (Demands Role)
abbrev Pair := BitVec 2

def slot : Role → Nat
  | .display => 0
  | .debug => 1

def bit : Role → Pair
  | .display => 1
  | .debug => 2

def given (d : Demands) : Role → List Nat
  | .display => d.display
  | .debug => d.debug

def mark (t : Array Pair) (r : Role) (ids : List Nat) :=
   ids.foldl (fun a i => a.modify i (· ||| bit r)) t

theorem mark_size (t : Array Pair) (r : Role) (ids : List Nat) :
    (mark t r ids).size = t.size := by
  induction ids generalizing t with
  | nil => rfl
  | cons i ids ih =>
    change (mark (t.modify i (· ||| bit r)) r ids).size = _
    rw [ih, Array.size_modify]

theorem mark_iff (t : Array Pair) (r s : Role) (ids : List Nat) {i : Nat}
    (lt : i < t.size) :
    (Packed.read (mark t r ids) i).getLsbD (slot s) ↔
      (Packed.read t i).getLsbD (slot s) ∨ r = s ∧ i ∈ ids := by
  induction ids generalizing t with
  | nil => simp [mark]
  | cons j ids ih =>
    change (Packed.read (mark (t.modify j (· ||| bit r)) r ids) i).getLsbD (slot s) ↔ _
    rw [ih _ (by simpa)]
    by_cases h : j = i
    · subst j
      simp only [Packed.read,Array.getElem?_modify,ite_true]
      cases r <;> cases s <;> simp [lt,bit,slot]
    · simp [Packed.read,Array.getElem?_modify,h,Ne.symm h]

def roots (g : Layout) (d : Demands) :=
  mark (mark (Array.replicate g.size 0) .display d.display) .debug d.debug

theorem roots_iff (g : Layout) (d : Demands) (r : Role) {i : Nat} (lt : i < g.size) :
    (Packed.read (roots g d) i).getLsbD (slot r) ↔ i ∈ given d r := by
  unfold roots
  rw [mark_iff _ _ _ _ (by simpa [mark_size]),mark_iff _ _ _ _ (by simpa)]
  cases r <;> simp [Packed.read,lt,given]

def seed (a : Array Pair) (i : Nat) : Pair :=
  match unpack i with
  | .inspect (j,true) => Packed.read a j
  | _ => 0

def run (g : Layout) (d : Demands) := Packed.solve (expanded g) (seed (roots g d))

def IsVisible (g : Layout) (d : Demands) (r : Role) (x : Position) :=
   ∃ i, i < g.size ∧ i ∈ given d r ∧
      BoundaryShape.Path (BoundaryShape.InterfaceEdge (reference g)) (i,true) x

variable {g : Layout}

theorem has_root (ok : Valid g) (d : Demands) (r : Role) (x : Position) :
    (Packed.read (run g d).table (key (.inspect x))).getLsbD (slot r) ↔ IsVisible g d r x := by
  rw [run,Packed.solve_iff (expanded_bounded ok)]
  constructor
  · rintro ⟨i,h,v,p⟩
    rw [← key_unpack i] at h p
    rw [size,key_lt] at h
    unfold seed at v
    cases e : unpack i with
    | follow j => simp [e] at v
    | inspect y =>
      rcases y with ⟨j,_|_⟩
      · simp [e] at v
      · rw [e] at h p v
        exact ⟨j,h,(roots_iff g d r h).mp v,(interface_iff ok _ _).mp p⟩
  · rintro ⟨i,lt,mem,p⟩
    exact ⟨key (.inspect (i,true)),by simpa [index] using lt,
      by simpa [seed] using (roots_iff g d r lt).mpr mem,(interface_iff ok _ _).mpr p⟩

def candidate (g : Layout) (i : Nat) : Bool :=
  match (read g i).shape with
  | .atom | .arrow .. => true
  | _ => false

def project (g : Layout) (a : Array Pair) (r : Role) :=
  (List.range g.size).filter fun i =>
    candidate g i &&
    ((Packed.read a (key (.inspect (i,true)))).getLsbD (slot r) ||
     (Packed.read a (key (.inspect (i,false)))).getLsbD (slot r))

def outputs (g : Layout) (a : Array Pair) : Demands :=
  ⟨project g a .display, project g a .debug⟩

def Selected (g : Layout) (d : Demands) (r : Role) (i : Nat) :=
  i < g.size ∧ candidate g i ∧ ∃ pos, IsVisible g d r (i,pos)

theorem selected_iff (ok : Valid g) (d : Demands) (r : Role) (i : Nat) :
    i ∈ given (outputs g (run g d).table) r ↔ Selected g d r i := by
  cases r <;> simp [given,outputs,project,has_root ok,Selected,Bool.exists_bool] <;> grind

theorem cost (ok : Valid g) (d : Demands) :
    ∃ m, m ≤ 3*g.size + 2*Local.arcCount (expanded g) ∧
      Packed.Finishes (expanded g)
        (Packed.initial (expanded g) (seed (roots g d))) m (run g d) := by
  simpa only [size,run] using Packed.linear (expanded_bounded ok) (seed (roots g d))

end Yulang.UnifiedInference.SccProjection.Exposure
