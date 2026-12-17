import Yulang.WindowByteEager
import Yulang.RustVisibility
import Yulang.CallbackDenial
import Std.Data.TreeMap

/-!
# Sparse signed coordinates for dispatch

The table starts empty in the native machine. No assumption about the sign
of a coordinate, the number of crossings, or distinct owners is used in
the simulation. Every nonzero integer is stored, including release debt.
The representation invariant is maintained by the update itself.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing

open RustVisibility (Guard)
open Directed (Occurrence Capturable)
open OperationalTyping (Boundary)

variable {n : Nat} {Key : Type}

/-- The bytecode's operations are pairs. A permission checks the parent.
The catch test below checks the entire key. -/
def permission (g : CallbackDenial.Grant) (k : Nat × Nat) := CallbackDenial.allows k.1 g

theorem parent_only (g : CallbackDenial.Grant) (p op other : Nat) :
    permission g (p,op) = permission g (p,other) := rfl

theorem permission_cases (k : Nat × Nat) (ids : List Nat) :
    permission (some []) k = false ∧ permission none k = true ∧
    permission (some ids) k = ids.contains k.1 := ⟨rfl,rfl,rfl⟩

inductive Sign where
  | protect
  | release

def Sign.delta : Sign → Int
  | .protect => 1
  | .release => -1

theorem Sign.nonzero (a : Sign) : a.delta ≠ 0 := by cases a <;> decide

/-- The three guards are also inputs to the Rust emitter. -/
def adjust : Guard 1 := .neg (.input 0)
def clear : Guard 1 := .input 0
def hit : Guard 2 := .both (.input 0) (.input 1)

def change (a : Sign) : Option Int → Option Int
  | none => some a.delta
  | some z => if clear.eval #v[decide (z + a.delta = 0)] then none else some (z + a.delta)

theorem change_value (a : Sign) (old : Option Int) :
    (change a old).getD 0 = old.getD 0 + a.delta := by
  cases old with
  | none => simp [change]
  | some z =>
    have test (b : Bool) : clear.eval #v[b] = b := rfl
    simp only [change,test,decide_eq_true_eq,Option.getD_some]
    split
    · next eq => rw [eq]; rfl
    · rfl

theorem change_live (a : Sign) (old : Option Int) : change a old ≠ some 0 := by
  cases old with
  | none => exact fun h => a.nonzero (Option.some.inj h)
  | some z =>
    have test (b : Bool) : clear.eval #v[b] = b := rfl
    simp only [change,test,decide_eq_true_eq]
    split <;> simp_all

structure Mark (n : Nat) (Key : Type) where
  key : Key
  weights : Std.TreeMap (Fin n) Int

def Mark.live (m : Mark n Key) := ∀ i : Fin n, m.weights[i]? ≠ some 0

def Mark.read (m : Mark n Key) : Occurrence n Key :=
  ⟨m.key,fun i => m.weights[i]?.getD 0⟩

def zero (key : Key) : Mark n Key := ⟨key,∅⟩

theorem zero_live (key : Key) : (zero (n := n) key).live := by
  simp [zero,Mark.live]

theorem zero_eq (key : Key) : (zero (n := n) key).read = Directed.raw key := by
  refine Occurrence.ext rfl ?_
  intro i
  simp [Mark.read,zero,Directed.raw]

def Mark.move (m : Mark n Key) (a : Sign) (i : Fin n) (allowed : Key → Bool) : Mark n Key :=
  if adjust.eval #v[allowed m.key] then
    {m with weights := m.weights.alter i (change a)}
  else m

theorem Mark.move_live {m : Mark n Key} (h : m.live) (a : Sign)
    (i : Fin n) (allowed : Key → Bool) : (m.move a i allowed).live := by
  intro j
  unfold move
  split
  · rw [Std.TreeMap.getElem?_alter]
    split
    · exact change_live _ _
    · exact h j
  · exact h j

theorem Mark.move_eq (m : Mark n Key) (a : Sign) (i : Fin n) (allowed : Key → Bool) :
    (m.move a i allowed).read = Directed.shift i allowed a.delta m.read := by
  have tst (b : Bool) : adjust.eval #v[b] = !b := rfl
  simp only [move,tst]
  split
  next deny =>
    simp at deny
    refine Occurrence.ext rfl ?_
    intro j
    by_cases eq : i = j
    · subst j
      simp [read,Directed.shift,deny,change_value]
    · simp [read,Directed.shift,Std.TreeMap.getElem?_alter,eq,Ne.symm eq]
  next allow =>
    simp at allow
    refine Occurrence.ext rfl ?_
    intro j
    simp [read,Directed.shift,allow]

def Mark.cross (m : Mark n Key) : Boundary n Key → Mark n Key
  | .protect i p => m.move .protect i p
  | .release i p => m.move .release i p

theorem Mark.cross_eq (m : Mark n Key) (b : Boundary n Key) :
    (m.cross b).read = b.transform m.read := by
  cases b <;> rw [cross,move_eq] <;> rfl

theorem Mark.cross_live {m : Mark n Key} (h : m.live) (b : Boundary n Key) :
    (m.cross b).live := by
  cases b <;> exact move_live h _ _ _

/-- A concrete permission affects the parent component only. The
observation still identifies the entire operation, even when crossing
the same coordinate with a different grant later on. -/
theorem Mark.parent (m : Mark n (Nat × Nat)) (a : Sign) (i j : Fin n)
    (g : CallbackDenial.Grant) :
    let after := m.move a i (permission g)
    after.read.key = m.key ∧
    after.read.weights j = m.read.weights j +
      if j = i ∧ CallbackDenial.allows m.key.1 g = false then a.delta else 0 := by
  dsimp only
  rw [move_eq]
  constructor
  · rfl
  · by_cases h : j = i ∧ CallbackDenial.allows m.key.1 g = false
    · rw [ite_eq_left h]
      exact ite_eq_left h
    · rw [ite_eq_right h,Int.add_zero]
      exact ite_eq_right h

theorem Mark.empty {m : Mark n Key} (h : m.live) :
    m.weights.isEmpty = true ↔ ∀ i, m.read.weights i = 0 := by
  rw [Std.TreeMap.isEmpty_iff_forall_not_mem]
  constructor
  · intro absent i
    simp [read,Std.TreeMap.getElem?_eq_none (absent i)]
  · intro z i mem
    have found := Std.TreeMap.mem_iff_isSome_getElem?.mp mem
    have eq := z i
    cases e : m.weights[i]? with
    | none => simp [e] at found
    | some val =>
      simp only [read,e,Option.getD_some] at eq
      exact h i (by rw [e,eq])

def Mark.catches [DecidableEq Key] (m : Mark n Key) (k : Key) : Bool :=
  hit.eval #v[decide (k = m.key),m.weights.isEmpty]

theorem Mark.catches_eq [DecidableEq Key] {m : Mark n Key} (h : m.live) (k : Key) :
    m.catches k = true ↔ Capturable [k] m.read := by
  have tst (a b : Bool) : hit.eval #v[a,b] = (a && b) := rfl
  simp only [catches,tst,Bool.and_eq_true,decide_eq_true_eq,empty h,
    Capturable,List.mem_singleton]
  exact and_congr eq_comm Iff.rfl

/-- The same physical owner may cross distinct coordinates. The sum
of the two weights is zero in either case. Only a matching coordinate
cancels the debt. -/
theorem cancel_iff [DecidableEq Key] (key : Key) (i j : Fin n) :
    let first := (zero key).move .release i Directed.allowNone
    (first.move .protect j Directed.allowNone).catches key = true ↔ i = j := by
  dsimp only
  have live := Mark.move_live (zero_live (n := n) key) .release i Directed.allowNone
  rw [Mark.catches_eq (Mark.move_live live _ _ _),Mark.move_eq,Mark.move_eq,zero_eq]
  constructor
  · intro h
    by_cases ne : i = j
    · exact ne
    have atI := h.2 i
    simp [Directed.shift,Directed.allowNone,Directed.raw,ne,Sign.delta] at atI
  · rintro rfl
    constructor
    · exact List.mem_cons_self ..
    · intro k
      by_cases e : k = i <;> simp [Directed.shift,Directed.allowNone,Directed.raw,e,Sign.delta]

/-- Construct a sparse witness for *any* starting occurrence. This
enumeration is used only to state the unrestricted correspondence.
The executable entry starts directly at `zero`. -/
private def encode (w : Fin n → Int) : List (Fin n) → Std.TreeMap (Fin n) Int
  | [] => ∅
  | i :: is =>
    let rest := encode w is
    if w i = 0 then rest else rest.insert i (w i)

private theorem encode_eq (w : Fin n → Int) (is : List (Fin n)) (j : Fin n) :
    (encode w is)[j]? = if j ∈ is ∧ w j ≠ 0 then some (w j) else none := by
  induction is with
  | nil => simp [encode]
  | cons i is ih =>
    by_cases eq : i = j
    · subst j
      by_cases e : w i = 0 <;> simp [encode,e,ih]
    · by_cases e : w i = 0 <;>
        simp [encode,e,Std.TreeMap.getElem?_insert,ih,eq,Ne.symm eq]

def pack (m : Occurrence n Key) : Mark n Key := ⟨m.key,encode m.weights (List.finRange n)⟩

theorem pack_live (m : Occurrence n Key) : (pack m).live := by
  intro i
  simp [pack,encode_eq]

theorem pack_eq (m : Occurrence n Key) : (pack m).read = m := by
  refine Occurrence.ext rfl ?_
  intro i
  by_cases eq : m.weights i = 0 <;> simp [Mark.read,pack,encode_eq,eq]

theorem pack_zero (key : Key) :
    pack (Directed.raw (n := n) key) = zero key := by
  have empty (is : List (Fin n)) : encode (fun _ => 0) is = ∅ := by
    induction is with
    | nil => rfl
    | cons i is ih => simp [encode,ih]
  simp [pack,Directed.raw,empty,zero]

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical.Routing
