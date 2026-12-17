import Yulang.RequestCrossing

/-!
Activation-specific visibility in the VM. A new send borrows its immutable
mask. Only a real edit needs the local vector. A caller or resumer can reuse
the same static sites, so replace, rather than accumulate, those decisions.

`advance_exact` proves equality including ordering and duplicates for every
input. The scratch vector and the temporary cells of a second shot are private.
-/
namespace Yulang.ActivationMask

open RequestCrossing (State Frame Boundary Intervening Clause)
open RustVisibility (checkBlock)

inductive Mask where
  | shared (initial : List Nat)
  | edited (current : List Nat)

def read : Mask → List Nat
  | .shared xs | .edited xs => xs

def insert (m : Mask) (i : Nat) : Mask :=
  if (read m).contains i then m else .edited (read m ++ [i])

def forget (m : Mask) (ids : List Nat) : Mask :=
  if (read m).any (fun i => ids.contains i) then
    .edited ((read m).filter fun i => !ids.contains i)
  else m

/-- The two loops read the original interval. They never build a
list of intermediate permissions. -/
def resuming (m : Mask) (owner : Nat) (guards : List Nat) (bs : List Intervening) : Mask :=
  let denied := (read m).contains owner
  let clean := forget m (bs.map Prod.fst)
  if denied then bs.foldl (fun cur b =>
    if checkBlock b.2 guards then insert cur b.1 else cur) clean
  else clean

def finish (m : Mask) (op : Nat) (hidden : List (Nat × Nat)) : Mask :=
  hidden.foldl (fun cur h => if h.1 == op then insert cur h.2 else cur) m

structure Local where
  mask : Mask
  guards : List Nat
  installed : List CallbackDenial.Installation

def state (x : Local) : State := ⟨read x.mask, x.guards, x.installed⟩

def crossing (op owner : Nat) (s : Local) : Boundary → Local
  | .plain => s
  | .resume between => { s with mask := resuming s.mask owner s.guards between }
  | .invoke between caller protections =>
    let denied := (read s.mask).contains owner
    let (openHere, installed) := if denied then CallbackDenial.cross owner caller s.installed
                                else (true,s.installed)
    let mask := if openHere then forget s.mask between else between.foldl insert s.mask
    ⟨mask, RequestCrossing.guardsAt op protections s.guards, installed⟩

def advance (op : Nat) (s : Local) (f : Frame) : Local :=
  match f.mode with
  | .shallow hidden b =>
    let u := crossing op f.owner s b
    { u with mask := finish u.mask op hidden }
  | _ => s

theorem insert_read (m : Mask) (i : Nat) :
    read (insert m i) = if (read m).contains i then read m else read m ++ [i] := by
  unfold insert
  split <;> rfl

theorem forget_read (m : Mask) (ids : List Nat) :
    read (forget m ids) = ((read m).filter fun i => !ids.contains i) := by
  unfold forget
  split
  · rfl
  next h =>
    symm
    apply List.filter_eq_self.mpr
    intro a mem
    change (!((ids.contains a))) = true
    rw [Bool.not_eq_true']
    exact Bool.eq_false_iff.mpr (fun yes => h (List.any_eq_true.mpr ⟨a,mem,yes⟩))

theorem disjoint (m : Mask) (ids : List Nat) (untouched : ∀ i ∈ read m, i ∉ ids) :
    forget m ids = m := by
  unfold forget
  apply ite_eq_right
  simpa [List.any_eq_true] using untouched

theorem insert_all (m : Mask) (ids : List Nat) :
    read (ids.foldl insert m) = RequestCrossing.add (read m) ids := by
  induction ids generalizing m with
  | nil => rfl
  | cons i ids ih => rw [List.foldl_cons, ih, insert_read]; rfl

theorem mask_if (m : Mask) (xs : List α) (key : α → Nat) (test : α → Bool) :
    read (xs.foldl (fun cur x => if test x then insert cur (key x) else cur) m) =
      RequestCrossing.add (read m) (xs.filterMap fun x => if test x then some (key x) else none) := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    cases h : test x <;> simp only [List.foldl_cons,h,List.filterMap_cons,
      Bool.false_eq_true, ite_false, ite_true, ih, insert_read] <;> rfl

theorem resuming_read (op owner : Nat) (s : Local) (bs : List Intervening) :
    read (resuming s.mask owner s.guards bs) =
      (RequestCrossing.update op owner (state s) (.resume bs)).hidden := by
  cases h : (read s.mask).contains owner <;>
    simp only [resuming, RequestCrossing.update, state, h, Bool.false_eq_true,
      ite_true, ite_false]
  · exact forget_read _ _
  · rw [mask_if _ _ Prod.fst (fun b => checkBlock b.2 s.guards), forget_read]; rfl

theorem crossing_exact (op owner : Nat) (s : Local) (b : Boundary) :
    state (crossing op owner s b) = RequestCrossing.update op owner (state s) b := by
  cases b with
  | plain => rfl
  | resume bs =>
    have h := resuming_read op owner s bs
    simp only [state, crossing, h]
    cases e : (read s.mask).contains owner <;>
      simp only [RequestCrossing.update, e, Bool.false_eq_true, ite_true, ite_false]
  | invoke between win ps =>
    cases h : (read s.mask).contains owner <;>
      simp only [crossing, RequestCrossing.update, state, h, Bool.false_eq_true,
        ite_false, ite_true]
    · rw [forget_read]
    · by_cases k : (CallbackDenial.cross owner win s.installed).1 = true
      · simp only [k, ite_true, forget_read]
      · simp only [k, Bool.false_eq_true, ite_false, insert_all]

theorem finish_read (m : Mask) (op : Nat) (hidden : List (Nat × Nat)) :
    read (finish m op hidden) = RequestCrossing.add (read m) (RequestCrossing.conceal op hidden) :=
  mask_if m hidden Prod.snd (fun e => e.1 == op)

theorem advance_exact (op : Nat) (s : Local) (f : Frame) :
    state (advance op s f) = RequestCrossing.advance op (state s) f := by
  cases h : f.mode with
  | idle | active => simp [advance, RequestCrossing.advance, h]
  | shallow hidden b =>
    simp only [advance, RequestCrossing.advance, h, ← crossing_exact]
    simp only [state, finish_read]

end Yulang.ActivationMask
