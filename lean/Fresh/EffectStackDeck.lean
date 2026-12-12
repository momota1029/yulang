import Fresh.EffectStackWindow

/-! A fresh array is the only writable part of the running stack.
    Captures are outermost first, the active stack is innermost first.
    Restoring a capture reverses descriptors, never the arrays. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {α : Type}

abbrev Saved (α : Type) := List (Window α)

def saved (r : Saved α) := r.flatMap Window.view
def pending (r : Saved α) := r.flatMap fun w => w.view.reverse

structure Deck (α : Type) where
  fresh : Array α := #[]
  old : Saved α := []

namespace Deck

def view (d : Deck α) := d.fresh.toList.reverse ++ pending d.old

def push (d : Deck α) (a : α) := {d with fresh := d.fresh.push a}

def freeze (d : Deck α) :=
  if d.fresh.isEmpty then d.old else Window.full d.fresh :: d.old

def restore (d : Deck α) (r : Saved α) : Deck α :=
  { old := r.reverseAux d.freeze }

theorem empty_view : ({} : Deck α).view = [] := rfl

theorem push_view (d : Deck α) (a) : (d.push a).view = a :: d.view := by
  simp [view,push]

theorem freeze_view (d : Deck α) : pending d.freeze = d.view := by
  unfold freeze
  split
  · rename_i e
    simp [view,Array.isEmpty_iff.mp e]
  · simp [pending,view,Window.full_view]

theorem prepend (r s : Saved α) :
    pending (r.reverseAux s) = (saved r).reverse ++ pending s := by
  induction r generalizing s with
  | nil => rfl
  | cons a r ih =>
    rw [List.reverseAux,ih]
    simp [pending,saved]

theorem restore_view (d : Deck α) (r) :
    (d.restore r).view = (saved r).reverse ++ d.view := by
  simp only [restore,view,Array.toList_empty,List.reverse_nil,List.nil_append,prepend,freeze_view]

/-- Number of descriptors installed. This is independent of the
    number of frames behind the descriptors or the depth below them. -/
theorem restore_count (d : Deck α) (r) :
    (d.restore r).old.length = r.length + d.freeze.length ∧
      (d.restore r).fresh = #[] := by
  refine ⟨?_,rfl⟩
  simp [restore,List.reverseAux_eq]

/-- The returned window contains exactly the borrowed frame. Adjacent
    windows may be joined by Window.adjacent during forwarding. -/
def takeOld : Saved α → Option (α × Window α × Deck α)
  | [] => none
  | w :: ws =>
    if h : 0 < w.size then
      let i := w.size-1
      let tail := if i = 0 then ws else w.lower i :: ws
      some (w.last h,w.upper i,{old := tail})
    else takeOld ws

theorem takeOld_view (r : Saved α) :
    match takeOld r with
    | none => pending r = []
    | some (a,w,d) => pending r = a :: d.view ∧ w.view = [a] := by
  induction r with
  | nil => rfl
  | cons w ws ih =>
    have eq : pending (w :: ws) = w.view.reverse ++ pending ws := rfl
    rw [takeOld,eq]
    by_cases h : 0 < w.size
    · simp only [h,↓reduceDIte]
      refine ⟨?_,w.upper_last h⟩
      rw [← w.split_last h,List.reverse_append]
      simp only [List.reverse_singleton,List.cons_append,List.nil_append,view,
        List.reverse_nil]
      split
      next e => simp [e,Window.lower_view]
      next => rfl
    · simp only [h,↓reduceDIte]
      have no : w.view = [] := List.length_eq_zero_iff.mp (by rw [w.length]; omega)
      simpa only [no,List.reverse_nil,List.nil_append] using ih

def take (d : Deck α) := takeOld d.freeze

theorem take_view (d : Deck α) :
    match d.take with
    | none => d.view = []
    | some (a,w,t) => d.view = a :: t.view ∧ w.view = [a] := by
  simpa only [take,freeze_view] using takeOld_view d.freeze

/-- A normal return can reuse the private array immediately. -/
def pop (d : Deck α) : Option (α × Deck α) :=
  match d.fresh.back? with
  | some x => some (x,{d with fresh := d.fresh.pop})
  | none => (takeOld d.old).map fun (x,_,tail) => (x,tail)

theorem pop_view (d : Deck α) :
    match d.pop with
    | none => d.view = []
    | some (a,t) => d.view = a :: t.view := by
  rw [pop,← Array.getLast?_toList]
  cases e : d.fresh.toList.getLast? with
  | some x =>
    obtain ⟨ys,h⟩ := List.getLast?_eq_some_iff.mp e
    simp [view,Array.toList_pop,h]
  | none =>
    have h := List.getLast?_eq_none_iff.mp e
    have exactOld := takeOld_view d.old
    cases eq : takeOld d.old with
    | none =>
      rw [eq] at exactOld
      simp [view,h,show pending d.old = [] from exactOld]
    | some part =>
      obtain ⟨a,w,t⟩ := part
      rw [eq] at exactOld
      simp only [view,h,List.reverse_nil,List.nil_append,exactOld.1]
      rfl

end Deck
end Fresh.Effect.Branch.Machine.Seg
