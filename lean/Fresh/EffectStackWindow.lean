import Fresh.EffectMachineCompile

/-! Array storage grows from the oldest frame to the newest. A window
    is a cursor into an immutable array. Cutting or joining adjacent
    windows changes bounds only, including after a second capture. -/
namespace Fresh.Effect.Branch.Machine.Seg
variable {α : Type}

structure Window (α : Type) where
  data : Array α
  lo : Nat
  hi : Nat

namespace Window

def full (a : Array α) : Window α := ⟨a,0,a.size⟩

def size (w : Window α) := min w.hi w.data.size - w.lo

def view (w : Window α) := (w.data.toList.drop w.lo).take w.size

theorem full_view (a : Array α) : (full a).view = a.toList := by
  simp [view,full,size]
  exact List.take_length (l := a.toList)

theorem length (w : Window α) : w.view.length = w.size := by
  simp only [view,List.length_take,List.length_drop,Array.length_toList,size]
  omega

def lower (w : Window α) (k : Nat) : Window α :=
  {w with hi := w.lo + min k w.size}

def upper (w : Window α) (k : Nat) : Window α :=
  {w with lo := w.lo + k}

theorem lower_view (w : Window α) (k) : (w.lower k).view = w.view.take k := by
  simp only [view,lower,size,List.take_take]
  congr 1
  omega

theorem upper_view (w : Window α) (k) : (w.upper k).view = w.view.drop k := by
  -- Prove the slice identity structurally to avoid classical choice
  -- in the library's general drop_take lemma.
  have slice (xs : List α) (i j : Nat) : (xs.take j).drop i = (xs.drop i).take (j-i) := by
    induction i generalizing xs j with
    | zero => simp
    | succ i ih =>
      cases j with
      | zero => simp
      | succ j => cases xs <;> simp [ih]
  simp only [view,upper,size,slice,List.drop_drop,Nat.sub_sub]

theorem rejoin (w : Window α) (k) :
    (w.lower k).view ++ (w.upper k).view = w.view := by
  rw [lower_view,upper_view,List.take_append_drop]

/-- An implementation can coalesce successive captures from the
    same backing array without comparing any frame. -/
theorem adjacent (a : Array α) {lo mid hi : Nat} (l : lo ≤ mid) (h : mid ≤ hi) :
    (Window.mk a lo mid).view ++ (Window.mk a mid hi).view = (Window.mk a lo hi).view := by
  let w := Window.mk a lo hi
  have eq : (w.lower (mid-lo)).view = (Window.mk a lo mid).view := by
    simp only [w,view,lower,size]
    congr 1
    omega
  simpa only [eq,upper,w,Nat.add_sub_of_le l] using w.rejoin (mid-lo)

def last (w : Window α) (h : 0 < w.size) : α :=
  w.data[w.lo + (w.size-1)]'(by unfold size at *; omega)

theorem split_last (w : Window α) (h : 0 < w.size) :
    (w.lower (w.size-1)).view ++ [w.last h] = w.view := by
  have eq : w.view[w.size-1]? = some (w.last h) := by
    rw [view,List.getElem?_take,ite_eq_left (by omega),List.getElem?_drop,
      Array.getElem?_toList]
    exact Array.getElem?_eq_getElem _
  rw [lower_view,← Option.toList_some,← eq,← List.take_add_one,Nat.sub_add_cancel h,
    ← w.length,List.take_length]

theorem upper_last (w : Window α) (h : 0 < w.size) :
    (w.upper (w.size-1)).view = [w.last h] := by
  exact List.append_cancel_left ((w.rejoin (w.size-1)).trans (w.split_last h).symm)

end Window
end Fresh.Effect.Branch.Machine.Seg
