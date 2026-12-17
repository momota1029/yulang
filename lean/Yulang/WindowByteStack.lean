
/-!
# Allocation windows used by `effect/stack.rs`

An active stack has a private buffer and an array of older descriptors.
A snapshot is a persistent list of descriptors, ordered outermost first.
Restoring a snapshot freezes the private buffer even for an empty snapshot.
The next push therefore *can* add a seam. No operation here joins arrays.

A descriptor carries an immutable array and two endpoints. Bounds and
the shape of each live slice are proved separately so that descriptors
can occur inside recursively defined closures. Empty or invalid arrays
need no default value of the frame type.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Storage

structure Window (α : Type) where
  frames : Array α
  lo : Nat
  hi : Nat

abbrev Saved (α : Type) := List (Window α)

structure Stack (α : Type) where
  fresh : Array α
  old : Array (Window α)

variable {α : Type}

def Window.first (w : Window α) := w.frames[w.lo]?

def Window.inside (w : Window α) (k : Saved α) : Saved α :=
  if w.hi - w.lo = 1 then k else {w with lo := w.lo+1} :: k

def Stack.empty : Stack α := ⟨#[],#[]⟩

def Stack.push (s : Stack α) (x : α) : Stack α :=
  {s with fresh := s.fresh.push x}

def Stack.seal (s : Stack α) : Option (Window α) :=
  if s.fresh.size = 0 then none else some ⟨s.fresh,0,s.fresh.size⟩

def Stack.freeze (s : Stack α) : Stack α :=
  match s.seal with
  | none => s
  | some w => ⟨#[], s.old.push w⟩

def Stack.delimiter (s : Stack α) (x : α) : Stack α :=
  s.freeze.push x

def Stack.restore (s : Stack α) (k : Saved α) : Stack α :=
  ⟨#[], s.freeze.old ++ k.toArray⟩

def Stack.cut (s : Stack α) : Option (Window α × Stack α) :=
  match s.seal with
  | some w => some (w,⟨#[],s.old⟩)
  | none => s.old.back?.map fun w => (w,⟨#[],s.old.pop⟩)

def Stack.pop (s : Stack α) : Option (α × Stack α) :=
  match s.fresh.back? with
  | some x => some (x,{s with fresh := s.fresh.pop})
  | none => do
    let w ← s.old.back?
    let i := w.hi-1
    let x ← w.frames[i]?
    let old := if i = w.lo then s.old.pop else s.old.pop.push {w with hi := i}
    pure (x,⟨#[],old⟩)

/-- Proof-only views. -/
def Window.cells (w : Window α) : List α :=
  (w.frames.toList.take w.hi).drop w.lo

def Window.Valid (shape : List α → Prop) (w : Window α) : Prop :=
  w.lo < w.hi ∧ w.hi ≤ w.frames.size ∧ shape w.cells

def saved (k : Saved α) := k.flatMap Window.cells

def Ready (shape : List α → Prop) (k : Saved α) := ∀ w ∈ k, w.Valid shape

def Stack.parts (s : Stack α) : Saved α := s.old.toList ++ s.seal.toList

def Stack.cells (s : Stack α) := saved s.parts

def Stack.Valid (shape : List α → Prop) (s : Stack α) := Ready shape s.parts

variable {shape : List α → Prop} {s t : Stack α} {w : Window α} {x : α} {k : Saved α}

theorem Window.head (h : w.Valid shape) :
    ∃ x xs, w.first = some x ∧ w.cells = x::xs ∧
      (∀ k : Saved α, saved (w.inside k) = xs ++ saved k) ∧
      (∀ {k : Saved α}, Ready shape k → shape xs → Ready shape (w.inside k)) := by
  obtain ⟨a,b,_⟩ := h
  have bound : w.lo < (w.frames.toList.take w.hi).length := by simp; omega
  refine ⟨_,_,?_,(List.getElem_cons_drop bound).symm,?_⟩
  · simp [first,Array.getElem?_eq_getElem (Nat.lt_of_lt_of_le a b)]
  · unfold inside
    split
    · have eq : (w.frames.toList.take w.hi).drop (w.lo+1) = [] := by
        apply List.drop_eq_nil_of_le
        simp
        omega
      simp [eq]
      exact fun {_} ok _ => ok
    · refine ⟨fun _ => rfl, ?_⟩
      intro k good tail g hg
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨by dsimp; omega,b,tail⟩
      · exact good g hg

theorem Stack.cells_eq (s : Stack α) :
    s.cells = saved s.old.toList ++ s.fresh.toList := by
  unfold cells parts Stack.seal saved
  split
  · have e : s.fresh = #[] := Array.size_eq_zero_iff.mp (by assumption)
    simp [e]
  · simp [Window.cells]
    rw [← Array.length_toList,List.take_length]

theorem Stack.empty_eq : (empty : Stack α).cells = [] := by simp [cells_eq,empty,saved]

theorem Stack.empty_valid (shape : List α → Prop) : Valid shape empty := by
  change ∀ w ∈ ([] : Saved α), w.Valid shape
  simp

theorem Stack.old_frozen (s : Stack α) :
    s.freeze.old.toList = s.parts := by
  unfold freeze parts
  cases s.seal <;> simp

theorem Stack.fresh_frozen (s : Stack α) :
    s.freeze.fresh = #[] := by
  unfold freeze Stack.seal
  split
  · rename_i h; split at h
    · exact Array.size_eq_zero_iff.mp (by assumption)
    · contradiction
  · rfl

theorem Stack.push_eq (s : Stack α) (x : α) :
    (s.push x).cells = s.cells ++ [x] := by
  simp [cells_eq,push]

theorem Stack.delimiter_eq (s : Stack α) (x : α) :
    (s.delimiter x).cells = s.cells ++ [x] := by
  rw [delimiter,push_eq,cells_eq,old_frozen,fresh_frozen]
  simp [cells]

theorem Stack.restore_parts (s : Stack α) (k : Saved α) :
    (s.restore k).parts = s.parts ++ k := by
  simp [restore,parts,Stack.seal,old_frozen]

theorem Stack.restore_eq (s : Stack α) (k : Saved α) :
    (s.restore k).cells = s.cells ++ saved k := by
  simp [cells,restore_parts,saved]

theorem Stack.ready (h : s.Valid shape) :
    Ready shape s.old.toList ∧
    (s.fresh.size ≠ 0 → shape s.fresh.toList) := by
  simp [Valid,Ready,parts,Stack.seal] at h
  exact ⟨fun w hw => h w (.inl (by simpa using hw)),by
    intro hne
    have ok := h ⟨s.fresh,0,s.fresh.size⟩ (.inr ⟨fun e => hne (Array.size_eq_zero_iff.mpr e),rfl⟩)
    simpa only [Window.cells,← Array.length_toList,List.take_length,List.drop_zero] using ok.2.2⟩

private theorem valid_push (a : Ready shape s.old.toList)
    (b : shape (s.fresh.toList ++ [x])) : (s.push x).Valid shape := by
  intro w mem
  simp [Stack.parts,Stack.seal,Stack.push] at mem
  rcases mem with mem | rfl
  · exact a _ (by simpa using mem)
  · refine ⟨by simp,by simp,?_⟩
    rw [← Array.size_push (xs := s.fresh) (v := x)]
    change shape (((s.fresh.push x).toList.take (s.fresh.push x).size).drop 0)
    rw [← Array.length_toList,List.take_length,List.drop_zero,Array.toList_push]; exact b

theorem Stack.push_valid (h : s.Valid shape)
    (start : shape [x]) (step : ∀ xs, shape xs → shape (xs ++ [x])) :
    (s.push x).Valid shape := by
  obtain ⟨a,b⟩ := ready h
  apply valid_push a
  by_cases e : s.fresh.size = 0
  · rw [Array.size_eq_zero_iff.mp e]; exact start
  · exact step _ (b e)

theorem Stack.delimiter_valid (h : s.Valid shape) (start : shape [x]) :
    (s.delimiter x).Valid shape :=
  valid_push (by rwa [old_frozen]) (by rw [fresh_frozen]; exact start)

theorem Stack.restore_valid (h : s.Valid shape) (saved : Ready shape k) :
    (s.restore k).Valid shape := by
  unfold Valid
  rw [restore_parts]
  intro w mem
  exact (List.mem_append.mp mem).elim (h _) (saved _)

private theorem back {β : Type} {a : Array β} {x : β} (eq : a.back? = some x) :
    a.toList = a.pop.toList ++ [x] := by
  rw [← Array.getLast?_toList,List.getLast?_eq_some_iff] at eq
  obtain ⟨ys,h⟩ := eq
  rw [Array.toList_pop,h,List.dropLast_concat]

theorem Stack.cut_none (h : s.cut = none) : s.parts = [] := by
  unfold cut at h
  cases e : s.seal <;> rw [e] at h
  · have empty : s.old = #[] := by simpa using h
    simp [parts,e,empty]
  · contradiction

theorem Stack.cut_some (h : s.cut = some (w,t)) : s.parts = t.parts ++ [w] := by
  unfold cut at h
  cases e : s.seal <;> rw [e] at h
  · obtain ⟨g,hg,h⟩ := Option.map_eq_some_iff.mp h
    cases h
    rw [parts,e,Option.toList_none,List.append_nil,back hg]
    simp [parts,Stack.seal]
  · cases h
    rw [parts,e]
    simp [parts,Stack.seal]

theorem Stack.cut_lt (h : s.cut = some (w,t)) : t.parts.length < s.parts.length := by
  rw [cut_some h,List.length_append]
  simp

theorem Stack.cut_valid (h : s.Valid shape) (c : s.cut = some (w,t)) :
    t.Valid shape ∧ w.Valid shape ∧ s.cells = t.cells ++ w.cells := by
  unfold Valid at h
  rw [cut_some c] at h
  refine ⟨fun g mem => h g (List.mem_append_left _ mem),h _ (by simp),?_⟩
  simp [cells,saved,cut_some c]

theorem Window.end_split (h : w.Valid shape) :
    ∃ x xs, w.frames[w.hi-1]? = some x ∧ w.cells = xs ++ [x] ∧
      (w.hi-1 = w.lo → xs = []) ∧
      (w.hi-1 ≠ w.lo → ({w with hi := w.hi-1}).cells = xs ∧
        (shape xs → ({w with hi := w.hi-1}).Valid shape)) := by
  obtain ⟨a,b,_⟩ := h
  have bound : w.hi-1 < w.frames.toList.length := by
    rw [Array.length_toList]; omega
  let short := {w with hi := w.hi-1}
  refine ⟨_,short.cells,by rw [← Array.getElem?_toList,List.getElem?_eq_getElem bound], ?_,?_,?_⟩
  · change (w.frames.toList.take w.hi).drop w.lo = _ ++ _
    conv => lhs; rw [show w.hi = w.hi-1+1 by omega,List.take_succ_eq_append_getElem bound,
      List.drop_append_of_le_length (by rw [List.length_take]; omega)]
    rfl
  · intro e
    apply List.drop_eq_nil_of_le
    rw [List.length_take]; dsimp [short]; omega
  · intro e
    exact ⟨rfl,fun good => ⟨by dsimp; omega,by dsimp; omega,good⟩⟩

/-- The frame removed by pop is the last live cell. In the old-array
case the prefix of the window still points at the *same* immutable
array, as witnessed by `Window.end_split`. -/
theorem Stack.pop_spec (h : s.Valid shape)
    (shorten : ∀ xs : List α, ∀ x, shape (xs ++ [x]) → shape xs) :
    match s.pop with
    | none => s.cells = []
    | some (x,t) => t.Valid shape ∧ s.cells = t.cells ++ [x] := by
  obtain ⟨a,b⟩ := ready h
  unfold pop
  cases fresh : s.fresh.back? with
  | some x =>
    rw [cells_eq,back fresh]
    refine ⟨?_,?_⟩
    · have xs := b (fun h => by rw [Array.size_eq_zero_iff.mp h] at fresh; contradiction)
      rw [back fresh] at xs
      intro w mem
      rw [parts] at mem
      rcases List.mem_append.mp mem with mem | mem
      · exact a _ mem
      · simp [Stack.seal] at mem
        obtain ⟨hne,rfl⟩ := mem
        refine ⟨by simp at hne ⊢;omega,by simp,?_⟩
        rw [← Array.size_pop (xs := s.fresh)]
        simp only [Window.cells,← Array.length_toList,List.take_length,List.drop_zero]
        exact shorten _ _ xs
    · simp [cells_eq]
  | none =>
    have empty := Array.back?_eq_none_iff.mp fresh
    rw [cells_eq,empty,Array.toList_empty,List.append_nil]
    cases e : s.old.back? with
    | none =>
      rw [Array.back?_eq_none_iff.mp e]
      rfl
    | some w =>
      rw [back e] at a ⊢
      have ok := a w (by simp)
      obtain ⟨x,xs,read,last,on,more⟩ := Window.end_split ok
      have good : shape xs := shorten xs x (last ▸ ok.2.2)
      have before : Ready shape s.old.pop.toList :=
        fun g hm => a g (List.mem_append_left _ hm)
      rw [show saved (s.old.pop.toList ++ [w]) =
          saved s.old.pop.toList ++ w.cells by simp [saved],last,← List.append_assoc]
      simp only [Option.bind_eq_bind,Option.bind,read,pure]
      split
      next eq =>
        rw [on eq,List.append_nil]
        refine ⟨?_,?_⟩
        · simpa [Valid,parts,Stack.seal] using before
        · simp [cells_eq]
      next eq =>
        obtain ⟨cells',ok'⟩ := more eq
        refine ⟨?_,?_⟩
        · intro g mem
          simp [parts,Stack.seal] at mem
          rcases mem with mem | rfl
          · exact before _ (by simpa using mem)
          · exact ok' good
        · simp only [cells_eq,saved,List.append_nil,Array.toList_push,List.flatMap_append,
            List.flatMap_cons,List.flatMap_nil,cells']

end Yulang.UnifiedInference.ArrowPackets.Storage
