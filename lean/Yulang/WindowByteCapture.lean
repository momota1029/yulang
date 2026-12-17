import Yulang.WindowBytePhysical

/-!
# Executing the cut loop

One call to `cut` removes one whole descriptor. Only its first live
frame participates in dispatch. Ordinary interiors of forwarded
windows are shared, including any captured continuations within them.
The fuel-free loop terminates because the descriptor count decreases.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical

open Directed (Occurrence Capturable)
open Image (Word)

variable {n : Nat} {Key : Type}

def push (s : Stack n Key) (f : Cell n Key) : Stack n Key :=
  if f.wall then s.delimiter f else s.push f

/-- A physical push may open a new all-ordinary window even if the
last frozen window ends with ordinary cells. -/
theorem push_eq (s : Stack n Key) (f : Cell n Key) :
    (push s f).cells = s.cells ++ [f] := by
  unfold push
  split <;> simp only [Storage.Stack.delimiter_eq,Storage.Stack.push_eq]

theorem StackValid.push {s : Stack n Key} {f : Cell n Key}
    (h : StackValid s) (a : f.Valid) : StackValid (push s f) := by
  constructor
  · unfold Physical.push
    split
    · exact Storage.Stack.delimiter_valid h.1 (by simp [Shape])
    next ordinary =>
      refine Storage.Stack.push_valid h.1 (by simp [Shape]) ?_
      intro xs ok
      cases xs with
      | nil => simp [Shape]
      | cons x xs =>
        simp only [Shape,List.cons_append,List.tail_cons] at ok ⊢
        intro g mem
        rcases List.mem_append.mp mem with mem | mem
        · exact ok _ mem
        · cases List.mem_singleton.mp mem
          simpa using ordinary
  · rw [push_eq]
    intro g mem
    rcases List.mem_append.mp mem with mem | mem
    · exact h.2 _ mem
    · cases List.mem_singleton.mp mem; exact a

theorem StackValid.restore {s : Stack n Key} {k : Saved n Key}
    (h : StackValid s) (a : SavedValid k) : StackValid (s.restore k) := by
  obtain ⟨ready,ok⟩ := a
  refine ⟨Storage.Stack.restore_valid h.1 ready,?_⟩
  rw [Storage.Stack.restore_eq]
  intro g mem
  exact (List.mem_append.mp mem).elim (h.2 _) (ok _)

theorem StackValid.pop {s : Stack n Key} (h : StackValid s) :
    match s.pop with
    | none => s.cells = []
    | some (f,t) => StackValid t ∧ f.Valid ∧ s.cells = t.cells ++ [f] := by
  have hh := Storage.Stack.pop_spec h.1 (by
    intro xs x ok f mem
    apply ok
    cases xs with
    | nil => contradiction
    | cons => exact List.mem_append_left _ mem)
  cases e : s.pop with
  | none => rw [e] at hh; exact hh
  | some pair =>
    rw [e] at hh
    obtain ⟨f,t⟩ := pair
    obtain ⟨a,eq⟩ := hh
    have all := h.2
    rw [eq] at all
    exact ⟨⟨a,fun g mem => all g (List.mem_append_left _ mem)⟩,all f (by simp),eq⟩

variable [DecidableEq Key]

def dispatch (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key)
    (s : Stack n Key) : Pulse n Key :=
  match _h : s.cut with
  | none => .request m d k
  | some (w,t) =>
    match w.first with
    | none => .error
    | some (.boundary b) => dispatch (b.transform m) d (w::k) t
    | some (.handle key _ arm env) =>
      if Capturable [key] m then
        .step ⟨.eval arm (.value d :: .value (.resume (w.inside k)) :: env),t⟩
      else dispatch m d (w::k) t
    | some _ => dispatch m d (w::k) t
termination_by s.parts.length
decreasing_by all_goals exact Storage.Stack.cut_lt _h

/-- The physical machine retains the skipped window, while the flat
machine traverses each ordinary cell. Both expose precisely the same
captured continuation, including the frame order and new occurrence. -/
theorem dispatch_spec (m : Occurrence n Key) (d : Item n Key) (k : Saved n Key)
    (s : Stack n Key) (vd : d.Valid) (vk : SavedValid k) (vs : StackValid s) :
    (dispatch m d k s).Valid ∧
    (dispatch m d k s).read =
      Flat.scan m d.read (readSaved k) (s.cells.map Cell.read).reverse := by
  rw [dispatch]
  split
  next none =>
    have empty : s.cells = [] := by
      rw [Storage.Stack.cells,Storage.Stack.cut_none none]; rfl
    exact ⟨⟨vd,vk⟩,by rw [empty]; rfl⟩
  next w t cut =>
    obtain ⟨rest,window,eq⟩ := Storage.Stack.cut_valid vs.1 cut
    have all := vs.2
    rw [eq] at all
    have vt : StackValid t := ⟨rest,fun g mem => all g (List.mem_append_left _ mem)⟩
    have live : ∀ g ∈ w.cells, Cell.Valid g := fun g mem => all g (List.mem_append_right _ mem)
    obtain ⟨ready,valid⟩ := vk
    have forward : SavedValid (w::k) := by
      constructor
      · intro g mem
        rcases List.mem_cons.mp mem with rfl | mem
        · exact window
        · exact ready _ mem
      · intro g mem
        exact (List.mem_append.mp mem).elim (live _) (valid _)
    obtain ⟨f,ps,first,cells,skip,ok⟩ := Storage.Window.head window
    have only : ∀ g ∈ ps, Cell.wall g = false := by
      have h := window.2.2
      rwa [cells,Shape,List.tail_cons] at h
    have flat : ∀ p ∈ ps.map Cell.read,
        Flat.Ordinary p := by
      intro p mem
      obtain ⟨g,m,rfl⟩ := List.mem_map.mp mem
      have plain := only g m
      cases g <;> simp [Cell.wall] at plain <;> simp [Cell.read,Flat.Ordinary]
    have more (x : Occurrence n Key) := dispatch_spec x d (w::k) t vd forward vt
    have saved : readSaved (w::k) = f.read :: (ps.map Cell.read ++ readSaved k) := by
      rw [saved_eq,saved_eq,Storage.saved,Storage.saved,List.flatMap_cons,cells]
      simp
    simp only [saved] at more
    rw [first,eq,cells,List.map_append,List.map_cons,List.reverse_append,List.reverse_cons,
      List.append_assoc,List.singleton_append,Flat.skip _ _ _ _ _ flat]
    cases f <;> simp only [Cell.read,Flat.scan] at more ⊢
    all_goals try exact more m
    case boundary b => exact more (b.transform m)
    rename_i i ret arm env
    split
    · rw [cells] at live
      have vf := live _ (List.mem_cons_self ..)
      cases vf with
      | handle locals =>
        have inside : SavedValid (w.inside k) := by
          refine ⟨ok ready (fun g mem => only g (List.mem_of_mem_tail mem)),?_⟩
          rw [skip]
          intro g mem
          exact (List.mem_append.mp mem).elim
            (fun m => live g (List.mem_cons_of_mem _ m)) (valid g)
        refine ⟨⟨.eval (EnvValid.cons (.value vd)
          (EnvValid.cons (.value (.resume inside)) locals)),vt⟩,?_⟩
        simp only [Pulse.read,State.read,Work.read,Item.read,List.map_cons,
          List.reverse_reverse,saved_eq,skip,List.map_append]
    · simpa only [Cell.read] using more m
termination_by s.parts.length
decreasing_by apply Storage.Stack.cut_lt; assumption

end Yulang.UnifiedInference.ArrowPackets.Windows.Bytecode.Physical
