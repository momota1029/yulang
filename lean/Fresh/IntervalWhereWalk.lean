import Fresh.IntervalWhereStack

/-!
A summary returns every role at which the prefix can have been
consumed. An empty list means no branch reaches the suffix. Failure
means divergence, not failure to find an implementation.
-/
namespace Fresh.Interval.Where.Stack

def gather {α : Type} (f : α → Option (List Nat)) : List α → Option (List Nat)
  | [] => some []
  | x :: xs => (f x).bind fun ys => (gather f xs).map (ys ++ ·)

def Pass (a : Option (List Nat)) (P : Nat → Prop) :=
  ∃ xs, a = some xs ∧ ∀ x ∈ xs, P x

theorem gather_exact {α : Type} (f : α → Option (List Nat)) (xs P) :
    Pass (gather f xs) P ↔ ∀ x ∈ xs, Pass (f x) P := by
  induction xs with
  | nil => simp [gather,Pass]
  | cons x xs ih =>
    rw [List.forall_mem_cons,← ih,gather]
    cases f x <;> cases gather f xs <;> simp [Pass,or_imp,forall_and]

def walk (table : Frame → Option (List Nat)) (q : Nat) : List String → Option (List Nat)
  | [] => some [q]
  | a :: rest => (table (q,a)).bind fun qs =>
    gather (fun p => walk table p rest) qs

def visit (table : Frame → Option (List Nat)) (g : Goal) := walk table g.role g.word

theorem walk_cons (table q a rest P) :
    Pass (walk table q (a :: rest)) P ↔
      Pass (table (q,a)) (fun p => Pass (walk table p rest) P) := by
  rw [walk]
  cases table (q,a) with
  | none => simp [Pass]
  | some xs =>
    rw [Option.bind_some,gather_exact]
    exact ⟨fun h => ⟨_,rfl,h⟩,by rintro ⟨_,e,h⟩; cases e; exact h⟩

variable {s : System} {table : Frame → Option (List Nat)} {P : Nat → Prop} {g : Goal}

theorem visit_sound
    (ok : ∀ f Q, Pass (table f) Q → Ends s Q (single f))
    (h : Pass (visit table g) P) : Ends s P g := by
  obtain ⟨q,word⟩ := g
  induction word generalizing q with
  | nil =>
    obtain ⟨_,e,all⟩ := h
    cases e
    exact ⟨1,all q List.mem_cons_self⟩
  | cons a rest ih =>
    obtain ⟨xs,e,all⟩ := (walk_cons table q a rest P).mp h
    have prefixOk := ok (q,a) (fun p => Ends s P ⟨p,rest⟩)
      ⟨xs,e,fun p m => ih p (all p m)⟩
    exact Ends.append rest prefixOk

theorem visit_complete {n}
    (ok : ∀ f Q, Within s Q n (single f) → Pass (table f) Q)
    (h : Within s P n g) : Pass (visit table g) P := by
  obtain ⟨q,word⟩ := g
  induction word generalizing q with
  | nil =>
    cases n with
    | zero => contradiction
    | succ n => exact ⟨[q],rfl,by simpa using (show P q from h)⟩
  | cons a rest ih =>
    have step := Within.split (g := single (q,a)) rest h
    obtain ⟨xs,e,all⟩ := ok _ _ step
    exact (walk_cons table q a rest P).mpr ⟨xs,e,fun p m => ih p (all p m)⟩

end Fresh.Interval.Where.Stack
