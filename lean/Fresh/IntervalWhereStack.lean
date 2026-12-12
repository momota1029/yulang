import Fresh.IntervalRoleSolver

/-!
An auxiliary termination analysis for one unchanged type parameter.
A clause inspects one outer constructor, then gives each child a
possibly empty prefix followed by the original payload. A stop is a
leaf of expansion, whether resolution succeeded or failed there.
-/
namespace Fresh.Interval.Where.Stack

abbrev Frame := Nat × String

structure Goal where
  role : Nat
  word : List String
  deriving Repr, DecidableEq

structure System where
  heads : List Frame
  children : Frame → List Goal

def System.rules (s : System) (f : Frame) :=
  if f ∈ s.heads then s.children f else []

def single (f : Frame) : Goal := ⟨f.1,[f.2]⟩
def extend (suffix : List String) (g : Goal) : Goal := ⟨g.role,g.word ++ suffix⟩

def System.next (s : System) (g : Goal) : List Goal :=
  match g.word with
  | [] => []
  | a :: tail => (s.rules (g.role,a)).map (extend tail)

def Infinite (s : System) (g : Goal) :=
  ∃ path : Nat → Goal, path 0 = g ∧ ∀ n, path (n+1) ∈ s.next (path n)

/-- Every branch finishes within this height. A branch that consumes
    its entire word must leave a role satisfying the continuation P. -/
def Within (s : System) (P : Nat → Prop) : Nat → Goal → Prop
  | 0, _ => False
  | _+1, ⟨q,[]⟩ => P q
  | n+1, ⟨q,a :: tail⟩ =>
    ∀ g ∈ s.rules (q,a), Within s P n (extend tail g)

def Ends (s : System) (P : Nat → Prop) (g : Goal) := ∃ n, Within s P n g

abbrev Done (s : System) (g : Goal) := Ends s (fun _ => True) g

variable {s : System} {P Q : Nat → Prop} {m n : Nat} {g : Goal}

theorem Within.mono (h : Within s P n g) (le : n ≤ m) (inc : ∀ q, P q → Q q) :
    Within s Q m g := by
  induction n generalizing g m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => exact False.elim (Nat.not_succ_le_zero _ le)
    | succ m =>
      obtain ⟨q,_|⟨a,tail⟩⟩ := g
      · exact inc q h
      · exact fun b e => ih (h b e) (Nat.le_of_succ_le_succ le)

theorem Within.shorten (h : Within s P n g) (bound : Within s Q m g) : Within s P m g := by
  induction n generalizing g m with
  | zero => contradiction
  | succ n ih =>
    cases m with
    | zero => contradiction
    | succ m =>
      obtain ⟨q,_|⟨a,tail⟩⟩ := g
      · exact h
      · exact fun b e => ih (h b e) (bound b e)

theorem Within.split (suffix : List String) (h : Within s P n (extend suffix g)) :
    Within s (fun q => Within s P n ⟨q,suffix⟩) n g := by
  induction n generalizing g with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨q,_|⟨a,tail⟩⟩ := g
    · exact h
    · intro b e
      have child : Within s P n (extend suffix (extend tail b)) := by
        simpa only [extend,List.append_assoc] using
          (show Within s P n (extend (tail ++ suffix) b) from h b e)
      exact (ih child).mono (Nat.le_refl _) (fun _ x =>
        x.mono (Nat.le_succ _) (fun _ => id))

theorem uniform {α : Type} {xs : List α} {f : α → Goal}
    (all : ∀ x ∈ xs, Ends s P (f x)) : ∃ n, ∀ x ∈ xs, Within s P n (f x) := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons a xs ih =>
    obtain ⟨⟨m,h⟩,tail⟩ := List.forall_mem_cons.mp all
    obtain ⟨n,more⟩ := ih tail
    exact ⟨max m n,List.forall_mem_cons.mpr
      ⟨h.mono (Nat.le_max_left _ _) (fun _ => id),
      fun x e => (more x e).mono (Nat.le_max_right _ _) (fun _ => id)⟩⟩

theorem Ends.step {q a tail}
    (h : ∀ b ∈ s.rules (q,a), Ends s P (extend tail b)) : Ends s P ⟨q,a :: tail⟩ := by
  obtain ⟨n,all⟩ := uniform (f := extend tail) h
  exact ⟨n+1,all⟩

theorem Ends.append (suffix : List String)
    (h : Ends s (fun q => Ends s P ⟨q,suffix⟩) g) : Ends s P (extend suffix g) := by
  obtain ⟨n,h⟩ := h
  induction n generalizing g with
  | zero => contradiction
  | succ n ih =>
    obtain ⟨q,_|⟨a,tail⟩⟩ := g
    · exact h
    · apply Ends.step
      intro b e
      change Ends s P (extend (tail ++ suffix) b)
      simpa only [extend,List.append_assoc] using ih (g := extend tail b) (h b e)

theorem Within.tight (h : Within s P n g) :
    ∃ k < n, Within s P (k+1) g ∧ ¬ Within s (fun _ => True) k g := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    -- Use the decidable test for the same tree with no continuation.
    letI : Decidable (Within s (fun _ => True) n g) := by
      exact withinDec s n g
    by_cases smaller : Within s (fun _ => True) n g
    · obtain ⟨k,lt,ok,low⟩ := ih (h.shorten smaller)
      exact ⟨_,Nat.lt_succ_of_lt lt,ok,low⟩
    · exact ⟨n,Nat.lt_succ_self _,h,smaller⟩
where
  withinDec (r : System) : (k : Nat) → (b : Goal) → Decidable (Within r (fun _ => True) k b)
    | 0, _ => isFalse id
    | _+1, ⟨_,[]⟩ => isTrue trivial
    | k+1, ⟨q,a::tail⟩ => by
      rw [Within]
      letI : DecidablePred (fun c => Within r (fun _ => True) k (extend tail c)) :=
        fun c => withinDec r k _
      exact inferInstance

end Fresh.Interval.Where.Stack
