import Fresh.ScriptMultiplicity

/-! §5.3. One operation. The inner handler resumes zero or more times
    without reinstalling itself. The outer one reinstalls on each shot.
    A continuation can use the reply to choose all future requests. -/
namespace Fresh.ScriptSuffix.Multiplicity.Client

inductive Action (α β : Type) where
  | done (v : β)
  | ask (k : α → Action α β)

variable {α β : Type}

def run (first later : List α) : Action α β → List β
  | .done v => [v]
  | .ask k => first.flatMap fun x => run later later (k x)

def Fits (read : α → Prop) (result : β → Prop) : Action α β → Nat → Prop
  | .done v, _ => result v
  | .ask _, 0 => False
  | .ask k, n+1 => ∀ x, read x → Fits read result (k x) n

def Allowed (first later : List α) (read : α → Prop) :=
  Accepts (∀ x ∈ first, read x) (first ≠ [] → ∀ x ∈ later, read x)

theorem safe (first later : List α) (read : α → Prop) (result : β → Prop)
    (a : Action α β) (n : Nat) (ok : Allowed first later read n)
    (fits : Fits read result a n) : ∀ v ∈ run first later a, result v := by
  induction a generalizing n first with
  | done v => simpa only [run,List.mem_singleton,forall_eq] using (show result v from fits)
  | ask k ih =>
    cases n with
    | zero => exact False.elim fits
    | succ n =>
      intro v mem
      obtain ⟨x,m,h⟩ := List.mem_flatMap.mp mem
      have live : first ≠ [] := fun e => by simp [e] at m
      have next : Allowed later later read n :=
        ⟨fun _ => ok.2 (by omega) live, fun _ _ => ok.2 (by omega) live⟩
      exact ih x later n next (fits x (ok.1 (by omega) x m)) _ h

def Handles (p : Graph) (i : Nat) (first later : List α) (read : α → Prop) :=
  ∀ n, Possible p i n → ∀ (β : Type) (result : β → Prop) (a : Action α β),
    Fits read result a n → ∀ v ∈ run first later a, result v

/-- Returning the first or the second reply witnesses necessity.
    Without a first shot, no client can observe the outer reply. -/
theorem exact (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i : Nat) (first later : List α) (read : α → Prop) :
    Allowed first later read (solved p steps i) ↔ Handles p i first later read := by
  constructor
  · intro h n hn B result a fits
    exact safe first later read result a n ((shallow p steps ok i _ _).mp h n hn) fits
  · intro h
    constructor
    · intro bound x m
      have one := (Multiplicity.exact p steps ok i 1 (by decide)).mp bound
      apply h 1 one α read (.ask .done) (fun _ r => r) x
      exact List.mem_flatMap.mpr ⟨x,m,by simp [run]⟩
    · intro bound live y m
      have two := (Multiplicity.exact p steps ok i 2 (by decide)).mp bound
      obtain ⟨x,mx⟩ := List.exists_mem_of_ne_nil first live
      apply h 2 two α read (.ask fun _ => .ask .done) (fun _ _ _ r => r) y
      exact List.mem_flatMap.mpr
        ⟨x,mx,List.mem_flatMap.mpr ⟨y,m,by simp [run]⟩⟩

/-- The two bits exported from the result type select classes of
    replies. They may overlap, and their elements may be of any type. -/
def Published (inner outer : Bool) (first later : List α) (x : α) :=
  (inner = true ∧ x ∈ first) ∨ (outer = true ∧ x ∈ later)

theorem published (p : Graph) (steps : List (Nat × Nat)) (ok : check p steps = true)
    (i : Nat) (inner outer : Bool) (start : inner = true ↔ 1 ≤ solved p steps i)
    (resume : outer = true ↔ 2 ≤ solved p steps i)
    (first later : List α) (live : first ≠ []) (read : α → Prop) :
    (∀ x, Published inner outer first later x → read x) ↔ Handles p i first later read := by
  rw [← exact p steps ok]
  constructor
  · intro h
    exact ⟨fun n x m => h x (.inl ⟨start.mpr n,m⟩),
           fun n _ x m => h x (.inr ⟨resume.mpr n,m⟩)⟩
  · rintro h x (⟨yes,m⟩ | ⟨yes,m⟩)
    · exact h.1 (start.mp yes) x m
    · exact h.2 (resume.mp yes) live x m

end Fresh.ScriptSuffix.Multiplicity.Client
