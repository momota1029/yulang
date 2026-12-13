import Std

/-! Control for checked scalar blocks. Tests and actions are abstract,
    so neither static truth nor a bound on the loop is an input to emit. -/
namespace Fresh.ControlCode

inductive Stmt (A B : Type) where
  | skip
  | act (a : A)
  | seq (x y : Stmt A B)
  | cond (b : B) (x y : Stmt A B)
  | scope (label : Nat) (body : Stmt A B)
  | leave (label : Nat)
  | repeat (body : Stmt A B)
  deriving Repr

inductive Op (A B : Type) where
  | act (a : A)
  | test (b : B) (otherwise : Nat)
  | jump (target : Nat)
  deriving Repr

variable {A B S : Type}
abbrev Labels := Nat → Nat

def enter (env : Labels) (l dest : Nat) : Labels :=
  fun i => if i = l then dest else env i

def size : Stmt A B → Nat
  | .skip => 0
  | .act _ | .leave _ => 1
  | .seq x y => size x + size y
  | .cond _ x y => 1 + size x + 1 + size y
  | .scope _ x => size x
  | .repeat x => size x + 1

abbrev Code (A B : Type) := List (Op A B)

def emit (p : Nat) (env : Labels) : Stmt A B → Code A B
  | .skip => []
  | .act a => [.act a]
  | .leave l => [.jump (env l)]
  | .seq x y => emit p env x ++ emit (p + size x) env y
  | .cond b x y =>
    let alt := p + 1 + size x + 1
    .test b alt :: (emit (p+1) env x ++ .jump (alt + size y) :: emit alt env y)
  | .scope l x => emit p (enter env l (p + size x)) x
  | .repeat x => emit p env x ++ [.jump p]

theorem words (x : Stmt A B) (p e) : (emit p e x).length = size x := by
  induction x generalizing p e <;> simp [emit, size, *] <;> omega

/-- One copy of the body and one back edge, even for an open range. -/
theorem repeat_size (x : Stmt A B) (p e) :
    (emit p e (.repeat x)).length = (emit p e x).length + 1 := by
  rw [words,words,size]

structure Sem (A B S : Type) where
  act : A → S → S → Prop
  test : B → S → Bool → Prop

variable (m : Sem A B S)

inductive Eval : Stmt A B → S → S → Option Nat → Prop
  | skip : Eval .skip s s none
  | act : m.act a s t → Eval (.act a) s t none
  | leave : Eval (.leave l) s s (some l)
  | seq : Eval x s t none → Eval y t u r → Eval (.seq x y) s u r
  | stop : Eval x s t (some l) → Eval (.seq x y) s t (some l)
  | yes : m.test b s true → Eval x s t r → Eval (.cond b x y) s t r
  | no : m.test b s false → Eval y s t r → Eval (.cond b x y) s t r
  | scope : Eval x s t r →
      Eval (.scope l x) s t (if r = some l then none else r)
  | next : Eval x s t none → Eval (.repeat x) t u r → Eval (.repeat x) s u r
  | exit : Eval x s t (some l) → Eval (.repeat x) s t (some l)

variable (file : Code A B)

inductive Runs : Nat → S → Nat → S → Prop
  | refl : Runs p s p s
  | act : file[p]? = some (.act a) → m.act a s t → Runs p s (p+1) t
  | yes : file[p]? = some (.test b q) → m.test b s true → Runs p s (p+1) s
  | no : file[p]? = some (.test b q) → m.test b s false → Runs p s q s
  | jump : file[p]? = some (.jump q) → Runs p s q s
  | trans : Runs p s q t → Runs q t r u → Runs p s r u

def At (p : Nat) (xs : Code A B) :=
  ∀ i op, xs[i]? = some op → file[p+i]? = some op

variable {file m}
theorem At.head {p op xs} (h : At file p (op::xs)) : file[p]? = some op :=
  h 0 op rfl

theorem At.tail {p op xs} (h : At file p (op::xs)) : At file (p+1) xs := by
  intro i w hw
  rw [Nat.add_right_comm,Nat.add_assoc]
  exact h (i+1) w hw

theorem At.split {p xs ys} (h : At file p (xs++ys)) :
    At file p xs ∧ At file (p+xs.length) ys := by
  constructor
  · intro i op read
    apply h
    obtain ⟨lt,_⟩ := List.getElem?_eq_some_iff.mp read
    rw [List.getElem?_append_left lt,read]
  · intro i op read
    rw [Nat.add_assoc]
    apply h
    rw [List.getElem?_append_right (Nat.le_add_right ..),Nat.add_sub_cancel_left,read]

def dest (e : Labels) (fall : Nat) (r : Option Nat) := r.elim fall e

theorem preserve {x s t r} (h : Eval m x s t r) (p e)
    (here : At file p (emit p e x)) : Runs m file p s (dest e (p + size x) r) t := by
  induction h generalizing p e with
  | skip => exact .refl
  | act a => exact .act here.head a
  | leave => exact .jump here.head
  | @seq x _ _ y _ _ _ _ left right =>
    rw [emit] at here
    obtain ⟨l,r⟩ := here.split
    rw [words] at r
    rw [size,← Nat.add_assoc]
    exact .trans (left p e l) (right _ e r)
  | stop _ ih =>
    rw [emit] at here
    exact ih p e here.split.1
  | @yes b s x t r y test _ ih =>
    rw [emit] at here
    obtain ⟨l,r'⟩ := here.tail.split
    rw [words] at r'
    refine .trans (.yes here.head test) ?_
    have run := ih _ e l
    cases r with
    | none =>
      simp only [dest,Option.elim,size,← Nat.add_assoc] at run ⊢
      exact .trans run (.jump r'.head)
    | some _ => exact run
  | @no b s y t r x test _ ih =>
    rw [emit] at here
    have code := here.tail.split.2.tail
    rw [words] at code
    rw [size,← Nat.add_assoc,← Nat.add_assoc,← Nat.add_assoc]
    exact .trans (.no here.head test) (ih _ e code)
  | @scope x s t r l _ ih =>
    rw [emit] at here
    have run := ih _ _ here
    cases r with
    | none => exact run
    | some i =>
      by_cases eq : i = l
      · subst i; simpa [enter,dest,size] using run
      · simpa [enter,dest,size,eq] using run
  | next _ _ first rest =>
    have code := here
    rw [emit] at code
    obtain ⟨left,right⟩ := code.split
    rw [words] at right
    exact .trans (first p e left) (.trans (.jump right.head) (rest p e here))
  | exit _ ih =>
    rw [emit] at here
    exact ih p e here.split.1

theorem compiled {x s t} (h : Eval m x s t none) :
    let code := emit 0 (fun _ => 0) x
    Runs m code 0 s code.length t := by
  dsimp
  rw [words]
  simpa [dest] using (preserve (file := emit 0 (fun _ => 0) x) h 0 (fun _ => 0)
    (by intro i op read; rwa [Nat.zero_add]))

/-- The environment contains identities, after resolving label references.
A value can carry an identity beyond the scope. Only leave performs the
operation. Both arms are checked even if the guard is a literal. -/
def ready (active : List Nat) : Stmt A B → Bool
  | .act _ | .skip => true
  | .leave l => decide (l ∈ active)
  | .scope l x => ready (l::active) x
  | .cond _ x y | .seq x y => ready active x && ready active y
  | .repeat x => ready active x

theorem handled {x s t r} (h : Eval m x s t r) (ls)
    (ok : ready ls x = true) : ∀ l, r = some l → l ∈ ls := by
  induction h generalizing ls with
  | skip | act => simp
  | leave => simp [ready] at ok; simpa
  | seq _ _ _ ih | no _ _ ih =>
    exact ih ls (Bool.and_eq_true _ _ |>.mp ok).2
  | stop _ ih | yes _ _ ih =>
    exact ih ls (Bool.and_eq_true _ _ |>.mp ok).1
  | @scope x s t r j _ ih =>
    intro l eq
    split at eq
    · contradiction
    next ne =>
      rcases List.mem_cons.mp (ih (j::ls) ok l eq) with same | mem
      · exact False.elim (ne (same ▸ eq))
      exact mem
  | next _ _ _ ih | exit _ ih => exact ih ls ok

theorem closed {x s t r} (ok : ready [] x = true) (h : Eval m x s t r) :
    r = none ∧ Runs m (emit 0 (fun _ => 0) x) 0 s (size x) t := by
  cases r with
  | none =>
    have run := compiled h
    simp only [words] at run
    exact ⟨rfl,run⟩
  | some l => exact False.elim (List.not_mem_nil (handled h [] ok l rfl))

end Fresh.ControlCode
