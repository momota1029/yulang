import Fresh.EffectRecLeast

/-! Lower bounds can refer to any other row, including the row being
    defined. Expressions themselves are finite and double as graph nodes. -/
namespace Fresh.Effect.Branch.Regular

inductive Form (A : Type) where
  | zero
  | var (i : Nat)
  | atom (a : A)
  | bit (b : Bool)
  | tagged (t : String) (x : Form A)
  | plus (l r : Form A)
  | filter (f : Select) (x : Form A)
  | strip (t : String) (x : Form A)
  | visible (x y : Form A)
  deriving DecidableEq

abbrev Env (A : Type) := Rows Nat A
abbrev Bounds (A : Type) := List (Nat × Form A)
variable {A : Type}

def Form.read (s : Env A) : Form A → Data A → Prop
  | .zero, _ => False
  | .var i, p => s i p
  | .atom a, p => p = .int a
  | .bit b, p => p = .bit b
  | .tagged t d, p => ∃ x, p = .tag t x ∧ d.read s x
  | .plus l r, p => l.read s p ∨ r.read s p
  | .filter f d, p => d.read s p ∧ f.test (label p) (flag p) = true
  | .strip t d, p => d.read s (.tag t p)
  | .visible d k, p => d.read s p ∧ ∃ y, k.read s y ∧ label y = label p

def Satisfies (cs : Bounds A) (s : Env A) :=
  ∀ i d, (i,d) ∈ cs → ∀ p, d.read s p → s i p

def Form.rules : Form A → System (Form A) A
  | .zero | .var _ => []
  | .atom a => [.emit (.atom a) (.atom a)]
  | .bit b => [.emit (.bit b) (.bit b)]
  | .tagged t x => .emit (.tagged t x) (.edge t x) :: x.rules
  | .plus l r => .flow (.plus l r) l .all :: .flow (.plus l r) r .all :: (l.rules ++ r.rules)
  | .filter f x => .flow (.filter f x) x f :: x.rules
  | .strip t x => .pop (.strip t x) t x :: x.rules
  | .visible x y => .visible (.visible x y) x y :: (x.rules ++ y.rules)

theorem cons_model {N : Type} {r : Rule N A} {rs s} :
    Model (r :: rs) s ↔ r.Holds s ∧ Model rs s := List.forall_mem_cons

theorem both_model {N : Type} {l : System N A} {r s} :
    Model (l ++ r) s ↔ Model l s ∧ Model r s := List.forall_mem_append

theorem Form.model (s : Env A) (d : Form A) : Model d.rules (Form.read s) := by
  induction d with
  | zero | var => simp [Model,rules]
  | atom | bit =>
    rw [rules,cons_model]
    exact ⟨fun _ h => by cases h; rfl,by simp [Model]⟩
  | tagged t x ih =>
    rw [rules,cons_model]
    refine ⟨?_,ih⟩
    intro _ h
    cases h with | edge _ m => exact ⟨_,rfl,m⟩
  | plus l r a b =>
    rw [rules,cons_model,cons_model,both_model]
    exact ⟨fun _ m _ => .inl m,fun _ m _ => .inr m,a,b⟩
  | filter f x ih =>
    rw [rules,cons_model]
    exact ⟨fun _ m e => ⟨m,e⟩,ih⟩
  | strip t x ih =>
    rw [rules,cons_model]
    exact ⟨fun _ m => m,ih⟩
  | visible x y a b =>
    rw [rules,cons_model,both_model]
    exact ⟨fun _ _ m n e => ⟨m,_,n,e⟩,a,b⟩

def project (s : Rows (Form A) A) : Env A := fun i => s (.var i)

theorem Form.into {s : Rows (Form A) A} {d} (ok : Model (Form.rules d) s) :
    ∀ p, d.read (project s) p → s d p := by
  induction d with
  | zero => exact fun _ h => False.elim h
  | var => exact fun _ h => h
  | atom | bit =>
    intro p h
    rw [rules,cons_model] at ok
    rw [read] at h
    subst p
    first | exact ok.1 _ (.atom _) | exact ok.1 _ (.bit _)
  | tagged t x ih =>
    rw [rules,cons_model] at ok
    rintro _ ⟨y,rfl,m⟩
    exact ok.1 _ (.edge _ (ih ok.2 y m))
  | plus l r a b =>
    rw [rules,cons_model,cons_model,both_model] at ok
    rintro p (m|m)
    · exact ok.1 _ (a ok.2.2.1 p m) rfl
    · exact ok.2.1 _ (b ok.2.2.2 p m) rfl
  | filter f x ih =>
    rw [rules,cons_model] at ok
    exact fun _ m => ok.1 _ (ih ok.2 _ m.1) m.2
  | strip t x ih =>
    rw [rules,cons_model] at ok
    exact fun _ m => ok.1 _ (ih ok.2 _ m)
  | visible x y a b =>
    rw [rules,cons_model,both_model] at ok
    rintro p ⟨m,q,h,e⟩
    exact ok.1 p q (a ok.2.1 _ m) (b ok.2.2 _ h) e

end Fresh.Effect.Branch.Regular
