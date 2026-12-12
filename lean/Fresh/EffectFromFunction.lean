import Fresh.EffectFromSlots

namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
open Build
variable {k : Nat}

structure Function (k : Nat) where
  nodes : Nodes 0 k
  root : Ref k

def locals (Γ : Context k) : (xs : List Nat) → Slots k xs.length → Context k
  | [], _ => Γ
  | x :: xs, a => locals (put Γ x (addr (a 0 false))) xs (shift a)

def arrow (pair : Bool → Fin k) (tail : Function k) : Function k where
  root := addr (pair true)
  nodes i := if i = pair true then .arrow (addr (pair false)) [] tail.root [] else tail.nodes i

def curry (t : Ref k) : (xs : List Nat) → Slots k xs.length → Function k
  | [], _ => ⟨fun _ => .var,t⟩
  | _ :: xs, a => arrow (a 0) (curry t xs (shift a))

theorem unallocated (t : Ref k) (xs : List Nat) (a : Slots k xs.length) (i : Fin k)
    (h : ∀ j, i ≠ a j true) : (curry t xs a).nodes i = .var := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [curry,arrow,h 0,↓reduceIte]
    exact ih (shift a) fun j => h j.succ

theorem variable_input (t : Ref k) (xs : List Nat) (a : Slots k xs.length)
    (u : Unique a) (i : Fin xs.length) :
    layout (curry t xs a).nodes (addr (a i false)) = .var := by
  rw [layout_addr]
  exact unallocated _ _ _ _ fun j eq => Bool.false_ne_true (u _ _ _ _ eq).2

/-- Describe the entire curried type by lookup in a single graph. -/
def Spine (ns : Nodes 0 k) (t : Ref k) :
    (xs : List Nat) → Slots k xs.length → Ref k → Prop
  | [], _, r => r = t
  | _ :: xs, a, r => ∃ y, layout ns r = .arrow (addr (a 0 false)) [] y [] ∧
    Spine ns t xs (shift a) y

theorem spine (t : Ref k) (xs : List Nat) (a : Slots k xs.length)
    (u : Unique a) (ns : Nodes 0 k)
    (h : ∀ i, ns (a i true) = (curry t xs a).nodes (a i true)) :
    Spine ns t xs a (curry t xs a).root := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    refine ⟨(curry t xs (shift a)).root,?_,ih (shift a) u.shifted ?_⟩
    · change layout ns (addr (a 0 true)) = _
      rw [layout_addr,h]
      simp [curry,arrow]
    · intro i
      rw [shift,h]
      have e : a i.succ true ≠ a 0 true := Ne.symm (u.separate i true true)
      simp [curry,arrow,e]

theorem curry_exact (t : Ref k) (xs : List Nat) (a : Slots k xs.length)
    (u : Unique a) :
    Spine (curry t xs a).nodes t xs a (curry t xs a).root :=
  spine t xs a u _ fun _ => rfl

structure Decl where
  label : Nat
  name : Nat
  fallback : Option Term := none
  annotation : Annotation := .inferred

def Decl.param (d : Decl) (pair : Bool → Fin k) (v : Option (Ref k)) : Param (Ref k) :=
  ⟨d.label,addr (pair false),addr (pair true),v,d.annotation⟩

structure Signature (k : Nat) where
  params : Pattern (Ref k)
  fn : Function k

def defineFn (xs : List Nat) (body : Term) (Γ : Context k) :
    (ps : List Decl) → Slots k (xs.length + ps.length) → Build k (Signature k)
  | [], a => Build.bind (body.generate (locals Γ xs a)) fun t => Build.pure ⟨[],curry t xs a⟩
  | p :: ps, a =>
    Build.bind (Term.default? Γ p.fallback) fun d =>
    Build.bind (defineFn xs body (put Γ p.name (addr (a 0 true))) ps (shift a)) fun tail =>
    Build.pure {tail with params := p.param (a 0) d :: tail.params}

def Defines (le : Order k) (xs : List Nat) (body : Term) (Γ : Context k) :
    (ps : List Decl) → Slots k (xs.length + ps.length) → Signature k → Prop
  | [], a, r => ∃ t, body.Types le (locals Γ xs a) t ∧ r = ⟨[],curry t xs a⟩
  | p :: ps, a, r =>
    ∃ d, Option.Rel (Term.Types le Γ) p.fallback d ∧
      ∃ tail, Defines le xs body (put Γ p.name (addr (a 0 true))) ps (shift a) tail ∧
        r = {tail with params := p.param (a 0) d :: tail.params}

theorem define_exact (le : Order k) (xs body Γ ps a r) :
    Yields le (defineFn xs body Γ ps a) r ↔ Defines le xs body Γ ps a r := by
  induction ps generalizing Γ r with
  | nil => simp only [defineFn,Defines,bind_iff,Term.exact,pure_iff]
  | cons _ _ ih => simp only [defineFn,Defines,bind_iff,Term.default_exact,ih,pure_iff]

end Fresh.Effect.Branch.Regular.Nested.Args.Source
