import Fresh.EffectFromArity

/-! Partition one finite name supply across a sequence of invocations.
    Only an arrow slot can give a non-variable graph entry. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source

variable {k m l : Nat}

def first (a : Slots k (m+l)) : Slots k m := fun i => a (i.castAdd l)
def last (a : Slots k (m+l)) : Slots k l := fun i => a (i.natAdd m)

theorem Unique.split {a : Slots k (m+l)} (u : Unique a) :
    Unique (first a) ∧ Unique (last a) := by
  constructor
  · intro i b j c e
    obtain ⟨h,rfl⟩ := u (i.castAdd l) b (j.castAdd l) c e
    have eq := congrArg Fin.val h
    exact ⟨Fin.ext eq,rfl⟩
  · intro i b j c e
    obtain ⟨h,rfl⟩ := u (i.natAdd m) b (j.natAdd m) c e
    exact ⟨Fin.ext (Nat.add_left_cancel (congrArg Fin.val h)),rfl⟩

def Owned (a : Slots k m) (ns : Nodes 0 k) :=
  ∀ i, ns i ≠ .var → ∃ j, i = a j true

theorem Defines.owned {le : Order k} {xs body Γ ps a r}
    (h : Defines le xs body Γ ps a r) : Owned a r.fn.nodes := by
  induction ps generalizing Γ r with
  | nil =>
    obtain ⟨t,_,rfl⟩ := h
    intro i nz
    have all : (∃ j, i = a j true) ∨ ∀ j, i ≠ a j true := by
      by_cases b : ∃ j, i = a j true
      · exact .inl b
      · exact .inr fun j e => b ⟨j,e⟩
    exact all.elim id (fun ne => False.elim (nz (unallocated t xs a i ne)))
  | cons _ _ ih =>
    obtain ⟨_,_,_,rest,rfl⟩ := h
    have ok := ih rest
    intro i nz
    obtain ⟨j,e⟩ := ok i nz
    exact ⟨j.succ,e⟩

def Apart (l r : Nodes 0 k) := ∀ i, l i = .var ∨ r i = .var

theorem apart {a : Slots k (m+l)} {f g} (u : Unique a)
    (b : Owned (first a) f) (c : Owned (last a) g) : Apart f g := by
  intro i
  letI isVar (x : Yulang.NestedValueSolver.Node (k+2) (Events 0)) : Decidable (x = .var) := by
    cases x with
    | var => exact isTrue rfl
    | _ => exact isFalse (fun h => by contradiction)
  by_cases lft : f i = .var
  · exact .inl lft
  by_cases rgt : g i = .var
  · exact .inr rgt
  obtain ⟨j,h⟩ := b i lft
  obtain ⟨t,e⟩ := c i rgt
  have clash := (u (j.castAdd l) true (t.natAdd m) true (h.symm.trans e)).1
  have val : j.val = m + t.val := congrArg Fin.val clash
  omega

def unionNodes (f g : Nodes 0 k) : Nodes 0 k := fun i =>
  match f i with
  | .var => g i
  | node => node

theorem combine_owned {a : Slots k (m+l)} {f g} (b : Owned (first a) f)
    (c : Owned (last a) g) : Owned a (unionNodes f g) := by
  intro i h
  cases e : f i with
  | var =>
    obtain ⟨j,m⟩ := c i (by simpa only [unionNodes,e] using h)
    exact ⟨_,m⟩
  | _ =>
    obtain ⟨j,m⟩ := b i (by rw [e]; intro eq; cases eq)
    exact ⟨_,m⟩

end Fresh.Effect.Branch.Regular.Nested.Args.Source
