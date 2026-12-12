import Fresh.EffectFromArguments

/-! Each pattern field has separate input and binder nodes. Each
    positional parameter has an input node and an arrow node.
    A private token stands for the written record at the call boundary. -/
namespace Fresh.Effect.Branch.Regular.Nested.Args.Source
variable {k m : Nat}

abbrev Slots (k count : Nat) := Fin count → Bool → Fin k

abbrev width (count : Nat) := 2 * count + 1

def fresh (count : Nat) : Slots (width count) count := fun i b =>
  ⟨2 * i.val + (if b then 1 else 0),by unfold width; split <;> omega⟩

def addr (i : Fin k) : Ref k := i.succ.succ
def token (count : Nat) : Ref (width count) := addr (Fin.last _)

theorem addr_fresh (i : Fin k) : addr i ≠ int ∧ addr i ≠ bool := by
  constructor
  · intro h
    have e : i.val.succ.succ = 0 := congrArg Fin.val h
    cases e
  · intro h
    have e : i.val.succ.succ = 1 := congrArg Fin.val h
    cases e

theorem addr_inj {i j : Fin k} : addr i = addr j ↔ i = j := by
  simp [addr]

theorem layout_addr {n} (ns : Nodes n k) (i : Fin k) : layout ns (addr i) = ns i := by
  simp [layout,addr]

theorem disjoint (i : Fin m) (b) : addr (fresh m i b) ≠ token m := by
  rw [token,Ne,addr_inj,Fin.ext_iff]
  simp only [fresh,Fin.val_last]
  split <;> omega

def Unique (a : Slots k m) :=
  ∀ i b j c, a i b = a j c → i = j ∧ b = c

theorem unique (m : Nat) : Unique (fresh m) := by
  intro i b j c eq
  cases b <;> cases c <;> simp [fresh,Fin.ext_iff] at * <;> omega

def shift (a : Slots k (m+1)) : Slots k m := fun i => a i.succ

theorem Unique.shifted {a : Slots k (m+1)} (h : Unique a) : Unique (shift a) := by
  intro i b j c eq
  obtain ⟨e,rfl⟩ := h _ _ _ _ eq
  exact ⟨by simpa using e,rfl⟩

theorem Unique.separate {a : Slots k (m+1)} (h : Unique a) (i b c) :
    a 0 b ≠ shift a i c := by
  intro eq
  exact Fin.succ_ne_zero i (h 0 b i.succ c eq).1.symm

end Fresh.Effect.Branch.Regular.Nested.Args.Source
