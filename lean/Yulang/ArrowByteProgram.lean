import Yulang.ArrowByteCode

/-!
# Entry points for recursive groups

Each program constructor has one cell holding its compiled expression
address. Slot zero is the final body. Slot `i+1` defines a recursive
group, with `i` the next program address. Thus a program instruction
needs no extra tag or next pointer. A single `fetch` does not read the
expression, even at the final body.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Byte

variable {n : Nat} {Key Atom : Type}

abbrev Roots (n : Nat) (Key Atom : Type) := Array (Addr n Key Atom)

structure PC (n : Nat) (Key Atom : Type) where
  roots : Roots n Key Atom
  index : Nat
  bound : index < roots.size

inductive Entry (n : Nat) (Key Atom : Type) where
  | finish (body : Addr n Key Atom)
  | group (rhs : Addr n Key Atom) (next : PC n Key Atom)

def PC.fetch (p : PC n Key Atom) : Entry n Key Atom :=
  let op := p.roots[p.index]'p.bound
  match eq : p.index with
  | 0 => .finish op
  | i+1 => .group op ⟨p.roots,i,Nat.lt_trans (by omega) p.bound⟩

def restore (xs : Roots n Key Atom) : (i : Nat) → i < xs.size → Program n Key Atom
  | 0, _ => .finish xs[0].read
  | i+1, h => .group xs[i+1].read (restore xs i (Nat.lt_trans (Nat.lt_succ_self i) h))

def PC.read (p : PC n Key Atom) := restore p.roots p.index p.bound

def Entry.read : Entry n Key Atom → Program n Key Atom
  | .finish a => .finish a.read
  | .group a p => .group a.read p.read

theorem PC.fetch_eq (p : PC n Key Atom) : p.fetch.read = p.read := by
  obtain ⟨xs,_|i,h⟩ := p <;> rfl

theorem restore_push (a : Addr n Key Atom) (xs : Roots n Key Atom)
    {i : Nat} (hi : i < xs.size) :
    restore (xs.push a) i (by simp; omega) = restore xs i hi := by
  induction i with
  | zero => simp [restore, Array.getElem_push_lt hi]
  | succ i ih =>
    rw [restore,restore,ih (Nat.lt_trans (Nat.lt_succ_self _) hi),Array.getElem_push_lt hi]

def link (x : Addr n Key Atom) (tail : PC n Key Atom) : PC n Key Atom :=
  let index := tail.roots.size
  ⟨tail.roots.push x,index,by simp [index]⟩

def build : Program n Key Atom → PC n Key Atom
  | .finish t => ⟨#[compile t],0,by simp⟩
  | .group x p => link (compile x) (build p)

theorem build_top (p : Program n Key Atom) :
    (build p).index + 1 = (build p).roots.size := by
  cases p <;> simp [build,link]

theorem PC.group_read (x : Addr n Key Atom) (p : PC n Key Atom)
    (top : p.index + 1 = p.roots.size) :
    (PC.mk (p.roots.push x) p.roots.size (by simp)).read = .group x.read p.read := by
  change restore (p.roots.push x) p.roots.size _ = .group _ _
  simp [← top, restore, restore_push x p.roots p.bound, PC.read]
  simp [top]

theorem read_build (p : Program n Key Atom) : (build p).read = p := by
  induction p with
  | finish t => exact congrArg Program.finish (read_compile t)
  | group x p ih =>
    rw [build,link, PC.group_read (compile x) (build p) (build_top p),read_compile,ih]

def PC.Canonical (p : PC n Key Atom) :=
  p.index + 1 = p.roots.size ∧ ∀ a ∈ p.roots, a.Canonical

theorem build_canonical (p : Program n Key Atom) : (build p).Canonical := by
  refine ⟨build_top _,?_⟩
  induction p with
  | finish t => simp [build,compile_canonical]
  | group x p ih =>
    intro a ha
    rcases Array.mem_push.mp ha with old | rfl
    · exact ih a old
    · exact compile_canonical _

theorem build_read {p : PC n Key Atom} (h : p.Canonical) : build p.read = p := by
  rcases p with ⟨xs,i,b⟩
  induction xs using push_induction generalizing i with
  | init => simp at b
  | next xs a ih =>
    change i + 1 = (xs.push a).size ∧ ∀ z ∈ xs.push a, Addr.Canonical z at h
    have ah := compile_read (h.2 a (by simp))
    have top := h.1
    rw [Array.size_push] at top
    obtain rfl := Nat.succ.inj top
    by_cases e : xs.size = 0
    · have empty : xs = #[] := Array.size_eq_zero_iff.mp e
      subst xs
      change (build (.finish a.read)) = _
      rw [build,ah]
      rfl
    · let p : PC n Key Atom := ⟨xs,xs.size - 1,by omega⟩
      have last : p.index + 1 = xs.size := by dsimp [p]; omega
      have smaller : p.Canonical :=
        ⟨last,fun x hx => h.2 x (Array.mem_push.mpr (.inl hx))⟩
      rw [PC.group_read a p last,build,ih _ _ smaller,ah]
      rfl

/-- Count program constructors as well as term instructions. -/
def total : Program n Key Atom → Nat
  | .finish t => count t + 1
  | .group t p => total p + count t + 1

def PC.storage (p : PC n Key Atom) :=
  p.roots.foldl (fun acc a => acc + a.cells.size + 1) 0

theorem build_size (p : Program n Key Atom) : (build p).storage = total p := by
  induction p with
  | finish x =>
    change 0 + (compile x).cells.size + 1 = count x + 1
    simp [compile_size]
  | group x p ih =>
    rw [build,link,PC.storage,Array.foldl_push,compile_size]
    exact congrArg (fun i => i + count x + 1) ih

end Yulang.UnifiedInference.ArrowPackets.Byte
