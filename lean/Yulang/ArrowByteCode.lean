import Yulang.ArrowPackets

/-!
# A postorder array of instructions

The emitter consumes the previous buffer and pushes exactly one cell per
term constructor. Child operands are ordinary natural numbers. A runtime
address pairs an immutable array reference with an index. The range and
dependency proofs erase. No source tree or decoding function is stored.

The reverse direction uses a separate specification interpreter. It
folds the whole array once, constructing a meaning for every cell. The
step machine needs only `Addr.fetch` and does not run this fold.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Byte

open OperationalTyping (Boundary)

variable {n : Nat} {Key Atom α β : Type}

/-- One layer of a term. `α` is Nat in memory, an address after fetch. -/
inductive Op (n : Nat) (Key Atom α : Type) where
  | var (i : Nat)
  | lit (d : Atom)
  | lam (x : α)
  | app (x y : α)
  | letE (x y : α)
  | branch (x y z : α)
  | pair (x y : α)
  | fst (x : α)
  | snd (x : α)
  | emptyRecord
  | record (j : Nat) (x y : α)
  | field (j : Nat) (x : α)
  | variant (j : Nat) (x : α)
  | request (k : Key) (x : α)
  | boundary (b : Boundary n Key) (x : α)
  | handler (k : Key) (x y z : α)

def Op.children : Op n Key Atom α → List α
  | .var _ => []
  | .lit _ => []
  | .lam x => [x]
  | .app x y => [x, y]
  | .letE x y => [x, y]
  | .branch x y z => [x, y, z]
  | .pair x y => [x, y]
  | .fst x => [x]
  | .snd x => [x]
  | .emptyRecord => []
  | .record _ x y => [x, y]
  | .field _ x => [x]
  | .variant _ x => [x]
  | .request _ x => [x]
  | .boundary _ x => [x]
  | .handler _ x y z => [x, y, z]

def Op.attach (o : Op n Key Atom α) : (∀ i, i ∈ o.children → β) → Op n Key Atom β :=
  match o with
  | .var i => fun _ => .var i
  | .lit d => fun _ => .lit d
  | .lam x => fun f => .lam (f x (by simp [children]))
  | .app x y => fun f => .app (f x (by simp [children])) (f y (by simp [children]))
  | .letE x y => fun f => .letE (f x (by simp [children])) (f y (by simp [children]))
  | .branch x y z => fun f =>
    .branch (f x (by simp [children])) (f y (by simp [children])) (f z (by simp [children]))
  | .pair x y => fun f => .pair (f x (by simp [children])) (f y (by simp [children]))
  | .fst x => fun f => .fst (f x (by simp [children]))
  | .snd x => fun f => .snd (f x (by simp [children]))
  | .emptyRecord => fun _ => .emptyRecord
  | .record j x y => fun f => .record j (f x (by simp [children])) (f y (by simp [children]))
  | .field j x => fun f => .field j (f x (by simp [children]))
  | .variant j x => fun f => .variant j (f x (by simp [children]))
  | .request k x => fun f => .request k (f x (by simp [children]))
  | .boundary b x => fun f => .boundary b (f x (by simp [children]))
  | .handler k x y z => fun f =>
    .handler k (f x (by simp [children])) (f y (by simp [children])) (f z (by simp [children]))

def Op.map (o : Op n Key Atom α) (f : α → β) : Op n Key Atom β :=
  o.attach (fun i _ => f i)

theorem Op.attach_map (o : Op n Key Atom α) (f : ∀ i, i ∈ o.children → β)
    {γ : Type} (g : β → γ) (h : α → γ) (agree : ∀ i hi, g (f i hi) = h i) :
    (o.attach f).map g = o.map h := by
  cases o <;> simp only [map, attach] <;> congr 1 <;> apply agree

def Op.term : Op n Key Atom (Term n Key Atom) → Term n Key Atom
  | .var i => .var i
  | .lit d => .lit d
  | .lam x => .lam x
  | .app x y => .app x y
  | .letE x y => .letE x y
  | .branch x y z => .branch x y z
  | .pair x y => .pair x y
  | .fst x => .fst x
  | .snd x => .snd x
  | .emptyRecord => .emptyRecord
  | .record j x y => .record j x y
  | .field j x => .field j x
  | .variant j x => .variant j x
  | .request k x => .request k x
  | .boundary b x => .boundary b x
  | .handler k x y z => .handler k x y z

abbrev Cells (n : Nat) (Key Atom : Type) := Array (Op n Key Atom Nat)
abbrev Table (n : Nat) (Key Atom : Type) := Array (Term n Key Atom)

/-- Total only for convenience off-domain. `Good` precludes reading
outside the table, including in any cell not chosen as the entry. -/
def atIndex (t : Table n Key Atom) (i : Nat) := t[i]?.getD .emptyRecord

def meaning (c : Cells n Key Atom) : Table n Key Atom :=
  c.foldl (fun t o => t.push (o.map (atIndex t)).term) #[]

theorem meaning_push (c : Cells n Key Atom) (o : Op n Key Atom Nat) :
    meaning (c.push o) = (meaning c).push (o.map (atIndex (meaning c))).term := by
  simp [meaning]

structure Good (c : Cells n Key Atom) : Prop where
  size : (meaning c).size = c.size
  prior : ∀ i (hi : i < c.size), ∀ j ∈ c[i].children, j < i
  agrees : ∀ i (hi : i < c.size),
    atIndex (meaning c) i = (c[i].map (atIndex (meaning c))).term

theorem good_empty : Good (#[] : Cells n Key Atom) := by
  constructor
  · rfl
  · simp
  · simp

theorem old_cell {c : Cells n Key Atom} (g : Good c) (o : Op n Key Atom Nat)
    {i : Nat} (hi : i < c.size) :
    atIndex (meaning (c.push o)) i = atIndex (meaning c) i := by
  simp [atIndex, meaning_push, Array.getElem?_push, g.size, Nat.ne_of_lt hi]

theorem last_cell {c : Cells n Key Atom} (g : Good c) (o : Op n Key Atom Nat) :
    atIndex (meaning (c.push o)) c.size = (o.map (atIndex (meaning c))).term := by
  rw [atIndex, meaning_push, Array.getElem?_push, g.size]; simp

theorem Op.map_congr (o : Op n Key Atom α) (f g : α → β)
    (h : ∀ i ∈ o.children, f i = g i) : o.map f = o.map g := by
  cases o <;> simp [children] at h <;> simp [map,attach] <;> exact h

theorem Good.push {c : Cells n Key Atom} (g : Good c) {o : Op n Key Atom Nat}
    (bound : ∀ i ∈ o.children, i < c.size) : Good (c.push o) := by
  constructor
  · simp [meaning_push,g.size]
  · intro i hi
    rw [Array.size_push] at hi
    by_cases h : i < c.size
    · simp only [Array.getElem_push_lt h]
      exact g.prior i h
    · obtain rfl : i = c.size := by omega
      simpa using bound
  · intro i hi
    rw [Array.size_push] at hi
    by_cases h : i < c.size
    · rw [old_cell g o h, g.agrees i h, Array.getElem_push_lt h]
      apply congrArg Op.term
      apply Op.map_congr
      intro j hj
      exact (old_cell g o (Nat.lt_trans (g.prior i h j hj) h)).symm
    · obtain rfl : i = c.size := by omega
      rw [last_cell g, Array.getElem_push_eq]
      apply congrArg Op.term
      apply Op.map_congr
      intro j hj
      exact (old_cell g o (bound j hj)).symm

/-- The address space may contain other roots and shared children.
The executable fetch only reads the cell indexed by `pc`. -/
structure Addr (n : Nat) (Key Atom : Type) where
  cells : Cells n Key Atom
  pc : Nat
  valid : Good cells
  bound : pc < cells.size

def Addr.fetch (a : Addr n Key Atom) : Op n Key Atom (Addr n Key Atom) :=
  (a.cells[a.pc]'a.bound).attach fun i hi =>
    ⟨a.cells, i, a.valid, Nat.lt_trans (a.valid.prior a.pc a.bound i hi) a.bound⟩

def Addr.read (a : Addr n Key Atom) := atIndex (meaning a.cells) a.pc

theorem Addr.fetch_eq (a : Addr n Key Atom) :
    (a.fetch.map Addr.read).term = a.read := by
  rw [fetch,read,a.valid.agrees a.pc a.bound]
  apply congrArg Op.term
  apply Op.attach_map
  intros
  rfl

def count : Term n Key Atom → Nat
  | .var _ => 1
  | .lit _ => 1
  | .lam x => count x + 1
  | .app x y => count x + count y + 1
  | .letE x y => count x + count y + 1
  | .branch x y z => count x + count y + count z + 1
  | .pair x y => count x + count y + 1
  | .fst x => count x + 1
  | .snd x => count x + 1
  | .emptyRecord => 1
  | .record _ x y => count x + count y + 1
  | .field _ x => count x + 1
  | .variant _ x => count x + 1
  | .request _ x => count x + 1
  | .boundary _ x => count x + 1
  | .handler _ x y z => count x + count y + count z + 1

/-- The only primitive that adds a cell is `push`. Take each child's
address before passing its buffer on to the next child. -/
def emit : Term n Key Atom → Cells n Key Atom → Cells n Key Atom
  | .var i, c => c.push (.var i)
  | .lit d, c => c.push (.lit d)
  | .lam x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.lam xp)
  | .app x y, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    ys.push (.app xp yp)
  | .letE x y, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    ys.push (.letE xp yp)
  | .branch x y z, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    let zs := emit z ys
    let zp := zs.size - 1
    zs.push (.branch xp yp zp)
  | .pair x y, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    ys.push (.pair xp yp)
  | .fst x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.fst xp)
  | .snd x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.snd xp)
  | .emptyRecord, c => c.push .emptyRecord
  | .record j x y, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    ys.push (.record j xp yp)
  | .field j x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.field j xp)
  | .variant j x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.variant j xp)
  | .request k x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.request k xp)
  | .boundary b x, c =>
    let xs := emit x c
    let xp := xs.size - 1
    xs.push (.boundary b xp)
  | .handler k x y z, c =>
    let xs := emit x c
    let xp := xs.size - 1
    let ys := emit y xs
    let yp := ys.size - 1
    let zs := emit z ys
    let zp := zs.size - 1
    zs.push (.handler k xp yp zp)

variable {c d e : Cells n Key Atom} {t : Term n Key Atom}

structure Grows (c d : Cells n Key Atom) : Prop where
  valid : Good d
  le : c.size ≤ d.size
  before : ∀ i, i < c.size → atIndex (meaning d) i = atIndex (meaning c) i

theorem Grows.refl (g : Good c) : Grows c c := ⟨g,Nat.le_refl _,fun _ _ => rfl⟩

theorem Grows.thenDo (cd : Grows c d) (de : Grows d e) : Grows c e :=
  ⟨de.valid, Nat.le_trans cd.le de.le,
    fun i hi => (de.before i (Nat.lt_of_lt_of_le hi cd.le)).trans (cd.before i hi)⟩

structure Written (c d : Cells n Key Atom) (t : Term n Key Atom) : Prop extends Grows c d where
  size : d.size = c.size + count t
  bound : d.size - 1 < d.size
  correct : atIndex (meaning d) (d.size - 1) = t

theorem Written.push (cd : Grows c d) (o : Op n Key Atom Nat)
    (edges : ∀ i ∈ o.children, i < d.size)
    (cost : d.size + 1 = c.size + count t)
    (source : (o.map (atIndex (meaning d))).term = t) :
    Written c (d.push o) t := by
  let tail : Grows d (d.push o) :=
    ⟨cd.valid.push edges,by simp,fun _ hi => old_cell cd.valid o hi⟩
  refine ⟨cd.thenDo tail,?_,?_,?_⟩
  · simpa using cost
  · simp
  · simp [last_cell cd.valid o,source]

theorem emit_ok (t : Term n Key Atom) (start : Good c) : Written c (emit t c) t := by
  induction t generalizing c with
  | var _ | lit _ | emptyRecord =>
    rw [emit]
    apply Written.push (Grows.refl start) <;> first | rfl | simp [Op.children]
  | lam _ ih | fst _ ih | snd _ ih | field _ _ ih | variant _ _ ih | request _ _ ih
  | boundary _ _ ih =>
    have a := ih start
    rw [emit]
    apply Written.push a.toGrows
    · simp [Op.children, a.bound]
    · rw [a.size, count, Nat.add_assoc]
    · simp [Op.map, Op.attach, Op.term, a.correct]
  | app _ _ h j | letE _ _ h j | pair _ _ h j | record _ _ _ h j =>
    have a := h start
    have b := j a.valid
    rw [emit]
    apply Written.push (a.thenDo b.toGrows)
    · simp [Op.children, Nat.lt_of_lt_of_le a.bound b.le, b.bound]
    · simp [b.size,a.size,count,Nat.add_assoc]
    · simp [Op.map,Op.attach,Op.term,b.before _ a.bound,a.correct,b.correct]
  | branch _ _ _ h j k | handler _ _ _ _ h j k =>
    have a := h start
    have b := j a.valid
    have z := k b.valid
    have bz := b.thenDo z.toGrows
    rw [emit]
    apply Written.push (a.thenDo bz)
    · simp [Op.children,Nat.lt_of_lt_of_le a.bound bz.le,
        Nat.lt_of_lt_of_le b.bound z.le,z.bound]
    · simp [z.size,b.size,a.size,count,Nat.add_assoc]
    · simp [Op.map,Op.attach,Op.term,bz.before _ a.bound,z.before _ b.bound,
        a.correct,b.correct,z.correct]

theorem push_induction {P : Array α → Prop} (init : P #[])
    (next : ∀ c o, P c → P (c.push o)) (a : Array α) : P a := by
  have aux (xs : List α) : P xs.reverse.toArray := by
    induction xs with
    | nil => exact init
    | cons x xs ih =>
      rw [List.reverse_cons]
      have eq : xs.reverse.toArray.push x = (xs.reverse ++ [x]).toArray := by
        apply Array.toList_inj.mp; simp
      rw [← eq]
      exact next xs.reverse.toArray x ih
  simpa using aux a.toList.reverse

/-- The index order alone suffices to validate every cell. Neither
a type derivation nor an assumed readback correspondence is needed. -/
theorem good_iff (table : Cells n Key Atom) : Good table ↔
    ∀ i (hi : i < table.size), ∀ j ∈ table[i].children, j < i := by
  refine ⟨Good.prior,?_⟩
  induction table using push_induction with
  | init => exact fun _ => good_empty
  | next xs o ih =>
    intro order
    apply Good.push
    · apply ih
      intro i hi
      simpa [Array.getElem_push_lt hi] using order i (by simp; omega)
    · simpa using order xs.size (by simp)

def compile (t : Term n Key Atom) : Addr n Key Atom :=
  let xs := emit t #[]
  ⟨xs, xs.size - 1, (emit_ok t good_empty).valid, (emit_ok t good_empty).bound⟩

theorem read_compile (t : Term n Key Atom) : (compile t).read = t :=
  (emit_ok t good_empty).correct

theorem compile_size (t : Term n Key Atom) : (compile t).cells.size = count t := by
  simpa [compile] using (emit_ok t good_empty).size

/-- Array-only definition of canonical layout. Each instruction consumes
exactly the roots of adjacent postorder subtrees in source order. -/
inductive Layout : Cells n Key Atom → Cells n Key Atom → Prop
  | leaf {c : Cells n Key Atom} (o) (h : o.children = []) : Layout c (c.push o)
  | one {c d : Cells n Key Atom} (o) (x : Layout c d) (h : o.children = [d.size-1]) : Layout c (d.push o)
  | two {c d e : Cells n Key Atom} (o) (x : Layout c d) (y : Layout d e)
      (h : o.children = [d.size-1,e.size-1]) : Layout c (e.push o)
  | three {c d e f : Cells n Key Atom} (o) (x : Layout c d) (y : Layout d e) (z : Layout e f)
      (h : o.children = [d.size-1,e.size-1,f.size-1]) : Layout c (f.push o)

theorem Layout.of_term (t : Term n Key Atom) : Layout c (emit t c) := by
  induction t generalizing c with
  | var _ | lit _ | emptyRecord =>
    rw [emit]; exact .leaf _ rfl
  | lam _ ih | fst _ ih | snd _ ih | field _ _ ih | variant _ _ ih | request _ _ ih
  | boundary _ _ ih =>
    rw [emit]; exact .one _ ih rfl
  | app _ _ h j | letE _ _ h j | pair _ _ h j | record _ _ _ h j =>
    rw [emit]; exact .two _ h j rfl
  | branch _ _ _ h j k | handler _ _ _ _ h j k =>
    rw [emit]; exact .three _ h j k rfl

theorem Layout.exists_term (shape : Layout c d) : ∃ x, emit x c = d := by
  induction shape with
  | leaf o h =>
    cases o <;> simp [Op.children] at h
    · exact ⟨.var _,rfl⟩
    · exact ⟨.lit _,rfl⟩
    · exact ⟨.emptyRecord,rfl⟩
  | one o _ h ih =>
    obtain ⟨x,rfl⟩ := ih
    cases o <;> simp [Op.children] at h <;> subst_vars
    · exact ⟨.lam x,rfl⟩
    · exact ⟨.fst x,rfl⟩
    · exact ⟨.snd x,rfl⟩
    · exact ⟨.field _ x,rfl⟩
    · exact ⟨.variant _ x,rfl⟩
    · exact ⟨.request _ x,rfl⟩
    · exact ⟨.boundary _ x,rfl⟩
  | two o _ _ h ih jh =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := jh
    cases o <;> simp [Op.children] at h <;> obtain ⟨rfl,rfl⟩ := h
    · exact ⟨.app x y,rfl⟩
    · exact ⟨.letE x y,rfl⟩
    · exact ⟨.pair x y,rfl⟩
    · exact ⟨.record _ x y,rfl⟩
  | three o _ _ _ h ih jh kh =>
    obtain ⟨x,rfl⟩ := ih
    obtain ⟨y,rfl⟩ := jh
    obtain ⟨z,rfl⟩ := kh
    cases o <;> simp [Op.children] at h <;> obtain ⟨rfl,rfl,rfl⟩ := h
    · exact ⟨.branch x y z,rfl⟩
    · exact ⟨.handler _ x y z,rfl⟩

def Addr.Canonical (a : Addr n Key Atom) :=
  Layout #[] a.cells ∧ a.pc = a.cells.size - 1

theorem compile_canonical (t : Term n Key Atom) : (compile t).Canonical :=
  ⟨Layout.of_term t,rfl⟩

theorem compile_read {a : Addr n Key Atom} (h : a.Canonical) :
    compile a.read = a := by
  rcases a with ⟨cells,pc,valid,bound⟩
  rcases h with ⟨layout,root⟩
  obtain ⟨t,rfl⟩ := Layout.exists_term (c := #[]) (d := cells) layout
  change pc = (emit t #[]).size - 1 at root
  subst pc
  change compile (compile t).read = compile t
  rw [read_compile]

end Yulang.UnifiedInference.ArrowPackets.Byte
