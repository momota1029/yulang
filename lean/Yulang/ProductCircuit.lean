import Std

/-!
# Products shared across pure calls

Each instruction constructs one immutable product from an ordered list of
input slots and earlier registers. A return selects any list of slots and
registers. Slot names can themselves be finite argument positions. The
caller supplies the arguments at each use. Purity, successful extraction,
the choice of field order and any separate depth guard are premises.
-/
namespace Yulang.ProductCircuit

variable {ι κ α β : Type} {n m : Nat}

inductive Ref (ι : Type) (n : Nat) where
  | input (slot : ι)
  | prior (index : Fin n)

def Ref.read (x : ι → α) (v : Vector α n) : Ref ι n → α
  | .input i => x i
  | .prior i => v[i.val]

def Ref.rename (f : Fin n → Fin m) : Ref ι n → Ref ι m
  | .input i => .input i
  | .prior i => .prior (f i)

inductive Code (ι : Type) : Nat → Type where
  | ret {n : Nat} (out : List (Ref ι n)) : Code ι n
  | tuple {n : Nat} (args : List (Ref ι n)) (next : Code ι (n + 1)) : Code ι n

/-- Pay once when a register is filled, however often it is read. -/
def Code.run (x : ι → α) (pack : List α → α) :
    {n : Nat} → Code ι n → Vector α n → List α × Nat
  | _, .ret out, v => (out.map (Ref.read x v), 0)
  | _, .tuple args next, v =>
    let val := pack (args.map (Ref.read x v))
    let res := next.run x pack (v.push val)
    (res.1, res.2 + 1)

def Code.steps : {n : Nat} → Code ι n → Nat
  | _, .ret _ => 0
  | _, .tuple _ next => next.steps + 1

theorem Code.work (p : Code ι n) (x : ι → α) (pack : List α → α) (v : Vector α n) :
    (p.run x pack v).2 = p.steps := by
  induction p with
  | ret => rfl
  | tuple _ _ ih => simp only [run, steps, ih]

def Code.project (p : Code ι 0) (x : ι → α) (pack : List α → α) : List α :=
  (p.run x pack #v[]).1

theorem Code.run_map (p : Code ι n) (x : ι → α) (pack : List α → α)
    (g : α → β) (op : List β → β) (pres : ∀ xs, g (pack xs) = op (xs.map g))
    (v : Vector α n) :
    (p.run x pack v).1.map g = (p.run (g ∘ x) op (v.map g)).1 := by
  have read {k} (t : Vector α k) :
      g ∘ Ref.read x t = Ref.read (g ∘ x) (t.map g) := by
    funext r
    cases r <;> simp [Ref.read]
  induction p with
  | ret => simp only [run, List.map_map, read]
  | tuple _ _ ih => simp only [run, ih, Vector.map_push, pres, List.map_map, read]

inductive Tree (ι : Type) where
  | input (i : ι)
  | tuple (args : List (Tree ι))

def Tree.eval (x : ι → α) (pack : List α → α) : Tree ι → α
  | .input i => x i
  | .tuple args => pack (args.map (Tree.eval x pack))

def Code.expand (p : Code ι 0) : List (Tree ι) := p.project Tree.input Tree.tuple

def Tree.subst (actual : ι → Tree κ) : Tree ι → Tree κ :=
  Tree.eval actual Tree.tuple

private theorem empty_map (f : α → β) : Vector.map f #v[] = #v[] := by
  apply Vector.ext
  intro i hi
  omega

/-- The evaluator also works over symbolic arguments, including repeated
slots and nontrivial product expressions. -/
theorem Code.expand_exact (p : Code ι 0) (x : ι → α) (pack : List α → α) :
    p.project x pack = p.expand.map (Tree.eval x pack) := by
  have h := p.run_map Tree.input Tree.tuple (Tree.eval x pack) pack
    (fun args => by simp [Tree.eval]) #v[]
  have input : Tree.eval x pack ∘ Tree.input = x := by funext i; simp [Tree.eval]
  rw [input, empty_map] at h
  exact h.symm

theorem Code.substitution (p : Code ι 0) (actual : ι → Tree κ)
    (x : κ → α) (pack : List α → α) :
    p.project (fun i => (actual i).eval x pack) pack =
      (p.expand.map (Tree.subst actual)).map (Tree.eval x pack) := by
  unfold Tree.subst
  rw [← p.expand_exact actual Tree.tuple]
  simpa only [project, empty_map, Function.comp_def] using (p.run_map actual Tree.tuple (Tree.eval x pack) pack
    (fun args => by simp [Tree.eval]) #v[]).symm

/-- Under a new instruction both stores extend by one register. -/
def lift (f : Ref ι n → Ref κ m) : Ref ι (n + 1) → Ref κ (m + 1)
  | .input a => (f (.input a)).rename Fin.castSucc
  | .prior i => Fin.lastCases (motive := fun _ => Ref κ (m + 1)) (.prior (Fin.last m))
      (fun j => (f (.prior j)).rename Fin.castSucc) i

def Code.remap : {n m : Nat} → Code ι n → (Ref ι n → Ref κ m) → Code κ m
  | _, _, .ret out, f => .ret (out.map f)
  | _, _, .tuple args next, f => .tuple (args.map f) (next.remap (lift f))

theorem Code.run_remap (p : Code ι n) (x : ι → α) (pack : List α → α)
    (f : Ref ι n → Ref κ m) (y : κ → α) (v : Vector α n) (w : Vector α m)
    (agree : Ref.read y w ∘ f = Ref.read x v) :
    (p.remap f).run y pack w = p.run x pack v := by
  induction p generalizing m with
  | ret => simp only [remap, run, List.map_map, agree]
  | tuple args next ih =>
    have read (r) (a : α) :
        Ref.read y (w.push a) ((f r).rename Fin.castSucc) = Ref.read x v r := by
      rw [← agree, Function.comp_apply]
      cases f r <;> simp [Ref.read, Ref.rename, Vector.getElem_push_lt]
    simp only [remap, run, List.map_map, agree]
    rw [ih]
    funext r
    cases r with
    | input a => exact read (.input a) _
    | prior i =>
      refine Fin.lastCases ?_ (fun j => ?_) i
      · simp [lift, Ref.read]
      · simp only [Function.comp_apply, lift, Fin.lastCases_castSucc, read]
        simp [Ref.read, Vector.getElem_push_lt]

/-- Install a callee behind the caller's prefix. Arguments may alias
each other or designate a product already in the caller's store. -/
def Code.call (p : Code ι 0) (actual : ι → Ref κ m) : Code κ m :=
  p.remap fun
    | .input a => actual a
    | .prior i => Fin.elim0 i

theorem Code.call_exact (p : Code ι 0) (actual : ι → Ref κ m) (y : κ → α)
    (pack : List α → α) (w : Vector α m) :
    let x := Ref.read y w ∘ actual
    (p.call actual).run y pack w = (p.expand.map (Tree.eval x pack), p.steps) := by
  dsimp only [call]
  rw [p.run_remap (Ref.read y w ∘ actual) pack _ y #v[] w, ← expand_exact, project,
    ← p.work (Ref.read y w ∘ actual) pack #v[]]
  · funext r
    cases r with
    | input => rfl
    | prior i => exact Fin.elim0 i

/-- A key names the ordered children, with multiplicity, of a saved
register. Numbering starts at zero and never changes on an append. -/
abbrev Keys (ι : Type) (n : Nat) := Fin n → List (Ref ι n)

def Keys.extend (ks : Keys ι n) (args : List (Ref ι n)) : Keys ι (n + 1) :=
  fun i => (Fin.lastCases (motive := fun _ => List (Ref ι n)) args ks i).map
    (Ref.rename Fin.castSucc)

def Valid (ks : Keys ι n) (x : ι → α) (pack : List α → α) (v : Vector α n) :=
  ∀ i : Fin n, v[i.val] = pack ((ks i).map (Ref.read x v))

theorem Valid.empty (x : ι → α) (pack : List α → α) :
    Valid Fin.elim0 x pack #v[] := fun i => Fin.elim0 i

theorem Valid.extend {ks : Keys ι n} {x : ι → α} {pack : List α → α} {v : Vector α n}
    (h : Valid ks x pack v) (args : List (Ref ι n)) :
    Valid (ks.extend args) x pack (v.push (pack (args.map (Ref.read x v)))) := by
  have read (a : α) :
      Ref.read x (v.push a) ∘ Ref.rename Fin.castSucc = Ref.read x v := by
    funext r
    cases r <;> simp [Ref.read, Ref.rename, Vector.getElem_push_lt]
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [Keys.extend, read]
  · simpa only [Keys.extend, Fin.lastCases_castSucc, List.map_map, read,
      Fin.val_castSucc, Vector.getElem_push_lt j.isLt] using h j

/-- Delete one duplicate instruction. The skipped register denotes the
old hit and subsequent register numbers shift down by one. -/
def redirect (hit : Fin n) : Fin (n + 1) → Fin n :=
  Fin.lastCases (motive := fun _ => Fin n) hit id

theorem reuse {ks : Keys ι n} {x : ι → α} {pack : List α → α} {v : Vector α n}
    (h : Valid ks x pack v) {i : Fin n} {args : List (Ref ι n)}
    (hit : ks i = args) (next : Code ι (n + 1)) :
    let saved := (next.remap (Ref.rename (redirect i))).run x pack v
    (Code.tuple args next).run x pack v = (saved.1, saved.2 + 1) := by
  have eq := next.run_remap x pack (Ref.rename (redirect i)) x (v.push (pack (args.map (Ref.read x v)))) v
  have he := h i
  rw [hit] at he
  simp only [Code.run]
  rw [eq]
  funext r
  cases r with
  | input => rfl
  | prior j =>
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simp [Ref.rename, Ref.read, redirect, he]
    · simp [Ref.rename, Ref.read, redirect, Vector.getElem_push_lt]

namespace Doubling

/-- The same child supplies both fields at every level. -/
def repeatPair : (k : Nat) → {n : Nat} → Ref ι n → Code ι n
  | 0, _, r => .ret [r]
  | k + 1, n, r => .tuple [r, r] (repeatPair k (.prior (Fin.last n)))

def nodes (xs : List Nat) := xs.sum + 1

def cost : Tree ι → Nat := Tree.eval (fun _ => 0) nodes

private theorem tally (k : Nat) (r : Ref ι n) (v : Vector Nat n) :
    (repeatPair k r).run (fun _ => 0) nodes v =
      ([2 ^ k * (r.read (fun _ => 0) v + 1) - 1], k) := by
  induction k generalizing n with
  | zero => simp [repeatPair, Code.run]
  | succ k ih =>
    simp only [repeatPair, Code.run, ih, Ref.read, Fin.val_last, Vector.getElem_push_eq,
      nodes, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero,
      Nat.pow_succ, Nat.mul_assoc]
    rw [show ∀ a : Nat, a + a + 1 + 1 = 2 * (a + 1) from by intro a; omega]

/-- Exact counts of product constructions, excluding input reads and
storage costs. The list has one returned tree. -/
theorem counts (k : Nat) (i : ι) :
    let p := repeatPair k (.input i : Ref ι 0)
    p.steps = k ∧ p.expand.map cost = [2 ^ k - 1] := by
  let r := (Ref.input i : Ref ι 0)
  have h := tally k r #v[]
  simp only [r, Ref.read, Nat.zero_add, Nat.mul_one] at h
  constructor
  · rw [← Code.work _ (fun _ => 0) nodes #v[], h]
  · unfold cost
    rw [← Code.expand_exact, Code.project, h]

end Doubling

end Yulang.ProductCircuit
