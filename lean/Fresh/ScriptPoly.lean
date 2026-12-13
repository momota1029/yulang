import Fresh.EffectTrace

/-! §4.2, §4.7. One abstract input, arbitrary live arguments and a fixed
    result type. Changing the abstract argument can grow a tree without
    changing the representation of the live arguments. Requests during
    argument evaluation stay in the same order. -/
namespace Fresh.ScriptPoly
open Effect

inductive Shape where
  | rigid
  | atom
  | pair (a b : Shape)
  deriving DecidableEq

inductive Tree (V : Type) where
  | atom (v : V)
  | pair (x y : Tree V)

variable {n : Nat} {S V R I : Type}

/-- The fixed parts of the signature are checked separately. A false
    bit denotes a missing annotation or a hole in a value type. -/
structure Header where
  inputs : List Bool
  result : Bool

def Header.full (h : Header) : Bool := h.result && h.inputs.all id

def Instance (h : Header) (t : Shape) : Prop :=
  t = .rigid ∨ (h.result = true ∧ ∀ b ∈ h.inputs, b = true)

inductive Arg (n : Nat) (S V : Type) where
  | bound
  | atom (get : S → V)
  | pair (a b : Arg n S V)
  | step (work : S → Trace n (Option S)) (next : Arg n S V)

def Arg.shape : Arg n S V → Shape
  | .bound => .rigid
  | .atom _ => .atom
  | .pair a b => .pair a.shape b.shape
  | .step _ a => a.shape

def Arg.accept (full : Bool) : Arg n S V → Bool
  | .bound => true
  | .atom _ | .pair .. => full
  | .step _ a => a.accept full

theorem exact (h : Header) (a : Arg n S V) :
    a.accept h.full = true ↔ Instance h a.shape := by
  induction a with
  | bound => simp [Arg.accept,Arg.shape,Instance]
  | atom => simp [Arg.accept,Arg.shape,Instance,Header.full]
  | pair => simp [Arg.accept,Arg.shape,Instance,Header.full]
  | step _ _ ih => exact ih

inductive Work (n : Nat) (S : Type) where
  | skip
  | run (f : S → Trace n (Option S))
  | seq (a b : Work n S)

def Work.append : Work n S → Work n S → Work n S
  | .skip,b => b
  | a,.skip => a
  | a,b => .seq a b

def Arg.erase : Arg n S V → Work n S
  | .bound | .atom _ => .skip
  | .pair a b => a.erase.append b.erase
  | .step f a => (Work.run f).append a.erase

inductive Exit (R : Type) where
  | returned (r : R)
  | fatal
  | timeout

abbrev Run (n : Nat) (R : Type) := Trace n (Exit R)

def perform (f : S → Trace n (Option S)) (s : S) (k : S → Run n R) : Run n R :=
  (f s).bind fun v => match v with
    | none => .ret .fatal
    | some s' => k s'

def Arg.eval (x : Tree V) : Arg n S V → S → (Tree V → S → Run n R) → Run n R
  | .bound,s,k => k x s
  | .atom f,s,k => k (.atom (f s)) s
  | .pair a b,s,k => a.eval x s fun l u => b.eval x u fun r v => k (.pair l r) v
  | .step f a,s,k => perform f s fun u => a.eval x u k

def Tree.shape : Tree V → Shape
  | .atom _ => .atom
  | .pair a b => .pair a.shape b.shape

def Shape.instantiate (t : Shape) : Shape → Shape
  | .rigid => t
  | .atom => .atom
  | .pair a b => .pair (instantiate t a) (instantiate t b)

/-- Only trees of the instantiated argument type can reach the
    recursive entry, including after a suspended argument resumes. -/
theorem argument (x : Tree V) (a : Arg n S V) (s : S) (k l : Tree V → S → Run n R)
    (agree : ∀ y, y.shape = Shape.instantiate x.shape a.shape → ∀ u, k y u = l y u) :
    a.eval x s k = a.eval x s l := by
  induction a generalizing s k l with
  | bound => exact agree x rfl s
  | atom f => exact agree (.atom (f s)) rfl s
  | pair a b left right =>
    rw [Arg.eval,Arg.eval]
    apply left
    intro leftTree h u
    apply right
    intro rightTree g v
    apply agree
    simp only [Tree.shape,Arg.shape,Shape.instantiate,h,g]
  | step f a ih =>
    rw [Arg.eval,Arg.eval]
    apply congrArg (perform f s)
    exact funext fun u => ih u k l agree

def Work.eval : Work n S → S → (S → Run n R) → Run n R
  | .skip,s,k => k s
  | .run f,s,k => perform f s k
  | .seq a b,s,k => a.eval s fun u => b.eval u k

theorem sequence (a b : Work n S) (s : S) (k : S → Run n R) :
    (a.append b).eval s k = a.eval s fun u => b.eval u k := by
  cases a <;> cases b <;> rfl

theorem forget (x : Tree V) (a : Arg n S V) (s : S) (k : S → Run n R) :
    a.eval x s (fun _ => k) = a.erase.eval s k := by
  induction a generalizing s k with
  | bound | atom => rfl
  | pair a b left right =>
    simp only [Arg.eval,Arg.erase,sequence,right,left]
  | step f a ih =>
    simp only [Arg.eval,Arg.erase,sequence,Work.eval,ih]

/-- A call can be followed by arbitrary computation on its result.
    The entry address is independent of the instantiated type. -/
inductive Body (I A S R : Type) where
  | ret (f : S → R)
  | branch (p : S → Bool) (yes no : Body I A S R)
  | call (target : I) (arg : A) (live : S → S) (after : S → R → R)

abbrev Source (n : Nat) (I S V R : Type) := Body I (Arg n S V) S R
abbrev Code (n : Nat) (I S R : Type) := Body I (Work n S) S R

def infer (full : I → Bool) : Source n I S V R → Bool
  | .ret _ => true
  | .branch _ a b => infer full a && infer full b
  | .call i arg .. => arg.accept (full i)

def Typed (h : I → Header) : Source n I S V R → Prop
  | .ret _ => True
  | .branch _ a b => Typed h a ∧ Typed h b
  | .call i arg .. => Instance (h i) arg.shape

theorem complete (h : I → Header) (b : Source n I S V R) :
    infer (fun i => (h i).full) b = true ↔ Typed h b := by
  induction b <;> simp_all [infer,Typed,exact]

def lower : Source n I S V R → Code n I S R
  | .ret r => .ret r
  | .branch p a b => .branch p (lower a) (lower b)
  | .call i arg next post => .call i arg.erase next post

def thenReturn (t : Run n R) (f : R → R) : Run n R :=
  t.bind fun
    | .returned r => .ret (.returned (f r))
    | .fatal => .ret .fatal
    | .timeout => .ret .timeout

def source (call : I → Tree V → S → Run n R) (x : Tree V) (s : S) :
    Source n I S V R → Run n R
  | .ret f => .ret (.returned (f s))
  | .branch p a b => if p s then source call x s a else source call x s b
  | .call i arg next post => arg.eval x s fun y u => thenReturn (call i y (next u)) (post u)

def execute (call : I → S → Run n R) (s : S) : Code n I S R → Run n R
  | .ret f => .ret (.returned (f s))
  | .branch p a b => if p s then execute call s a else execute call s b
  | .call i arg next post => arg.eval s fun u => thenReturn (call i (next u)) (post u)

theorem body (call : I → Tree V → S → Run n R) (jump : I → S → Run n R)
    (agree : ∀ i y u, call i y u = jump i u) (x : Tree V) (s : S) (b : Source n I S V R) :
    source call x s b = execute jump s (lower b) := by
  induction b with
  | ret => rfl
  | branch _ _ _ left right => simp only [source,execute,lower,left,right]
  | call i arg next post =>
    simp only [source,execute,lower,agree]
    exact forget x arg s _

def reference (p : I → Source n I S V R) : Nat → I → Tree V → S → Run n R
  | 0,_,_,_ => .ret .timeout
  | fuel+1,i,x,s => source (reference p fuel) x s (p i)

def machine (p : I → Code n I S R) : Nat → I → S → Run n R
  | 0,_,_ => .ret .timeout
  | fuel+1,i,s => execute (machine p fuel) s (p i)

theorem simulate (p : I → Source n I S V R) (fuel : Nat) (i : I) (x : Tree V) (s : S) :
    reference p fuel i x s = machine (fun j => lower (p j)) fuel i s := by
  induction fuel generalizing i x s with
  | zero => rfl
  | succ _ ih => exact body _ _ ih x s (p i)

def Arg.nodes : Arg n S V → Nat
  | .bound | .atom _ => 1
  | .pair a b => 1 + a.nodes + b.nodes
  | .step _ a => 1 + a.nodes

def Work.nodes : Work n S → Nat
  | .skip | .run _ => 1
  | .seq a b => 1 + a.nodes + b.nodes

theorem append_cost (a b : Work n S) :
    (a.append b).nodes ≤ 1 + a.nodes + b.nodes := by
  cases a <;> cases b <;> simp [Work.append,Work.nodes] <;> omega

theorem erase_cost (a : Arg n S V) : a.erase.nodes ≤ 2 * a.nodes := by
  induction a with
  | bound | atom => simp [Arg.erase,Arg.nodes,Work.nodes]
  | pair a b _ _ =>
    have := append_cost a.erase b.erase
    rw [Arg.erase,Arg.nodes]
    omega
  | step f a _ =>
    have := append_cost (.run f) a.erase
    rw [Work.nodes] at this
    rw [Arg.erase,Arg.nodes]
    omega

def Body.size {A : Type} (count : A → Nat) : Body I A S R → Nat
  | .ret _ => 1
  | .branch _ a b => 1 + a.size count + b.size count
  | .call _ a .. => 1 + count a

theorem bound (b : Source n I S V R) :
    (lower b).size Work.nodes ≤ 2 * b.size Arg.nodes := by
  induction b with
  | ret => simp [lower,Body.size]
  | branch => simp only [lower,Body.size]; omega
  | call _ a _ _ =>
    have := erase_cost a
    simp only [lower,Body.size]
    omega

variable {m : Nat}
abbrev Group (m n : Nat) (S V R : Type) := Fin m → Source n (Fin m) S V R

def accepted (h : Fin m → Header) (p : Group m n S V R) : Bool :=
  (List.finRange m).all fun i => infer (fun j => (h j).full) (p i)

theorem all_checked (h : Fin m → Header) (p : Group m n S V R) :
    accepted h p = true ↔ ∀ i, Typed h (p i) := by
  simp [accepted,complete]

/-- Compile every definition exactly once, including unused members. -/
def emit (p : Group m n S V R) := List.ofFn fun i => lower (p i)

theorem count (p : Group m n S V R) : (emit p).length = m := by
  exact List.length_ofFn

def entry (p : Group m n S V R) (i : Fin m) : Code n (Fin m) S R :=
  (emit p)[i.val]'(by rw [count]; exact i.isLt)

theorem fetch (p : Group m n S V R) (i : Fin m) : entry p i = lower (p i) := by
  simp only [entry,emit,List.getElem_ofFn,Fin.eta]

theorem compile (h : Fin m → Header) (p : Group m n S V R) :
    accepted h p = true ↔ (∀ i, Typed h (p i)) ∧ (emit p).length = m ∧
      (∀ i, (entry p i).size Work.nodes ≤ 2 * (p i).size Arg.nodes) ∧
      ∀ fuel i x s, reference p fuel i x s = machine (entry p) fuel i s := by
  rw [all_checked]
  refine ⟨fun ok => ⟨ok,count p,?_,?_⟩,fun yes => yes.1⟩
  · intro i
    rw [fetch]
    exact bound (p i)
  · intro fuel i x s
    rw [show entry p = fun j => lower (p j) from funext (fetch p)]
    exact simulate p fuel i x s

end Fresh.ScriptPoly
