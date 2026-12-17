import Yulang.SequentialExecution

/-!
# A sequential machine with persistent delimiter windows

The current window is a stack of ordinary frames. Only a handler or
a signed boundary closes it. A cut takes a reference to the complete
immutable spine. As in effect/stack.rs, a snapshot is outermost first,
and a fresh continuation can be installed above an arbitrary resumer.
An unlabelled seam records the return to the resumer. It cannot handle
any operation. Multi-shot use never mutates the saved windows.

This is a typed data structure, not a memory layout for a Rust Vec.
The correspondence uses the resolved core's signed occurrences. It
does not assume an identification with the VM's mutable owner mask.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Windows

open Directed OperationalTyping
open RecursiveExecution (Code)

mutual
inductive Work (n : Nat) (Key Atom : Type) : Shape → Type where
  | value : Item n Key Atom s → Work n Key Atom s
  | ask : Occurrence n Key → Atom → Shot n Key Atom s → Work n Key Atom s
  | eval (e : Expr n Key Atom Γ s) (env : ∀ {t}, Var Γ t → Work n Key Atom t) :
      Work n Key Atom s
  | fix (depth : Nat) (rhs : Expr n Key Atom (a :: Γ) a)
      (env : ∀ {t}, Var Γ t → Work n Key Atom t) : Work n Key Atom a
  | code (program : Code n Key Atom Γ s) (env : ∀ {t}, Var Γ t → Work n Key Atom t) :
      Work n Key Atom s
  | frame : Work n Key Atom a → Plain n Key Atom a b → Work n Key Atom b
  | seal : Work n Key Atom a → Wall n Key Atom a b → Work n Key Atom b

inductive Item (n : Nat) (Key Atom : Type) : Shape → Type where
  | atom : Atom → Item n Key Atom .atom
  | pair : Item n Key Atom a → Item n Key Atom b → Item n Key Atom (.pair a b)
  | closure (body : Expr n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Work n Key Atom t) : Item n Key Atom (.arrow a b)
  | resume : Shot n Key Atom a → Item n Key Atom (.arrow .atom a)

inductive Plain (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | apply : Work n Key Atom a → Plain n Key Atom (.arrow a b) b
  | left : Work n Key Atom b → Plain n Key Atom a (.pair a b)
  | right : Item n Key Atom a → Plain n Key Atom b (.pair a b)
  | fst : Plain n Key Atom (.pair a b) a
  | snd : Plain n Key Atom (.pair a b) b
  | letE (body : Expr n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Work n Key Atom t) : Plain n Key Atom a b
  | emit : Key → Plain n Key Atom .atom .atom
  | resume : Shot n Key Atom a → Plain n Key Atom .atom a
  | group (tail : Code n Key Atom (a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Work n Key Atom t) : Plain n Key Atom a b

inductive Wall (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | boundary : Boundary n Key → Wall n Key Atom a a
  | handle (key : Key) (ret : Expr n Key Atom (a :: Γ) b)
      (arm : Expr n Key Atom (.atom :: .arrow .atom a :: Γ) b)
      (env : ∀ {t}, Var Γ t → Work n Key Atom t) : Wall n Key Atom a b
  | seam : Wall n Key Atom a a

inductive Window (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | empty : Window n Key Atom a a
  | push : Plain n Key Atom a b → Window n Key Atom b c → Window n Key Atom a c

inductive Saved (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | empty : Saved n Key Atom a a
  | skip : Saved n Key Atom a b → Window n Key Atom b c → Wall n Key Atom c d →
      Saved n Key Atom a d

inductive Shot (n : Nat) (Key Atom : Type) : Shape → Type where
  | capture : (Atom → Work n Key Atom a) → Saved n Key Atom a b → Shot n Key Atom b
end

inductive Stack (n : Nat) (Key Atom : Type) : Shape → Shape → Type where
  | last : Window n Key Atom a b → Stack n Key Atom a b
  | block : Window n Key Atom a b → Wall n Key Atom b c → Stack n Key Atom c d →
      Stack n Key Atom a d

inductive State (n : Nat) (Key Atom : Type) : Shape → Type where
  | focus : Work n Key Atom a → Stack n Key Atom a s → State n Key Atom s

inductive Pulse (n : Nat) (Key Atom : Type) (s : Shape) where
  | finished : Item n Key Atom s → Pulse n Key Atom s
  | request : Occurrence n Key → Atom → Shot n Key Atom s → Pulse n Key Atom s
  | step : Label → State n Key Atom s → Pulse n Key Atom s

variable {n : Nat} {Key Atom : Type} {Γ : List Shape} {a b c d s : Shape}

abbrev Locals (n : Nat) (Key Atom : Type) (Γ : List Shape) :=
  ∀ {t}, Var Γ t → Work n Key Atom t

def bind (v : Work n Key Atom s) (env : Locals n Key Atom Γ) : Locals n Key Atom (s :: Γ) :=
  fun {_} i => match i with
    | .here => v
    | .there j => env j

def Stack.push (fr : Plain n Key Atom a b) : Stack n Key Atom b c → Stack n Key Atom a c
  | .last w => .last (.push fr w)
  | .block w h tail => .block (.push fr w) h tail

def Saved.restore {b : Shape} : Saved n Key Atom a b → Stack n Key Atom b c → Stack n Key Atom a c
  | .empty, outer => outer
  | .skip prev w h, outer => prev.restore (.block w h outer)

def Shot.reply (k : Shot n Key Atom a) (z : Atom) (outer : Stack n Key Atom a s) : State n Key Atom s :=
  match k with
  | .capture f saved => .focus (f z) (saved.restore outer)

def Shot.skip (k : Shot n Key Atom a) (w : Window n Key Atom a b) (h : Wall n Key Atom b c) :
    Shot n Key Atom c :=
  match k with
  | .capture f saved => .capture f (.skip saved w h)

/-- Keep the interior of the matching window. A new seam replaces the
matching handler. There is no new descriptor for an empty interior. -/
def Shot.inside (k : Shot n Key Atom a) : Window n Key Atom a b → Shot n Key Atom b
  | .empty => k
  | w@(.push ..) => k.skip w .seam

/-- The selected clause retains an immutable answer, and can use it
again after another branch has already resumed it. -/
inductive Selection (n : Nat) (Key Atom : Type) (s : Shape) where
  | outside : Occurrence n Key → Shot n Key Atom s → Selection n Key Atom s
  | caught {Γ : List Shape} {a b : Shape} (k : Shot n Key Atom a)
      (arm : Expr n Key Atom (.atom :: .arrow .atom a :: Γ) b)
      (env : Locals n Key Atom Γ) (outer : Stack n Key Atom b s) : Selection n Key Atom s

def Selection.act (payload : Atom) : Selection n Key Atom s → Pulse n Key Atom s
  | .outside m k => .request m payload k
  | .caught k arm env outer => .step .ordinary
      (.focus (.eval arm (bind (.value (.atom payload)) (bind (.value (.resume k)) env))) outer)

variable [DecidableEq Key] in
def dispatch {a : Shape} (m : Occurrence n Key) (k : Shot n Key Atom a) :
    Stack n Key Atom a s → Selection n Key Atom s
  | .last w => .outside m (k.inside w)
  | .block w .seam tail => dispatch m (k.skip w .seam) tail
  | .block w (.boundary bd) tail => dispatch (bd.transform m) (k.skip w (.boundary bd)) tail
  | .block w h@(.handle key _ arm env) tail =>
    if Capturable [key] m then .caught (k.inside w) arm env tail
    else dispatch m (k.skip w h) tail

def runPlain : Plain n Key Atom a b → Item n Key Atom a → Stack n Key Atom b c → State n Key Atom c
  | .apply arg, .closure body env, stack => .focus (.eval body (bind arg env)) stack
  | .apply arg, .resume k, stack => .focus arg (stack.push (.resume k))
  | .left r, l, stack => .focus r (stack.push (.right l))
  | .right l, r, stack => .focus (.value (.pair l r)) stack
  | .fst, .pair l _, stack => .focus (.value l) stack
  | .snd, .pair _ r, stack => .focus (.value r) stack
  | .letE body env, v, stack => .focus (.eval body (bind (.value v) env)) stack
  | .emit key, .atom d, stack =>
      .focus (.ask (raw key) d (.capture (fun z => .value (.atom z)) .empty)) stack
  | .resume k, .atom z, stack => k.reply z stack
  | .group tail env, v, stack => .focus (.code tail (bind (.value v) env)) stack

def bounce {a s : Shape} (v : Item n Key Atom a) : Stack n Key Atom a s → Pulse n Key Atom s
  | .last .empty => .finished v
  | .last (.push fr w) => .step .ordinary (runPlain fr v (.last w))
  | .block (.push fr w) h tail => .step .ordinary (runPlain fr v (.block w h tail))
  | .block .empty .seam tail => bounce v tail
  | .block .empty (.boundary _) tail => .step .ordinary (.focus (.value v) tail)
  | .block .empty (.handle _ ret _ env) tail =>
    .step .ordinary (.focus (.eval ret (bind (.value v) env)) tail)

def decode (env : Locals n Key Atom Γ) : Expr n Key Atom Γ s → Work n Key Atom s
  | .var i => env i
  | .lit v => .value (.atom v)
  | .lam _ body => .value (.closure body env)
  | .app f arg => .frame (.eval f env) (.apply (.eval arg env))
  | .pair x y => .frame (.eval x env) (.left (.eval y env))
  | .fst x => .frame (.eval x env) .fst
  | .snd x => .frame (.eval x env) .snd
  | .letE x body => .frame (.eval x env) (.letE body env)
  | .request key x => .frame (.eval x env) (.emit key)
  | .boundary bd x => .seal (.eval x env) (.boundary bd)
  | .handler key _ x ret arm => .seal (.eval x env) (.handle key ret arm env)
  | .widen _ x => .eval x env

section
variable [DecidableEq Key]

def advance {a : Shape} : Work n Key Atom a → Stack n Key Atom a s → Pulse n Key Atom s
  | .value v, stack => bounce v stack
  | .ask m payload k, stack => (dispatch m k stack).act payload
  | .eval e env, stack => .step .ordinary (.focus (decode env e) stack)
  | .fix depth rhs env, stack => .step (.unfoldAt depth)
      (.focus (.eval rhs (bind (.fix (depth + 1) rhs env) env)) stack)
  | .code (.finish e) env, stack => .step .ordinary (.focus (.eval e env) stack)
  | .code (.group rhs tail) env, stack =>
    .step .ordinary (.focus (.fix 0 rhs env) (stack.push (.group tail env)))
  | .frame p fr, stack => advance p (stack.push fr)
  | .seal p h, stack => advance p (.block .empty h stack)

def step : State n Key Atom s → Pulse n Key Atom s
  | .focus p stack => advance p stack

end

/-- Proof instrumentation only. A descriptor contains the whole
window, including the exact higher-order closures it originally held. -/
inductive Descriptor (n : Nat) (Key Atom : Type) where
  | keep {a b c : Shape} : Window n Key Atom a b → Wall n Key Atom b c → Descriptor n Key Atom

def Saved.refs {a b : Shape} : Saved n Key Atom a b → List (Descriptor n Key Atom)
  | .empty => []
  | .skip prev w h => .keep w h :: prev.refs

def Stack.refs {a b : Shape} : Stack n Key Atom a b → List (Descriptor n Key Atom)
  | .last _ => []
  | .block w h tail => .keep w h :: tail.refs

def Shot.refs {a : Shape} : Shot n Key Atom a → List (Descriptor n Key Atom)
  | .capture _ saved => saved.refs

def Selection.refs : Selection n Key Atom s → List (Descriptor n Key Atom)
  | .caught k .. | .outside _ k => k.refs

/-- One new stack descriptor per saved descriptor, in the correct
order. All windows in both the answer and resumer are preserved.
This measures descriptor traffic, not addresses or allocator behavior. -/
theorem restore_refs {b : Shape} (saved : Saved n Key Atom a b) (outer : Stack n Key Atom b s) :
    (saved.restore outer).refs = saved.refs.reverse ++ outer.refs := by
  cases saved with
  | empty => rfl
  | skip prev w h => simp only [Saved.restore, restore_refs prev, Saved.refs, List.reverse_cons,
      List.append_assoc, List.singleton_append, Stack.refs]

theorem skip_refs (k : Shot n Key Atom a) (w : Window n Key Atom a b)
    (h : Wall n Key Atom b c) :
    (k.skip w h).refs = .keep w h :: k.refs := by
  cases k
  rfl

theorem inside_refs (k : Shot n Key Atom a) (w : Window n Key Atom a b) :
    (k.inside w).refs = k.refs ∨ (k.inside w).refs = .keep w .seam :: k.refs := by
  cases w with
  | empty => exact .inl rfl
  | push => exact .inr (skip_refs ..)

variable [DecidableEq Key]

/-- Each recursive dispatch clause inspects one head. A capture stops
there, even when the outer stack has many other windows. The terminal
head with no handler counts as one inspection. -/
def probes {a s : Shape} (m : Occurrence n Key) : Stack n Key Atom a s → Nat
  | .last _ => 1
  | .block _ .seam tail => probes m tail + 1
  | .block _ (.boundary bd) tail => probes (bd.transform m) tail + 1
  | .block _ (.handle key ..) tail =>
      if Capturable [key] m then 1 else probes m tail + 1

theorem budget (m : Occurrence n Key) (k : Shot n Key Atom a) (stack : Stack n Key Atom a s) :
    let visits := probes m stack
    let depth := (dispatch m k stack).refs.length
    0 < visits ∧ visits ≤ stack.refs.length + 1 ∧
      k.refs.length + visits ≤ depth + 1 ∧ depth ≤ k.refs.length + visits := by
  dsimp only
  induction stack generalizing m with
  | last w =>
    simp only [probes, Stack.refs, dispatch, Selection.refs, List.length_nil]
    rcases inside_refs k w with h | h <;> rw [h] <;> simp
  | block w h tail ih =>
    have skip (o : Occurrence n Key) := ih o (k.skip w h)
    simp only [skip_refs, List.length_cons] at skip
    cases h with
    | seam =>
      specialize skip m
      simp only [probes, dispatch, Stack.refs, List.length_cons]
      omega
    | boundary bd =>
      specialize skip (bd.transform m)
      simp only [probes, dispatch, Stack.refs, List.length_cons]
      omega
    | handle key ret arm env =>
      specialize skip m
      simp only [probes, dispatch, Stack.refs, List.length_cons]
      split
      · simp only [Selection.refs]
        rcases inside_refs k w with q | q <;> rw [q] <;> simp
      · omega

end Yulang.UnifiedInference.SequentialExecution.Windows
