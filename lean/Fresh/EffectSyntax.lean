import Fresh.EffectIntervals

/-! A resolved higher-order fragment. All binders hold computations.
    Functions with an omitted row bind a value, whereas a consumer binds
    a suspended action. No source constructor for an explicit cast.
    The last index counts lexical hygiene sites, not evaluation steps. -/
namespace Fresh.Effect

inductive Ref : List Shape → Shape → Type where
  | here : Ref (a :: Γ) a
  | next : Ref Γ a → Ref (b :: Γ) a

abbrev Env (n : Nat) (Γ : List Shape) := ∀ s, Ref Γ s → Run n s

namespace Env
variable {n : Nat} {Γ : List Shape} {a : Shape}

def empty : Env n [] := fun _ i => nomatch i

def put (σ : Env n Γ) (t : Run n a) : Env n (a :: Γ)
  | _, .here => t
  | _, .next i => σ _ i

def across (p q : Zone n) (σ : Env n Γ) : Env n Γ := fun s i => cross p q s (σ s i)

theorem put_across (p q : Zone n) (σ : Env n Γ) (t : Run n a) :
    across p q (put σ t) = put (across p q σ) (cross p q a t) := by
  funext s i
  cases i <;> rfl

theorem compose (p q r : Zone n) (σ : Env n Γ) :
    across q r (across p q σ) = across p r σ := by
  funext s i
  exact cross_comp _ _ _ _ _

end Env

abbrev Layout (k n : Nat) := Fin k → Fin n

def left (s : Layout (k+l) n) : Layout k n := fun i => s (i.castAdd l)
def right (s : Layout (k+l) n) : Layout l n := fun i => s (i.natAdd k)
def nested (s : Layout (k+1) n) : Layout k n := fun i => s i.succ

def Distinct (s : Layout k n) := ∀ i j, s i = s j → i = j

theorem separate {s : Layout (k+l) n} (h : Distinct s) (i : Fin k) (j : Fin l) :
    left s i ≠ right s j := by
  intro eq
  have bad := congrArg Fin.val (h _ _ eq)
  simp only [Fin.val_castAdd,Fin.val_natAdd] at bad
  omega

theorem fresh {s : Layout (k+1) n} (h : Distinct s) (i : Fin k) :
    s 0 ≠ nested s i := fun eq => Fin.succ_ne_zero i (h _ _ eq).symm

theorem Distinct.leftPart {s : Layout (k+l) n} (h : Distinct s) : Distinct (left s : Layout k n) :=
  fun _ _ eq => Fin.ext (congrArg (@Fin.val (k+l)) (h _ _ eq))

theorem Distinct.rightPart {s : Layout (k+l) n} (h : Distinct s) : Distinct (right s : Layout l n) :=
  fun _ _ eq => Fin.ext (Nat.add_left_cancel (congrArg Fin.val (h _ _ eq)))

theorem Distinct.inside {s : Layout (k+1) n} (h : Distinct s) : Distinct (nested s) :=
  fun _ _ eq => Fin.succ_inj.mp (h _ _ eq)

theorem allocated (k) : Distinct (id : Layout k k) := fun _ _ => id

inductive Expr : List Shape → Shape → Nat → Type where
  | var (i : Ref Γ a) : Expr Γ a 0
  | lit (x : Nat) : Expr Γ .atom 0
  | send (key : Key) (payload : Expr Γ .atom i) : Expr Γ .atom i
  | branch (test : Nat → Bool) (x : Expr Γ .atom i)
      (yes : Expr Γ a j) (no : Expr Γ a k) : Expr Γ a (i+(j+k))
  | pair (x : Expr Γ a i) (y : Expr Γ b j) : Expr Γ (.pair a b) (i+j)
  | fst (x : Expr Γ (.pair a b) i) : Expr Γ a i
  | snd (x : Expr Γ (.pair a b) i) : Expr Γ b i
  | bind (x : Expr Γ a i) (y : Expr (a :: Γ) b j) : Expr Γ b (i+j)
  | fn (body : Expr (a :: Γ) b i) : Expr Γ (.plain a b) i
  | consumer (body : Expr (a :: Γ) b i) : Expr Γ (.handler a b) i
  | call (f : Expr Γ (.handler a b) i) (x : Expr Γ a j) : Expr Γ b (i+j)
  | pipe (x : Expr Γ a i) (f : Expr Γ (.plain a b) j) : Expr Γ b (i+j)
  | pass (use : Expr Γ (.plain (.handler a b) c) i)
      (f : Expr Γ (.plain a b) j) : Expr Γ c (i+j)
  | region (mask : Permission) (body : Expr Γ a i) : Expr Γ a (i+1)
  | handle (key : Key) (test : Nat → Bool) (x : Expr Γ a i)
      (arm : Expr (.atom :: .plain .atom a :: Γ) a j) : Expr Γ a (i+j)

def Expr.ask (key : Key) (payload : Nat) : Expr Γ .atom 0 := .send key (.lit payload)

end Fresh.Effect
