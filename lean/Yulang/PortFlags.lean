import Std

/-!
# Independent observations of a value port

The thirteen properties can coexist on one port. Decoding the packed table
commutes with edits, fresh IDs and rollback, including when continuing a
snapshot with a different sequence of changes. Other fields are arbitrary.
-/
namespace Yulang.UnifiedInference.PortFlags

inductive Flag where
  | needsArrow | blockDocument | annotated | top | dividing | listPin
  | explicitItemReadsOnly | literalCenter | branchJoin | joinedItems | topSkeleton
  | product | variant
  deriving DecidableEq

abbrev Word := BitVec 16
abbrev Facts := Flag → Bool

def slot : Flag → Fin 16
  | .needsArrow => 0
  | .blockDocument => 1
  | .annotated => 2
  | .top => 3
  | .dividing => 4
  | .listPin => 5
  | .explicitItemReadsOnly => 6
  | .literalCenter => 7
  | .branchJoin => 8
  | .joinedItems => 9
  | .topSkeleton => 10
  | .product => 11
  | .variant => 12

def mask (f : Flag) : Word := 1#16 <<< (slot f).val

def read (w : Word) (f : Flag) : Bool := w &&& mask f != 0#16

def write (w : Word) (f : Flag) (b : Bool) : Word :=
  if b then w ||| mask f else w &&& ~~~mask f

def update (s : Facts) (f : Flag) (b : Bool) : Facts :=
  fun g => if g = f then b else s g

private theorem mask_bit (f : Flag) (i : Nat) :
    (mask f).getLsbD i = decide (i = (slot f).val) := by
  have := (slot f).isLt
  apply Bool.eq_iff_iff.mpr
  simp only [mask, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, Bool.and_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
  omega

theorem read_eq (w : Word) (f : Flag) : read w f = w.getLsbD (slot f).val := by
  have clear : w &&& mask f = 0#16 ↔ w.getLsbD (slot f).val = false := by
    constructor
    · intro h
      have := congrArg (fun x : Word => x.getLsbD (slot f).val) h
      simp only [BitVec.getLsbD_and, mask_bit, BitVec.getLsbD_zero] at this
      simpa using this
    · intro h
      apply BitVec.eq_of_getLsbD_eq
      intro i _
      rw [BitVec.getLsbD_and, mask_bit, BitVec.getLsbD_zero]
      by_cases hi : i = (slot f).val
      · rw [hi, h]; rfl
      · simp [hi]
  apply Bool.eq_iff_iff.mpr
  simp [read, bne_iff_ne, Ne, clear]

theorem fresh : read 0#16 = fun _ => false := by
  funext f
  rw [read_eq, BitVec.getLsbD_zero]

theorem read_write (w : Word) (f : Flag) (b : Bool) :
    read (write w f b) = update (read w) f b := by
  funext g
  have eq : (slot g).val = (slot f).val ↔ g = f := by
    cases g <;> cases f <;> decide
  simp only [read_eq, update, write]
  split <;> simp only [BitVec.getLsbD_or, BitVec.getLsbD_and, BitVec.getLsbD_not, mask_bit, eq] <;>
    by_cases h : g = f <;> simp_all

/-- Reopening a shared arrow adds an existing demand without
clearing an independent demand from a different use. -/
theorem inherit_request (w : Word) (b : Bool) :
    read (if b then write w .needsArrow true else w) =
      update (read w) .needsArrow (read w .needsArrow || b) := by
  cases b
  · funext f
    by_cases h : f = .needsArrow <;> simp [update, h]
  · simp [read_write]

private def all : List Flag :=
  [.needsArrow, .blockDocument, .annotated, .top, .dividing, .listPin,
   .explicitItemReadsOnly, .literalCenter, .branchJoin, .joinedItems, .topSkeleton, .product, .variant]

def pack (s : Facts) : Word := all.foldl (fun w f => write w f (s f)) 0#16

theorem roundtrip (s : Facts) : read (pack s) = s := by
  funext f
  suffices h : ∀ (fs : List Flag) (w : Word), f ∈ fs ∨ read w f = s f →
      read (fs.foldl (fun x g => write x g (s g)) w) f = s f by
    exact h all 0#16 (.inl (by cases f <;> decide))
  intro fs
  induction fs with
  | nil => simp
  | cons g gs ih =>
    intro w hx
    rw [List.foldl_cons]
    apply ih
    by_cases h : f = g
    · exact .inr (by rw [read_write]; simp [update, h])
    · simpa [read_write, update, h] using hx

variable {α β : Type}

inductive Edit (α : Type) where
  | fresh (payload : α)
  | set (id : Nat) (f : Flag) (b : Bool)
  | truncate (n : Nat)

def step (init : β) (set : β → Flag → Bool → β)
    (a : Array (α × β)) : Edit α → Array (α × β)
  | .fresh value => a.push (value, init)
  | .set id f b => a.modify id (fun p => (p.1, set p.2 f b))
  | .truncate n => a.extract 0 n

def decode (a : Array (α × Word)) : Array (α × Facts) :=
  a.map (fun p => (p.1, read p.2))

theorem step_eq (a : Array (α × Word)) (e : Edit α) :
    decode (step 0#16 write a e) = step (fun _ => false) update (decode a) e := by
  cases e with
  | fresh => simp [step, decode, fresh]
  | truncate => simp [step, decode]
  | set id f b =>
    apply Array.ext
    · simp [step, decode]
    intro i hi hj
    by_cases h : id = i <;> simp [step, decode, Array.getElem_modify, h, read_write]

theorem replay (a : Array (α × Word)) (es : List (Edit α)) :
    decode (es.foldl (step 0#16 write) a) =
      es.foldl (step (fun _ => false) update) (decode a) := by
  induction es generalizing a with
  | nil => rfl
  | cons e es ih => rw [List.foldl_cons, List.foldl_cons, ih, step_eq]

/-- A field map can be empty and still be a product declaration.
The two facts remain independent even in a conflicting graph. -/
def heads (w : Word) (p : Option α) (v : Option β) : Prop :=
  read w .product = p.isSome ∧ read w .variant = v.isSome

theorem product_write {w : Word} {p : Option α} {v : Option β}
    (ok : heads w p v) (x : α) : heads (write w .product true) (some x) v := by
  simp [heads, read_write, update, ok.2]

theorem variant_write {w : Word} {p : Option α} {v : Option β}
    (ok : heads w p v) (x : β) : heads (write w .variant true) p (some x) := by
  simp [heads, read_write, update, ok.1]

theorem leaf {w : Word} {p : Option α} {v : Option β}
    (ok : heads w p v) (list arrow : Bool) :
    (!(read w .product || read w .variant || list || arrow)) =
      (!p.isSome && !list && !v.isSome && !arrow) := by
  rw [ok.1, ok.2]
  cases p <;> cases v <;> simp

end Yulang.UnifiedInference.PortFlags
