import Yulang.I137C662Seal

namespace I137Observer662

/-- Byte coordinates in a single immutable already-parsed source. An
observed recovery can have lo = hi; matched syntax children cannot. -/
structure Span where
  lo : Nat
  hi : Nat
  deriving DecidableEq, Repr, Inhabited

structure Recovery where
  origin : Option Nat
  extent : Span
  deriving DecidableEq, Repr

def PhysicalTouch (target observed : Span) : Prop :=
  (observed.lo = observed.hi ∧ target.lo ≤ observed.lo ∧ observed.lo ≤ target.hi) ∨
  (observed.lo < observed.hi ∧ observed.lo < target.hi ∧ target.lo < observed.hi)

instance (p x : Span) : Decidable (PhysicalTouch p x) := by
  unfold PhysicalTouch
  infer_instance

/-- A prior statement's unrelated recovery is irrelevant, but any
recovery identified by the same direct root owner is not. Unknown
ownership still uses actual byte incidence, including zero width at EOF. -/
def Interferes (target : Span) (ord : Nat) (r : Recovery) : Prop :=
  r.origin = some ord ∨ PhysicalTouch target r.extent

instance (p : Span) (i : Nat) (r : Recovery) : Decidable (Interferes p i r) := by
  unfold Interferes
  infer_instance

def recoverySafe (rs : Option (List Recovery)) (target : Span) (ord : Nat) : Bool :=
  rs.any (fun rr => rr.all (fun r => !decide (Interferes target ord r)))

def RecoveryFree (rs : Option (List Recovery)) (target : Span) (ord : Nat) : Prop :=
  ∃ rr, rs = some rr ∧ ∀ r ∈ rr, ¬ Interferes target ord r

theorem recovery_safe_iff (rs : Option (List Recovery)) (target : Span) (ord : Nat) :
    recoverySafe rs target ord = true ↔ RecoveryFree rs target ord := by
  cases rs <;> simp [recoverySafe,RecoveryFree,List.all_eq_true]

theorem zero_at_right_is_not_disjoint (w : Span) (h : w.lo ≤ w.hi) (old : Option Nat) (i : Nat) :
    Interferes w i ⟨old,⟨w.hi,w.hi⟩⟩ :=
  Or.inr (Or.inl ⟨rfl,h,Nat.le_refl _⟩)

theorem adjacent_positive_is_disjoint {w : Span} {i : Nat} {r : Recovery}
    (outside : r.origin ≠ some i) (positive : r.extent.lo < r.extent.hi)
    (left : r.extent.hi ≤ w.lo) : ¬ Interferes w i r := by
  rintro (equals | ⟨zero,_,_⟩ | ⟨_,_,overlaps⟩)
  · exact outside equals
  · omega
  · omega

theorem same_owner_rejects_regardless_of_coordinates (w : Span) (i : Nat)
    (rr : List Recovery) (r : Recovery) (marked : r ∈ rr) (owned : r.origin = some i) :
    recoverySafe (some rr) w i = false := by
  cases e : recoverySafe (some rr) w i
  · rfl
  · obtain ⟨xs,eq,p⟩ := (recovery_safe_iff _ _ _).mp e
    cases eq
    exact False.elim (p r marked (Or.inl owned))

inductive Level where
  | parens | field | mlargument | chain | other
  deriving DecidableEq, Repr

inductive Node where
  | branch (kind : Level) (extent : Span) (children : List Node)
  deriving Repr

structure Binding where
  /-- Ordinal among direct source-root nodes. This is not the Lean block
  ordinal that an original user occurrence carries. -/
  rootOrd : Nat
  /-- Exact start of the sole MyKw token directly inside BindingHeader. -/
  myByte : Nat
  /-- Direct node children of the sole BindingBody, in CST order. -/
  body : List Node
  deriving Repr

structure Three where
  recv : Span
  field : Span
  arg : Span
  deriving DecidableEq, Repr

/-- Only sibling structure under one root binding. Similar descendants
in different owners, an extra wrapper, or surplus body nodes do not fit. -/
def extract (b : Binding) : Option Three :=
  match b.body with
  | [.branch .chain _ [
        .branch .parens r _,
        .branch .field f _,
        .branch .mlargument a [.branch .chain _ [.branch .parens g _]]]] =>
    if a = g then some ⟨r,f,a⟩ else none
  | _ => none

def topCall (b : Binding) (x : Three) : Prop :=
  ∃ whole rChildren fChildren inner aChildren,
    b.body = [.branch .chain whole [
      .branch .parens x.recv rChildren,
      .branch .field x.field fChildren,
      .branch .mlargument x.arg [.branch .chain inner [
        .branch .parens x.arg aChildren]]]]

theorem extract_same_owner_iff (b : Binding) (x : Three) :
    extract b = some x ↔ topCall b x := by
  constructor
  · intro h
    unfold extract at h
    split at h
    next rr a frc fnc f xra _ rel =>
      split at h
      next eq =>
        cases h
        subst_vars
        exact ⟨_,_,_,_,_,rel⟩
      next => contradiction
    next => contradiction
  · rintro ⟨w,r,f,i,g,h⟩
    simp [extract,h]

/-- With pinned wanted spans, extra binding(s) at the same original byte
anchor are rejected even when only one of them has the desired shape. -/
def compare (target : Span) (bs : List Binding) (rs : Option (List Recovery))
    (wanted : Three) : Bool :=
  match bs.filter (fun b => b.myByte == target.lo) with
  | [b] => (extract b == some wanted) && recoverySafe rs target b.rootOrd
  | _ => false

def SameOwner (target : Span) (bs : List Binding) (rs : Option (List Recovery))
    (wanted : Three) : Prop :=
  ∃ b, bs.filter (fun b => b.myByte == target.lo) = [b] ∧
    topCall b wanted ∧ RecoveryFree rs target b.rootOrd

theorem compare_exact (target : Span) (bs : List Binding) (rs : Option (List Recovery))
    (wanted : Three) : compare target bs rs wanted = true ↔ SameOwner target bs rs wanted := by
  unfold compare SameOwner
  cases h : bs.filter (fun b => b.myByte == target.lo) with
  | nil => simp
  | cons b bs =>
    cases bs with
    | nil => simp [recovery_safe_iff,extract_same_owner_iff]
    | cons c cs => simp

end I137Observer662
