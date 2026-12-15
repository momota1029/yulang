import Yulang.UnifiedInference

/-! Operation signatures in the constraint language. A packet is the
first-order shape of an actual value. The value itself, including all
contents, is kept by the evaluator, never reconstructed from this shape. -/
namespace Yulang.UnifiedInference.OperationPackets

open Directed OperationalTyping
open Inference (Base TyTerm CompTerm Comp extend)
open RecursiveEffects (Signature SignatureTerm Signatures)
open InfiniteOperationalCorrespondence (CoreType CoreComp Model CoreBinding rowView)
open InfiniteRowHygiene (Included emptyRow)
open StructuralBase (Ty Subtype IsRecord)

variable {n : Nat} {Key Atom α β : Type} {s : Shape} {Γ : List Shape}

inductive Packet where
  | scalar (tag : Base)
  | pair (first second : Packet)
  | variant (label : Nat) (value : Packet)
  | empty
  | field (label : Nat) (value rest : Packet)
  deriving Repr, DecidableEq

def Packet.lookup (key : Nat) : Packet → Option Packet
  | .field label v rest => if key = label then some v else rest.lookup key
  | _ => none

def Packet.record : Packet → Prop
  | .empty | .field .. => True
  | _ => False

/-- Records observe the first occurrence of each field, as in StructuralBase. -/
inductive Fits : CoreType n Key → Packet → Prop where
  | scalar : Fits (.base b) (.scalar b)
  | top : Fits .top d
  | unionL : Fits a d → Fits (.union a b) d
  | unionR : Fits b d → Fits (.union a b) d
  | inter : Fits a d → Fits b d → Fits (.inter a b) d
  | pair : Fits a x → Fits b y → Fits (.pair a b) (.pair x y)
  | variant : Fits a x → Fits (.variant i a) (.variant i x)
  | empty {d : Packet} : d.record → Fits .emptyRecord d
  | record {d : Packet} (fields : Nat → Packet) : d.record →
      (∀ i t, (Ty.record k a b).lookup i = some t → d.lookup i = some (fields i)) →
      (∀ i t, (Ty.record k a b).lookup i = some t → Fits t (fields i)) →
      Fits (.record k a b) d

theorem Fits.field {t : CoreType n Key} {d : Packet} (h : Fits t d)
    (i : Nat) (a : CoreType n Key) (found : t.lookup i = some a) :
    ∃ x, d.lookup i = some x ∧ Fits a x := by
  cases h with
  | record fields _ eq provided => exact ⟨fields i, eq i a found, provided i a found⟩
  | _ => cases found

theorem Fits.mono {a b : CoreType n Key} (le : Subtype Included a b)
    {d : Packet} (h : Fits a d) : Fits b d := by
  induction le generalizing d with
  | refl => exact h
  | trans _ _ first second => exact second (first h)
  | top => exact .top
  | bottom => cases h
  | unionLeft => exact .unionL h
  | unionRight => exact .unionR h
  | unionElim _ _ l r =>
    cases h with
    | unionL h => exact l h
    | unionR h => exact r h
  | interLeft => cases h with | inter h _ => exact h
  | interRight => cases h with | inter _ h => exact h
  | interIntro _ _ l r => exact .inter (l h) (r h)
  | pair _ _ l r => cases h with | pair x y => exact .pair (l x) (r y)
  | variant _ ih => cases h with | variant x => exact .variant (ih x)
  | arrow => cases h
  | record src dst fields _ ih =>
    have recd : d.record := by
      cases src <;> cases h <;> assumption
    cases dst with
    | empty => exact .empty recd
    | field =>
      apply Fits.record (fun i => (d.lookup i).getD .empty) recd
      · intro i t expected
        obtain ⟨u, actual⟩ := fields i t expected
        obtain ⟨x, first, _⟩ := h.field i u actual
        simp [first]
      intro i t expected
      obtain ⟨u, actual⟩ := fields i t expected
      obtain ⟨x, first, value⟩ := h.field i u actual
      simpa [first] using ih i u t actual expected value

def Packet.term : Packet → RecursiveEffects.Expr Key Key (Fin n)
  | .scalar b => .lit b
  | .pair x y => .pair x.term y.term
  | .variant i x => .variant i x.term
  | .empty => .emptyRecord
  | .field k x rest => .record k x.term rest.term

structure Protocol (Key Atom α : Type) where
  describe : Atom → Packet
  input : Key → TyTerm α
  output : Key → TyTerm α

structure Interface (n : Nat) (Key Atom : Type) where
  describe : Atom → Packet
  input : Key → CoreType n Key
  output : Key → CoreType n Key

def Protocol.rename (p : Protocol Key Atom α) (f : α → β) : Protocol Key Atom β :=
  ⟨p.describe, fun k => (p.input k).rename f, fun k => (p.output k).rename f⟩

def Protocol.eval (p : Protocol Key Atom α) (ρ : α → CoreComp n Key) : Interface n Key Atom :=
  ⟨p.describe, fun k => (p.input k).eval (Model n Key) ρ,
    fun k => (p.output k).eval (Model n Key) ρ⟩

def Protocol.terms (p : Protocol Key Atom α) : Signatures Key Key α :=
  fun k => ⟨k, [], p.input k, p.output k⟩

def Interface.ops (p : Interface n Key Atom) : Key → Signature (Model n Key) Key :=
  fun k => ⟨k, [], p.input k, p.output k⟩

theorem Protocol.lift (p : Protocol Key Atom α) (ρ : α → CoreComp n Key) (c : CoreComp n Key) :
    (p.rename some).eval (extend (m := Model n Key) ρ c) = p.eval ρ := by
  simp [eval, rename, TyTerm.eval_rename, Function.comp_def]
  <;> rfl

variable {σ : Interface n Key Atom}

abbrev Typing (σ : Interface n Key Atom) :=
  RecursiveEffects.Typing (Model n Key) (rowView n Key) σ.ops
abbrev Binding (σ : Interface n Key Atom) :=
  RecursiveEffects.BindingTyping (Model n Key) (rowView n Key) σ.ops

theorem literal (d : Packet) {bs : List (CoreBinding n Key)} {c : CoreComp n Key}
    (typed : Typing σ bs d.term c) : Fits c.1 d := by
  induction d generalizing c <;> simp only [Packet.term] at typed
  case scalar => cases typed with | lit le => exact Fits.mono le.1 .scalar
  case empty => cases typed with | emptyRecord le => exact Fits.mono le.1 (.empty trivial)
  case pair l r ihl ihr =>
    cases typed with
    | pair left right le => exact Fits.mono le.1 (.pair (ihl left) (ihr right))
  case variant i x ih =>
    cases typed with
    | variant val le => exact Fits.mono le.1 (.variant (ih val))
  case field k x tail ihx iht =>
    cases typed with
    | record left right _ le =>
      apply Fits.mono le.1
      apply Fits.record (d := .field k x tail) (fun i => if i = k then x else (tail.lookup i).getD .empty) trivial
      · intro i ty found
        by_cases eq : i = k
        · simp [Packet.lookup, eq]
        · simp only [Ty.lookup, eq, ↓reduceIte] at found
          obtain ⟨v, eqv, _⟩ := (iht right).field i ty found
          simp [Packet.lookup, eq, eqv]
      intro i ty found
      by_cases eq : i = k
      · subst i
        simp [Ty.lookup] at found
        injection found with e
        subst ty
        simpa using ihx left
      · simp only [Ty.lookup, eq, ↓reduceIte] at found
        obtain ⟨v, eqv, ok⟩ := (iht right).field i ty found
        simpa [eq, eqv] using ok

def erase (describe : Atom → Packet) {Γ : List Shape} {s : Shape} :
    Expr n Key Atom Γ s → RecursiveEffects.Expr Key Key (Fin n)
  | .var i => .var (OperationalCorrespondence.varIndex i)
  | .lit v => (describe v).term
  | .lam _ body => .lam (erase describe body)
  | .app f x => .app (erase describe f) (erase describe x)
  | .pair x y => .pair (erase describe x) (erase describe y)
  | .fst x => .fst (erase describe x)
  | .snd x => .snd (erase describe x)
  | .letE rhs body => .letE (erase describe rhs) (erase describe body)
  | .request k x => .request k (erase describe x)
  | .boundary b x => .boundary b (erase describe x)
  | .handler k _ x y z => .handler k (erase describe x) (erase describe y) (erase describe z)
  | .widen _ x => erase describe x

end Yulang.UnifiedInference.OperationPackets
