import Yulang.ProductPackets

/-! Lower operation calls and shallow arms together. The adapter
environment is outside the client's own dictionary parameters and inside
the enclosing lexical environment. Every slot is populated by the kernel. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets

open DictionaryParameters
open FieldInference (Layout shapes)
open OperationalTyping (Env Shape)
open Inference (Base TyTerm CompTerm)
open OperationPackets (Protocol Interface Packet Fits)
open InfiniteOperationalCorrespondence (CoreType CoreComp Model)
open InfiniteRowHygiene (emptyRow)
open PartialEvaluation (Member Val Trace Result done thenDo Good)

variable {n : Nat} {Key Leaf α : Type}
open FieldInference (Term Program)
open Roles (Goal)
open RecursiveExecution (Ctx)

def ports (sig : Signature Key α) (k : Key) : List (Adapter α) :=
  [.send (sig.argument k), .receive (sig.argument k),
   .receive (sig.reply k), .send (sig.reply k)]

def slots (sig : Signature Key α) (keys : List Key) :=
  keys.flatMap (ports sig)

theorem count (sig : Signature Key α) (keys : List Key) :
    (slots sig keys).length = 4 * keys.length := by
  induction keys with
  | nil => rfl
  | cons k ks ih =>
    change ((ports sig k ++ slots sig ks).length) = _
    rw [List.length_append,ih,List.length_cons,show (ports sig k).length = 4 from rfl]
    omega

variable [DecidableEq Key]

def offset (k : Key) : List Key → Option Nat
  | [] => none
  | h :: rest => if k = h then some 0 else (offset k rest).map (4 + ·)

theorem selected (sig : Signature Key α) (keys : List Key) (k : Key)
    (i : Nat) (found : offset k keys = some i) :
    ((slots sig keys).drop i).take 4 = ports sig k := by
  induction keys generalizing i with
  | nil => cases found
  | cons h ks ih =>
    rw [offset] at found
    split at found
    · rename_i eq
      subst h
      cases Option.some.inj found
      rfl
    · obtain ⟨j,ok,rfl⟩ := Option.map_eq_some_iff.mp found
      rw [← List.drop_drop]
      exact ih j ok

/-- The source indexes arguments, dictionary parameters and captures.
New local binders shadow all three. In an arm, two extra slots keep the
wire-level continuation and original packet out of the source scope. -/
structure Scope where
  start : Nat
  index : Nat → Nat

def initial (dictionaries hidden : Nat) : Scope :=
  ⟨dictionaries, fun i => if i < dictionaries then i else i + hidden⟩

def Scope.enter (s : Scope) (bound extras : Nat) : Scope :=
  ⟨s.start + bound + extras, fun i =>
    if i < bound then i else s.index (i - bound) + bound + extras⟩

def Scope.local (s : Scope) := s.enter 1 0
def Scope.arm (s : Scope) := s.enter 2 2

def Scope.Separate (s : Scope) (hidden : Nat) :=
  ∀ i, s.index i < s.start ∨ s.index i ≥ s.start + hidden

theorem separate_initial (d h : Nat) : (initial d h).Separate h := by
  intro i
  simp only [initial]
  split <;> omega

theorem Scope.Separate.enter {s : Scope} {h : Nat} (ok : s.Separate h) (b x : Nat) :
    (s.enter b x).Separate h := by
  intro i
  have := ok (i - b)
  simp only [Scope.enter]
  split <;> omega

theorem binder_order (s : Scope) :
    s.arm.index 0 = 0 ∧ s.arm.index 1 = 1 ∧
    (∀ i, s.arm.index (i+2) = s.index i + 4) ∧
    s.arm.start = s.start + 4 := by
  simp [Scope.arm,Scope.enter]; omega

variable (sig : Signature Key α) (keys : List Key)

abbrev SourceTerm (n : Nat) (Key Leaf : Type) := Term n Key (Data Leaf)

/-- In the arm the first let captures the original k, loading it under
one lambda binder. The second let decodes the payload exactly once. -/
def adaptArm (k : Key) (slot : Nat) (body : SourceTerm n Key Leaf) : SourceTerm n Key Leaf :=
  .letE (.lam (layout (sig.reply k)) (.app (.var 2) (.app (.var (slot + 6)) (.var 0))))
    (.letE (.app (.var (slot + 4)) (.var 1)) body)

def lower (s : Scope) : SourceTerm n Key Leaf → Option (SourceTerm n Key Leaf)
  | .var i => some (.var (s.index i))
  | .lit v => some (.lit v)
  | .head h => some (.head h)
  | .pair a b => do return .pair (← lower s a) (← lower s b)
  | .record id x => do return .record id (← lower s x)
  | .field x id => do return .field (← lower s x) id
  | .lam a x => do return .lam a (← lower s.local x)
  | .app f x => do return .app (← lower s f) (← lower s x)
  | .letE x y => do return .letE (← lower s x) (← lower s.local y)
  | .boundary b x => do return .boundary b (← lower s x)
  | .request k x => do
      let slot := s.start + (← offset k keys)
      return .app (.var (slot+2)) (.request k (.app (.var slot) (← lower s x)))
  | .handler k x y z => do
      let slot := s.start + (← offset k keys)
      return .handler k (← lower s x) (← lower s.local y)
        (adaptArm sig k slot (← lower s.arm z))

def block (s : Scope) : Program n Key (Data Leaf) → Option (Program n Key (Data Leaf))
  | .last x => do return .last (← lower sig keys s x)
  | .bind x y => do return .bind (← lower sig keys s x) (← block s.local y)

def groups (s : Scope) :
    RecursiveExecution.Program n Key (Data Leaf) → Option (RecursiveExecution.Program n Key (Data Leaf))
  | .finish body => do return .finish (← block sig keys s body)
  | .group l rhs tail => do
      return .group l (← lower sig keys s.local rhs) (← groups s.local tail)

variable (tag : Leaf → Base) (δ : Decls n Key (Data Leaf)) (Γ : List Layout)
  (ctx : Ctx n Key (Nat ⊕ α)) (src : Source n Key (Data Leaf))

def layouts := (slots sig keys).map Adapter.layoutOf ++ Γ

def compile : Option (Artifact δ (layouts sig keys Γ) α) :=
  let s := initial src.requires.length (slots sig keys).length
  match groups sig keys s src.body with
  | none => none
  | some body => infer δ (protocol tag sig) (layouts sig keys Γ)
      (extendCtx (slots sig keys) ctx) ⟨src.requires,body⟩

variable (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α)
    (c : CoreComp n Key)
    (env : Env (Result n Key (Data Leaf)) (shapes Γ))

def execute (fuel : Nat) :=
  run δ (layouts sig keys Γ) out σ (install env (slots sig keys)) fuel

def Safe (depth : Nat) : Prop :=
  ∀ fuel, ∃ x, execute sig keys δ Γ out σ env fuel = some x ∧
    Observe tag sig σ.outer c (s := out.client.layout.shape) depth x

theorem sound (depth : Nat) (valid : ValidDecls δ)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (protocol tag sig) Γ ctx σ env) :
    Safe sig keys tag δ Γ out σ c env depth ∧
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    RecursiveExecution.LinkedDecls δ.core := by
  unfold compile at ok
  dsimp only at ok
  split at ok
  · contradiction
  rename_i body _

  have extra := install_valid tag sig σ.outer (slots sig keys)
    (assign δ σ σ.nominal ∘ Sum.inr) rfl inputs
  obtain ⟨safe,resolved,linked⟩ := QualifiedExecution.sound δ (protocol tag sig)
    (layouts sig keys Γ) (extendCtx (slots sig keys) ctx) ⟨src.requires,body⟩
    out σ c (install env (slots sig keys)) depth valid ok typed extra
  refine ⟨fun k => ?_,resolved,linked⟩
  obtain ⟨x,h,obs⟩ := safe k
  exact ⟨x,h,(observe_iff tag sig σ.outer c depth x).mpr obs⟩

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
