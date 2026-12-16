import Yulang.QualifiedExecution

/-! First-order operation arguments and replies. Data retains the actual
leaf values. Only the typing relation forgets them in favour of tags.
Products can be assembled by the evaluator after arbitrary effects. -/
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

inductive Data (Leaf : Type) where
  | leaf (v : Leaf)
  | pair (a b : Data Leaf)
  | variant (i : Nat) (value : Data Leaf)
  | empty
  | field (i : Nat) (value rest : Data Leaf)
  deriving Repr

def describe (tag : Leaf → Base) : Data Leaf → Packet
  | .leaf v => .scalar (tag v)
  | .pair x y => .pair (describe tag x) (describe tag y)
  | .variant i x => .variant i (describe tag x)
  | .empty => .empty
  | .field i x xs => .field i (describe tag x) (describe tag xs)

inductive Format (α : Type) where
  | atom (t : TyTerm α)
  | pair (a b : Format α)

def layout : Format α → Layout
  | .atom _ => .atom
  | .pair a b => .pair (layout a) (layout b)

def typeOf : Format α → TyTerm α
  | .atom t => t
  | .pair a b => .pair (typeOf a) (typeOf b)

structure Signature (Key α : Type) where
  argument : Key → Format α
  reply : Key → Format α

def protocol (tag : Leaf → Base) (sig : Signature Key α) : Protocol Key (Data Leaf) α :=
  ⟨describe tag, typeOf ∘ sig.argument, typeOf ∘ sig.reply⟩

abbrev Value (n : Nat) (Key Leaf : Type) (f : Format α) :=
  Val n Key (Data Leaf) (layout f).shape

def pack : (f : Format α) → Value n Key Leaf f → Data Leaf
  | .atom _, v => v
  | .pair a b, v => .pair (pack a v.1) (pack b v.2)

def unpack : (f : Format α) → Data Leaf → Option (Value n Key Leaf f)
  | .atom _, v => some v
  | .pair a b, d => match d with
    | .pair x y => do return (← unpack a x, ← unpack b y)
    | _ => none

theorem roundtrip (f : Format α) (v : Value n Key Leaf f) :
    unpack f (pack f v) = some v := by
  induction f with
  | atom => rfl
  | pair a b l r =>
    change (unpack a (pack a v.1)).bind (fun x =>
      (unpack b (pack b v.2)).bind fun y => some (x,y)) = some v
    rw [l v.1, r v.2]
    rfl

variable (tag : Leaf → Base) (sig : Signature Key α) (ρ : α → CoreComp n Key)

abbrev meaning (ρ : α → CoreComp n Key) (f : Format α) :=
  (typeOf f).eval (Model n Key) ρ

abbrev Has (f : Format α) (v : Value n Key Leaf f) :=
  Member ((protocol tag sig).eval ρ) (meaning ρ f) (layout f).shape v

theorem pack_valid (f : Format α) (v : Value n Key Leaf f)
    (ok : Has tag sig ρ f v) : Fits (meaning ρ f) (describe tag (pack f v)) := by
  induction f with
  | atom => exact PartialEvaluation.atom_iff.mp ok
  | pair a b l r => exact .pair (l v.1 ok.1) (r v.2 ok.2)

theorem unpack_valid (f : Format α) (d : Data Leaf)
    (ok : Fits (meaning ρ f) (describe tag d)) :
    ∃ v, unpack f d = some v ∧ Has tag sig ρ f v ∧ pack f v = d := by
  induction f generalizing d with
  | atom t => exact ⟨d,rfl,PartialEvaluation.atom_iff.mpr ok,rfl⟩
  | pair a b l r =>
    change Fits (.pair (meaning ρ a) (meaning ρ b)) (describe tag d) at ok
    cases d <;> simp only [describe] at ok <;> cases ok
    rename_i x y hx hy
    obtain ⟨u,_,hu,rfl⟩ := l x hx
    obtain ⟨v,_,hv,rfl⟩ := r y hy
    exact ⟨(u,v), roundtrip (.pair a b) (u,v), ⟨hu,hv⟩,rfl⟩

/-- The two directions have the same source type. Their runtime layouts
differ because request nodes carry one value and evaluated tuples use
the evaluator's product representation. -/
inductive Adapter (α : Type) where
  | send (f : Format α)
  | receive (f : Format α)

def Adapter.layoutOf : Adapter α → Layout
  | .send f => .arrow (layout f) .atom
  | .receive f => .arrow .atom (layout f)

def Adapter.format : Adapter α → Format α
  | .send f | .receive f => f

def Adapter.typeTerm (a : Adapter α) : CompTerm (Nat ⊕ α) :=
  let t := (typeOf a.format).rename (Sum.inr : α → Nat ⊕ α)
  .pure (.arrow t .empty t .empty)

def Adapter.code : (a : Adapter α) → Result n Key (Data Leaf) a.layoutOf.shape
  | .send f => done (fun arg => thenDo arg (fun v => done (pack f v)))
  | .receive f => done (fun arg => thenDo arg (fun d => .pure (unpack f d)))

theorem adapter_good (a : Adapter α) (η : Nat ⊕ α → CoreComp n Key)
    (outer : η ∘ Sum.inr = ρ) :
    Good ((protocol tag sig).eval ρ) (a.typeTerm.eval (Model n Key) η)
      (s := a.layoutOf.shape) a.code := by
  have eq : a.typeTerm.eval (Model n Key) η =
      (.arrow (meaning ρ a.format) emptyRow (meaning ρ a.format) emptyRow, emptyRow) := by
    unfold Adapter.typeTerm
    have e := TyTerm.eval_rename (Model n Key) η (Sum.inr : α → Nat ⊕ α) (typeOf a.format)
    change _ = meaning (η ∘ Sum.inr) a.format at e
    rw [outer] at e
    exact congrArg (fun t : CoreType n Key =>
      (StructuralBase.Ty.arrow t emptyRow t emptyRow, emptyRow)) e
  rw [eq]
  cases a with
  | send f =>
    intro arg ok
    obtain ⟨_ | v,rfl⟩ := PartialEvaluation.Meets.pure ok
    · trivial
    · exact PartialEvaluation.atom_iff.mpr (pack_valid tag sig ρ f v ok)
  | receive f =>
    intro arg ok
    obtain ⟨_ | d,rfl⟩ := PartialEvaluation.Meets.pure ok
    · trivial
    · obtain ⟨v,found,good,_⟩ := unpack_valid tag sig ρ f d (PartialEvaluation.atom_iff.mp ok)
      change Good _ (s := (layout f).shape) (meaning ρ f, emptyRow) (.pure (unpack f d))
      rw [found]
      exact good

def install {Γ : List Layout} (env : Env (Result n Key (Data Leaf)) (shapes Γ)) :
    (as : List (Adapter α)) →
      Env (Result n Key (Data Leaf)) (shapes (as.map Adapter.layoutOf ++ Γ))
  | [] => env
  | a :: rest => Env.cons a.code (install env rest)

def extendCtx (as : List (Adapter α)) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) :=
  as.map (fun a => RecursiveEffects.Scheme.mono a.typeTerm) ++ ctx

theorem install_valid (as : List (Adapter α)) (η : Nat ⊕ α → CoreComp n Key)
    (outer : η ∘ Sum.inr = ρ)
    {Γ : List Layout} {ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)}
    {env : Env (Result n Key (Data Leaf)) (shapes Γ)}
    (inputs : RecursiveExecution.EnvRel ((protocol tag sig).eval ρ) ctx η env) :
    RecursiveExecution.EnvRel ((protocol tag sig).eval ρ) (extendCtx as ctx) η (install env as) := by
  induction as with
  | nil => exact inputs
  | cons a rest ih =>
    obtain ⟨bs,related,supplies⟩ := ih
    have good := adapter_good tag sig ρ a η outer
    exact ⟨_,related.mono a.typeTerm,supplies.mono _ _ good⟩

/-- External observations can expose the original tuple, and resume
with an ordinary product of the declared reply shape. Every raw reply
accepted by the protocol also has this form. -/
def Observe (c : CoreComp n Key) {s : Shape} :
    Nat → Result n Key (Data Leaf) s → Prop
  | 0, _ => True
  | _+1, .pure none => True
  | _+1, .pure (some v) => Member ((protocol tag sig).eval ρ) c.1 s v
  | d+1, .request m payload k =>
    c.2 m ∧
    (∃ x, unpack (sig.argument m.key) payload = some x ∧
      Has tag sig ρ (sig.argument m.key) x ∧ pack (sig.argument m.key) x = payload) ∧
    ∀ y, Has tag sig ρ (sig.reply m.key) y →
      Observe c d (k (pack (sig.reply m.key) y))

theorem observe_iff (c : CoreComp n Key) {s : Shape} (depth : Nat)
    (r : Result n Key (Data Leaf) s) :
    Observe tag sig ρ c depth r ↔ RecursiveExecution.Prefix ((protocol tag sig).eval ρ) c depth r := by
  induction depth generalizing r with
  | zero => rfl
  | succ d ih =>
    cases r with
    | pure v => cases v <;> rfl
    | request m payload k =>
      constructor
      · rintro ⟨row,⟨x,_,good,rfl⟩,next⟩
        refine ⟨row,pack_valid tag sig ρ _ x good,?_⟩
        intro reply ok
        obtain ⟨y,_,hy,rfl⟩ := unpack_valid tag sig ρ (sig.reply m.key) reply ok
        exact (ih _).mp (next y hy)
      · rintro ⟨row,sent,next⟩
        exact ⟨row, unpack_valid tag sig ρ (sig.argument m.key) payload sent,
          fun y hy => (ih _).mpr (next _ (pack_valid tag sig ρ _ y hy))⟩

section Dispatch
open OperationalTyping (Expr)
open StrictApplication (Renaming rename pull pull_lift_cons pull_there_cons forceApplication)
open PartialEvaluation (continueWith)
open Directed (raw Computation)

variable [DecidableEq Key] {Γ Δ : List Shape} {s : Shape} {Atom : Type}

private theorem run_rename (e : Expr n Key Atom Γ s) (m : Renaming Γ Δ)
    (env : Env (Result n Key Atom) Δ) :
    PartialEvaluation.run env (rename m e) = PartialEvaluation.run (pull m env) e := by
  induction e generalizing Δ with
  | var | lit => rfl
  | lam _ _ ih =>
    simp only [rename, PartialEvaluation.run, done]
    congr 2
    funext x
    rw [ih, pull_lift_cons]
  | _ => simp only [rename, PartialEvaluation.run, *, pull_lift_cons]

private theorem strict {a b : Shape} (env : Env (Result n Key Atom) Γ)
    (f : Expr n Key Atom Γ (.arrow a b)) (x : Expr n Key Atom Γ a) :
    PartialEvaluation.run env (forceApplication f x) =
      thenDo (PartialEvaluation.run env f) (fun g =>
        thenDo (PartialEvaluation.run env x) (fun v => g (done v))) := by
  simp only [forceApplication, PartialEvaluation.run, run_rename, pull_there_cons,
    Env.cons_here, Env.cons_there, thenDo, done, Computation.bind, continueWith]

omit [DecidableEq Key] in
private theorem sequence_assoc {A B C : Type} (x : Trace n Key Atom A)
    (f : A → Trace n Key Atom B) (g : B → Trace n Key Atom C) :
    thenDo (thenDo x f) g = thenDo x (fun v => thenDo (f v) g) := by
  induction x with
  | pure v => cases v <;> rfl
  | request m d k ih =>
    simp only [thenDo, Computation.bind] at *
    exact congrArg (Computation.request m d) (funext ih)

/-- The lowered strict call first runs the whole argument, including
any earlier requests. It sends the resulting tuple once. The raw
continuation only decodes the reply, without reinstalling a handler. -/
theorem dispatch_exact (k : Key) (a b : Format α)
    (env : Env (Result n Key (Data Leaf)) Γ)
    (send : Expr n Key (Data Leaf) Γ (.arrow (layout a).shape .atom))
    (recv : Expr n Key (Data Leaf) Γ (.arrow .atom (layout b).shape))
    (x : Expr n Key (Data Leaf) Γ (layout a).shape)
    (hs : PartialEvaluation.run env send = (Adapter.send a).code)
    (hr : PartialEvaluation.run env recv = (Adapter.receive b).code) :
    PartialEvaluation.run env (forceApplication recv (.request k (forceApplication send x))) =
      thenDo (PartialEvaluation.run env x) (fun v =>
        .request (raw k) (pack a v) (fun d => .pure (unpack b d))) := by
  rw [strict, hr, PartialEvaluation.run, strict, hs]
  change thenDo (thenDo (thenDo (PartialEvaluation.run env x) (fun v => done (pack a v)))
    (fun d => .request (raw k) d done)) (fun d => .pure (unpack b d)) = _
  rw [sequence_assoc, sequence_assoc]
  rfl

end Dispatch

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
