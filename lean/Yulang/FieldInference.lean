import Yulang.UnifiedInference
import Yulang.StrictApplication

/-! Name-resolved terms before result layouts are known. The target is
the same signed-row block as in UnifiedInference. -/
namespace Yulang.UnifiedInference.FieldInference

open Directed OperationalTyping InfiniteOperationalCorrespondence
open RecursiveEffects (Scheme SchemeEnv)

inductive Layout where
  | atom
  | pair (left right : Layout)
  | arrow (input output : Layout)
  | record (owner : Nat) (fields : Layout)
  deriving DecidableEq

def Layout.shape : Layout → Shape
  | .atom => .atom
  | .pair a b => .pair a.shape b.shape
  | .arrow a b => .arrow a.shape b.shape
  | .record _ fields => fields.shape

structure Head (n : Nat) (Key Atom : Type) where
  layout : Layout
  body : Expr n Key Atom [] layout.shape

structure Decls (n : Nat) (Key Atom : Type) where
  fields : Nat → Option (List Nat)
  lookup : Nat → Option (Head n Key Atom)

inductive Term (n : Nat) (Key Atom : Type) where
  | var (index : Nat)
  | head (id : Nat)
  | lit (value : Atom)
  | pair (left right : Term n Key Atom)
  | record (owner : Nat) (fields : Term n Key Atom)
  | field (source : Term n Key Atom) (name : Nat)
  | letE (rhs body : Term n Key Atom)
  | lam (input : Layout) (body : Term n Key Atom)
  | app (fn arg : Term n Key Atom)
  | request (key : Key) (payload : Term n Key Atom)
  | boundary (b : Boundary n Key) (source : Term n Key Atom)
  | handler (key : Key) (action returned operated : Term n Key Atom)

inductive Program (n : Nat) (Key Atom : Type) where
  | last (term : Term n Key Atom)
  | bind (rhs : Term n Key Atom) (body : Program n Key Atom)

abbrev shapes (Γ : List Layout) := Γ.map Layout.shape

structure Artifact (n : Nat) (Key Atom : Type) (Γ : List Layout) (α : Type) where
  layout : Layout
  code : Expr n Key Atom (shapes Γ) layout.shape
  scheme : Scheme Key (Fin n) α

variable {n : Nat} {Key Atom α : Type}

def Head.weaken (h : Head n Key Atom) (Γ : List Layout) :
    Expr n Key Atom (shapes Γ) h.layout.shape :=
  StrictApplication.rename (Γ := []) (fun index => by cases index) h.body

theorem Head.eval_weaken [DecidableEq Key] (h : Head n Key Atom) (Γ : List Layout)
    (env : Env (Tree n Key Atom) (shapes Γ)) :
    eval env (h.weaken Γ) = eval Env.nil h.body := by
  rw [weaken, StrictApplication.eval_rename]
  congr 1
  apply congrArg Env.mk
  funext s v
  cases v

/-- A layout witness for the existing expression evaluator. This is
erased by constraint generation, where the latent rows are inferred. -/
def Layout.witness : (l : Layout) → VTy n Key l.shape
  | .atom => .atom
  | .pair a b => .pair a.witness b.witness
  | .arrow a b => .arrow a.witness [] b.witness []
  | .record _ fields => fields.witness

/-- The last field occupies the entire remaining layout. It can itself
be a pair. There is no synthetic terminal field or unit value. -/
def Fits : List Nat → Layout → Bool
  | [], _ => false
  | [_], _ => true
  | _ :: x :: xs, .pair _ b => Fits (x :: xs) b
  | _, _ => false

inductive Slot : List Nat → Layout → Nat → Layout → Type where
  | last : Slot [x] a x a
  | first : Slot (x :: y :: ys) (.pair a b) x a
  | next : x ≠ name → Slot (y :: ys) b name out →
      Slot (x :: y :: ys) (.pair a b) name out

variable {names : List Nat} {l out : Layout} {name : Nat}

def Slot.index {names l name out} : Slot names l name out → Nat
  | .last | .first => 0
  | .next _ rest => rest.index + 1

theorem Slot.lookup (p : Slot names l name out) : names[p.index]? = some name := by
  induction p with
  | last | first => rfl
  | next _ _ ih => exact ih

def slot (name : Nat) : (names : List Nat) → (l : Layout) →
    Option (Σ out, Slot names l name out)
  | [], _ => none
  | [x], l => if h : x = name then some ⟨l,h ▸ Slot.last⟩ else none
  | x :: y :: ys, .pair a b =>
      if h : x = name then some ⟨a,h ▸ Slot.first⟩
      else (slot name (y :: ys) b).map fun p => ⟨p.1,.next h p.2⟩
  | _ :: _ :: _, .atom | _ :: _ :: _, .arrow .. | _ :: _ :: _, .record .. => none

theorem slot_found (name : Nat) (names : List Nat) (l : Layout) (ok : Fits names l) :
    (slot name names l).isSome = true ↔ name ∈ names := by
  induction names generalizing l with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil =>
      by_cases h : x = name
      · simp [slot,h]
      · simp [slot,h,Ne.symm h]
    | cons y ys =>
      cases l with
      | pair a b =>
        by_cases h : x = name
        · simp [slot,h]
        · simp only [slot,dite_eq_right h,Option.isSome_map,ih b ok]
          exact (or_iff_right (Ne.symm h)).symm.trans List.mem_cons.symm
      | _ => contradiction

def Slot.emit {names l name out} {Γ : List Shape} : Slot names l name out →
    Expr n Key Atom Γ l.shape → Expr n Key Atom Γ out.shape
  | .last, e => e
  | .first, e => .fst e
  | .next _ rest, e => rest.emit (.snd e)

def Slot.read {names l name out} : Slot names l name out →
    Value n Key Atom l.shape → Value n Key Atom out.shape
  | .last, v => v
  | .first, v => v.1
  | .next _ rest, v => rest.read v.2

private theorem map_twice {β γ : Type} (t : Computation n Key Atom Atom α)
    (f : α → β) (g : β → γ) :
    ((t.bind fun x => .pure (f x)).bind fun y => .pure (g y)) =
      (t.bind fun x => .pure (g (f x))) := by
  induction t with
  | pure => rfl
  | request mark payload resume ih =>
    exact congrArg (Computation.request mark payload) (funext ih)

theorem Slot.eval_emit [DecidableEq Key] {Γ : List Shape} (p : Slot names l name out)
    (e : Expr n Key Atom Γ l.shape) (env : Env (Tree n Key Atom) Γ) :
    eval env (p.emit e) = (eval env e).bind (fun v => .pure (p.read v)) := by
  induction p with
  | last =>
    simp only [emit,read]
    induction eval env e with
    | pure => rfl
    | request mark payload resume ih =>
      exact congrArg (Computation.request mark payload) (funext ih)
  | first => rfl
  | next _ rest ih =>
    rw [emit,ih]
    exact map_twice (eval env e) Prod.snd rest.read

inductive Local : List Layout → Nat → Layout → Type where
  | here : Local (a :: Γ) 0 a
  | there : Local Γ i a → Local (b :: Γ) (i+1) a

def Local.index : Local Γ i a → Var (shapes Γ) a.shape
  | .here => .here
  | .there x => .there x.index

def localAt : (Γ : List Layout) → (i : Nat) → Option (Σ a, Local Γ i a)
  | [], _ => none
  | a :: _, 0 => some ⟨a,.here⟩
  | _ :: Γ, i + 1 => (localAt Γ i).map (fun x => ⟨x.1,.there x.2⟩)

variable (δ : Decls n Key Atom)

/-- Declarative elaboration, with neither a solver nor evaluation in
its premises. A field selection contains a path in the owner's ordered
declaration. A reference contains the declaration body itself. -/
inductive Emits : (Γ : List Layout) → Term n Key Atom → (a : Layout) →
    Expr n Key Atom (shapes Γ) a.shape → Prop where
  | var (v : Local Γ index a) : Emits Γ (.var index) a (.var v.index)
  | head {h : Head n Key Atom} : δ.lookup key = some h →
      Emits Γ (.head key) h.layout (h.weaken Γ)
  | lit : Emits Γ (.lit value) .atom (.lit value)
  | pair : Emits Γ x a left → Emits Γ y b right →
      Emits Γ (.pair x y) (.pair a b) (.pair left right)
  | record : δ.fields owner = some labels → labels.Nodup → Fits labels fields →
      Emits Γ x fields e → Emits Γ (.record owner x) (.record owner fields) e
  | field : δ.fields owner = some labels → labels.Nodup → Fits labels fields →
      (p : Slot labels fields key a) → Emits Γ x (.record owner fields) e →
      Emits Γ (.field x key) a (p.emit e)
  | letE : Emits Γ x a rhs → Emits (a :: Γ) y b body →
      Emits Γ (.letE x y) b (.letE rhs body)
  | lam : Emits (a :: Γ) x b body → Emits Γ (.lam a x) (.arrow a b) (.lam (.pure a.witness) body)
  | app : Emits Γ f (.arrow a b) fn → Emits Γ x a arg →
      Emits Γ (.app f x) b (StrictApplication.forceApplication fn arg)
  | request : Emits Γ x .atom e → Emits Γ (.request key x) .atom (.request key e)
  | boundary : Emits Γ x a e → Emits Γ (.boundary b x) a (.boundary b e)
  | handler : Emits Γ x a action → Emits (a :: Γ) y b returned →
      Emits (.atom :: .arrow .atom a :: Γ) z b operated →
      Emits Γ (.handler k x y z) b (.handler k b.witness action returned operated)

structure Built (Γ : List Layout) (src : Term n Key Atom) where
  layout : Layout
  expr : Expr n Key Atom (shapes Γ) layout.shape
  derives : Emits δ Γ src layout expr

def elaborate (Γ : List Layout) : (src : Term n Key Atom) → Option (Built δ Γ src)
  | .var i => (localAt Γ i).map fun p => ⟨p.1,.var p.2.index,.var p.2⟩
  | .lit v => some ⟨.atom,.lit v,.lit⟩
  | .head id =>
    match found : δ.lookup id with
    | none => none
    | some h => some ⟨h.layout,h.weaken Γ,.head found⟩
  | .pair x y => do
    let a ← elaborate Γ x
    let b ← elaborate Γ y
    return ⟨.pair a.layout b.layout,.pair a.expr b.expr,.pair a.derives b.derives⟩
  | .record owner x => do
    let a ← elaborate Γ x
    match found : δ.fields owner with
    | none => none
    | some names =>
      if h : names.Nodup ∧ Fits names a.layout then
        some ⟨.record owner a.layout,a.expr,.record found h.1 h.2 a.derives⟩
      else none
  | .field x key => do
    let ⟨.record owner fields, e, ready⟩ ← elaborate Γ x | none
    match found : δ.fields owner with
    | none => none
    | some names =>
      if h : names.Nodup ∧ Fits names fields then
        (slot key names fields).map fun p =>
          ⟨p.1,p.2.emit e,.field found h.1 h.2 p.2 ready⟩
      else none
  | .letE x y => do
    let a ← elaborate Γ x
    let b ← elaborate (a.layout :: Γ) y
    return ⟨b.layout, .letE a.expr b.expr, .letE a.derives b.derives⟩
  | .lam a x => do
    let b ← elaborate (a :: Γ) x
    return ⟨.arrow a b.layout,.lam (.pure a.witness) b.expr,.lam b.derives⟩
  | .app f x => do
    let ⟨.arrow a b, fn, ready⟩ ← elaborate Γ f | none
    let ⟨argLayout, arg, hasArg⟩ ← elaborate Γ x
    if h : argLayout = a then
      by
        subst argLayout
        exact some ⟨b,StrictApplication.forceApplication fn arg,.app ready hasArg⟩
    else none
  | .request k x => do
    let ⟨.atom,payload,ok⟩ ← elaborate Γ x | none
    return ⟨.atom,.request k payload,.request ok⟩
  | .boundary b x => do
    let a ← elaborate Γ x
    return ⟨a.layout,.boundary b a.expr,.boundary a.derives⟩
  | .handler k x y z => do
    let a ← elaborate Γ x
    let b ← elaborate (a.layout :: Γ) y
    let ⟨other, op, derivation⟩ ← elaborate (.atom :: .arrow .atom a.layout :: Γ) z
    if h : other = b.layout then
      by
        subst other
        exact some ⟨b.layout, .handler k b.layout.witness a.expr b.expr op,
          .handler a.derives b.derives derivation⟩
    else none

/-- The ordinary-call form above is strict and saturated. No permission
to generalize a computed application is added at a binding. -/
inductive Compiles : (Γ : List Layout) → Program n Key Atom → (a : Layout) →
    Block n Key Atom (shapes Γ) a.shape → Prop where
  | last : Emits δ Γ x a e → Compiles Γ (.last x) a (.last e)
  | bind : Emits δ Γ x a e → Compiles (a :: Γ) body b block →
      Compiles Γ (.bind x body) b (.bind (.head []) e block)

structure Lowered (Γ : List Layout) (src : Program n Key Atom) where
  layout : Layout
  block : Block n Key Atom (shapes Γ) layout.shape
  derives : Compiles δ Γ src layout block

def lower (Γ : List Layout) : (src : Program n Key Atom) → Option (Lowered δ Γ src)
  | .last x => do
    let e ← elaborate δ Γ x
    return ⟨e.layout, .last e.expr, .last e.derives⟩
  | .bind x body => do
    let rhs ← elaborate δ Γ x
    let more ← lower (rhs.layout :: Γ) body
    return ⟨more.layout,.bind (.head []) rhs.expr more.block,.bind rhs.derives more.derives⟩

variable [DecidableEq Key]

def infer (δ : Decls n Key Atom) (Γ : List Layout) (ctx : SchemeEnv Key (Fin n) α) (src : Program n Key Atom) :
    Option (Artifact n Key Atom Γ α) :=
  match lower δ Γ src with
  | none => none
  | some result => some ⟨result.layout,code result.block,UnifiedInference.infer ctx result.block⟩

variable {δ} {Γ : List Layout} {ctx : SchemeEnv Key (Fin n) α}
    {src : Program n Key Atom} {artifact : Artifact n Key Atom Γ α}

theorem elaborated (ok : infer δ Γ ctx src = some artifact) :
    ∃ block, Compiles δ Γ src artifact.layout block ∧ code block = artifact.code ∧
      UnifiedInference.infer ctx block = artifact.scheme := by
  unfold infer at ok
  cases result : lower δ Γ src with
  | none => simp [result] at ok
  | some plan =>
    simp [result] at ok
    subst artifact
    exact ⟨plan.block,plan.derives,rfl,rfl⟩

theorem exact_instances (ok : infer δ Γ ctx src = some artifact)
    (ρ : α → CoreComp n Key) (bs : List (CoreBinding n Key))
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ctx bs) :
    ∃ block, Compiles δ Γ src artifact.layout block ∧ code block = artifact.code ∧
      ∀ c, Instance artifact.scheme ρ c ↔ block.Typing bs c := by
  obtain ⟨block,formed,compiled,scheme⟩ := elaborated ok
  exact ⟨block,formed,compiled,fun c => scheme ▸ infer_exact ctx block ρ c bs related⟩

theorem sound (ok : infer δ Γ ctx src = some artifact) (ρ : α → CoreComp n Key)
    (c : CoreComp n Key) (runtime : Env (Tree n Key Atom) (shapes Γ)) (depth : Nat)
    (typed : Instance artifact.scheme ρ c) (inputs : EnvRel ctx ρ runtime) :
    SafePrefix c depth (eval runtime artifact.code) := by
  obtain ⟨block,_,compiled,scheme⟩ := elaborated ok
  rw [← compiled]
  rw [← scheme] at typed
  exact UnifiedInference.sound ctx block ρ c runtime depth typed inputs

/-- A semantic consequence of the declarative rule, independently of
elaboration success. One path serves every runtime and every response
of an effectful receiver. -/
theorem Emits.field_path {x : Term n Key Atom} {e : Expr n Key Atom (shapes Γ) l.shape}
    (formed : Emits δ Γ (.field x name) l e) :
    ∃ (owner : Nat) (labels : List Nat) (fields : Layout) (p : Slot labels fields name l)
      (source : Expr n Key Atom (shapes Γ) (Layout.record owner fields).shape),
      δ.fields owner = some labels ∧ labels.Nodup ∧ labels[p.index]? = some name ∧
      Emits δ Γ x (.record owner fields) source ∧
      ∀ env, eval env e = (eval env source).bind (fun v => .pure (p.read v)) := by
  cases formed with
  | field found distinct _ p input =>
    exact ⟨_,_,_,p,_,found,distinct,p.lookup,input,p.eval_emit _⟩

/-- A value record may contain arbitrary open lambda bodies. None of
these bodies is evaluated when the enclosing record is constructed. -/
inductive Stored : Term n Key Atom → Prop where
  | lit : Stored (.lit x)
  | lam : Stored (.lam a body)
  | pair : Stored x → Stored y → Stored (.pair x y)
  | record : Stored fields → Stored (.record owner fields)

theorem Emits.stored {x : Term n Key Atom} {e : Expr n Key Atom (shapes Γ) l.shape}
    (formed : Emits δ Γ x l e) (value : Stored x)
    (env : Env (Tree n Key Atom) (shapes Γ)) :
    ∃ v, eval env e = .pure v := by
  induction value generalizing l with
  | lit => cases formed; exact ⟨_,rfl⟩
  | lam => cases formed; exact ⟨_,rfl⟩
  | pair _ _ il ir =>
    cases formed with
    | pair left right =>
      obtain ⟨u,hu⟩ := il left
      obtain ⟨v,hv⟩ := ir right
      exact ⟨(u,v), by simp only [eval,hu,hv,Computation.bind]; rfl⟩
  | record _ ih =>
    cases formed with
    | record _ _ _ child =>
      obtain ⟨v,eq⟩ := ih child
      exact ⟨v,eq⟩

theorem Emits.application {f x : Term n Key Atom} {e : Expr n Key Atom (shapes Γ) l.shape}
    (formed : Emits δ Γ (.app f x) l e) :
    ∃ (a : Layout) (fn : Expr n Key Atom (shapes Γ) (.arrow a.shape l.shape))
      (arg : Expr n Key Atom (shapes Γ) a.shape),
      Emits δ Γ f (.arrow a l) fn ∧ Emits δ Γ x a arg ∧
      ∀ env, eval env e = (eval env fn).bind (fun g =>
        (eval env arg).bind (fun v => g (.pure v))) := by
  cases formed with
  | app left right => exact ⟨_,_,_,left,right,StrictApplication.eval_forceApplication _ _⟩

open OperationalCorrespondence (erase)
open InfiniteRowHygiene (emptyRow joinRow)
open RecursiveRows (SetRow)

/-- Read a component from a structural product at the very path used by
the elaborated expression. No test of a runtime value occurs here. -/
def Slot.component {names l name out} : Slot names l name out →
    CoreType n Key → Option (CoreType n Key)
  | .last, t => some t
  | .first, .pair a _ => some a
  | .next _ p, .pair _ b => p.component b
  | _, _ => none

omit [DecidableEq Key] in
theorem Slot.typed {bs : List (CoreBinding n Key)} {context : List Shape}
    (p : Slot names l name out) (e : Expr n Key Atom context l.shape)
    {input t : CoreType n Key} {row : SetRow n Key}
    (found : p.component input = some t) (source : CoreTyping bs (erase e) (input,row)) :
    CoreTyping bs (erase (p.emit e)) (t,row) := by
  induction p generalizing input with
  | last =>
    have h : input = t := Option.some.inj found
    exact h ▸ source
  | first =>
    cases input with
    | pair a b =>
      have h : a = t := Option.some.inj found
      subst t
      exact .fst source ⟨.refl _, fun _ h => h⟩
    | _ => contradiction
  | next _ p ih =>
    cases input with
    | pair a b =>
      exact ih (.snd e) (input := b) found (.snd source ⟨.refl _, fun _ h => h⟩)
    | _ => contradiction

/-- For every outer instantiation, projection preserves the immediate
row. Calling the selected function on a literal also charges its own
latent row. Sibling rows remain in the other arrows in the product. -/
theorem Slot.project_and_call (p : Slot names l name (.arrow .atom out))
    (e : Expr n Key Atom (shapes Γ) l.shape) (arg : Atom)
    (ρ : α → CoreComp n Key) (bs : List (CoreBinding n Key))
    (related : RecursiveEffects.EnvRel (Model n Key) (rowView n Key) (signatures n Key)
      ρ ctx bs)
    (input t : CoreType n Key) (now latent : SetRow n Key)
    (found : p.component input = some (.arrow (.base .unit) emptyRow t latent))
    (source : Instance (UnifiedInference.infer ctx (.last e)) ρ (input,now)) :
    Instance (UnifiedInference.infer ctx (.last (p.emit e))) ρ
      (.arrow (.base .unit) emptyRow t latent,now) ∧
    Instance (UnifiedInference.infer ctx (.last
      (StrictApplication.forceApplication (p.emit e) (.lit arg)))) ρ (t,joinRow now latent) := by
  have field := p.typed e found ((infer_exact ctx (.last e) ρ _ bs related).mp source)
  refine ⟨(infer_exact ctx _ ρ _ bs related).mpr field,
    (infer_exact ctx _ ρ _ bs related).mpr ?_⟩
  let fn : CoreComp n Key := (.arrow (.base .unit) emptyRow t latent, now)
  let param : CoreComp n Key := (.base .unit, emptyRow)
  let result : CoreComp n Key := (t, latent)
  apply RecursiveEffects.Typing.letComputed (a := fn) (b := result)
  · exact field
  · apply RecursiveEffects.Typing.letComputed (a := param) (b := result)
    · exact .lit ⟨.refl _, fun _ h => h⟩
    · apply RecursiveEffects.Typing.app (a := param) (b := result) (ef := emptyRow)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact .var rfl (.mono ⟨.refl _, fun _ h => h⟩)
      · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
    · exact ⟨.refl _, fun _ h => h.elim False.elim id⟩
  · exact ⟨.refl _, fun _ h => h⟩

section Checks

private def signature : Decls 1 Nat Nat where
  fields i := if i = 0 then some [7,8,9] else if i = 1 then some [4] else none
  lookup i := if i = 2 then some ⟨.arrow .atom .atom,
    .lam (.pure .atom) (.request 3 (.var .here))⟩ else none

private def resultRow (src : Program 1 Nat Nat) : Option (Row 1 Nat) :=
  match infer (α := Empty) signature [] [] src with
  | none => none
  | some result => (Projection.leastResult result.scheme Empty.elim).map Prod.snd

private def recordValue : Term 1 Nat Nat :=
  .record 0 (.pair (.lit 7) (.pair (.lam .atom (.request 1 (.var 0))) (.head 2)))

private def runField (k : Nat) : Program 1 Nat Nat :=
  .bind recordValue (.last (.app (.field (.var 0) k) (.lit 99)))

#guard (infer (α := Empty) signature [] [] (runField 77)).isNone
#guard (infer (α := Empty) signature [] [] (runField 7)).isNone
#guard (infer (α := Empty) signature [] [] (.last (.record 0 (.lit 7)))).isNone
#guard (infer (α := Empty) signature [] [] (.last (.head 0))).isNone
#guard (infer (α := Empty) signature [] [] (.last (.var 0))).isNone
#guard resultRow (.last (.field (.record 1 (.request 3 (.lit 7))) 4)) == some [raw 3]

private def firstRequest (src : Program 1 Nat Nat) : Option (Option Nat) :=
  match infer (α := Empty) signature [] [] src with
  | none => none
  | some result =>
    match eval Env.nil result.code with
    | .pure _ => some none
    | .request mark _ _ => some (some mark.key)

#guard firstRequest (.last recordValue) == some none
#guard firstRequest (.bind recordValue (.last (.field (.var 0) 8))) == some none
#guard firstRequest (runField 8) == some (some 1)
#guard firstRequest (runField 9) == some (some 3)
#guard firstRequest (.last (.app (.field (.field (.record 1 recordValue) 4) 9) (.lit 11))) ==
  some (some 3)

private def accepts (r : Row 1 Nat) :=
  match infer (α := Empty) signature [] [] (.last (.app (.lam .atom (.lit 0)) (.request 5 (.lit 42)))) with
  | none => none
  | some result => checkInstance result.scheme Empty.elim (.base .unit,r)

#guard accepts [raw 5] == some true
#guard accepts [] == some false

-- Check generated schemes. Strict application produces the value and
-- computed let alternatives, which share this very same assignment.
private def fieldCheck (decls : Decls 1 Nat Nat) (src : Program 1 Nat Nat)
    (r : Row 1 Nat) : Option Bool :=
  match infer (α := Empty) decls [] [] src with
  | none => none
  | some result => checkInstance result.scheme Empty.elim (.base .unit,r)

#guard fieldCheck signature (runField 8) [raw 1] == some true
#guard fieldCheck signature (runField 8) [raw 3] == some false
#guard fieldCheck signature (runField 9) [raw 3] == some true
#guard fieldCheck signature (runField 9) [raw 1] == some false
#guard fieldCheck signature (.last (.app (.head 2) (.lit 4))) [raw 3] == some true

private def indexed : Decls 1 Nat Nat :=
  { signature with fields := fun i => some (List.range i) }

private def via (value : Term 1 Nat Nat) (name : Nat) : Program 1 Nat Nat :=
  .bind value (.last (.app (.field (.var 0) name) (.lit 17)))

private def four : Term 1 Nat Nat :=
  .record 4 (.pair (.lit 1) (.pair (.lit 2) (.pair (.lit 3) (.head 2))))

#guard fieldCheck indexed (via (.record 1 (.head 2)) 0) [raw 3] == some true
#guard fieldCheck indexed (via (.record 2 (.pair (.lit 1) (.head 2))) 1) [] == some false
#guard fieldCheck indexed (via four 3) [raw 3] == some true
#guard fieldCheck indexed (via (.field (.record 2 (.pair (.lit 1) four)) 1) 3) [raw 3] == some true
#guard fieldCheck indexed (via (.field (.field (.record 1 (.record 1 four)) 0) 0) 3) [] == some false

private def openCheck (r : Row 1 Nat) : Option Bool :=
  match infer signature [.atom] [Scheme.mono (.var ())]
      (.last (.app (.field recordValue 8) (.var 0))) with
  | none => none
  | some result => checkInstance result.scheme
      (fun _ => (.base .unit, [protect 0 allowNone (raw 7)])) (.base .unit,r)

#guard openCheck [raw 1, protect 0 allowNone (raw 7)] == some true
#guard openCheck [raw 1, raw 7] == some false
#guard openCheck [protect 0 allowNone (raw 7)] == some false

end Checks

end Yulang.UnifiedInference.FieldInference
