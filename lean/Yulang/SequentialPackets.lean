import Yulang.SequentialTyping
import Yulang.ProductOperations

/-!
# Product codecs for the sequential machine

These are ordinary closures, currying a binary constructor through two
atom inputs. A product is evaluated once before taking its projections.
The decoder's fallback is arbitrary. The proof for typed use selects
the successful branch without evaluating or assuming anything about
that fallback.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Packets

open OperationalTyping
open FieldInference (Layout shapes)
open QualifiedExecution.ProductPackets
open InfiniteOperationalCorrespondence (CoreComp Model)
open InfiniteRowHygiene (emptyRow)
open PartialEvaluation (Val Result done thenDo)
open OperationPackets (Fits)
open TypedRun (Tracks Executes Related Supplies atom_iff)

variable {n : Nat} {Key Leaf α : Type} {a b : Shape} {k : Nat}

abbrev LocalJob (n : Nat) (Key Leaf : Type) (f : Format α) :=
  Job n Key (Data Leaf) (layout f).shape

abbrev Tuple (n : Nat) (Key Leaf : Type) (f : Format α) :=
  Object n Key (Data Leaf) (layout f).shape

def restore : (f : Format α) → Value n Key Leaf f → Tuple n Key Leaf f
  | .atom _, d => .atom d
  | .pair l r, v => .pair (restore l v.1) (restore r v.2)

abbrev Fallback (n : Nat) (Key Leaf α : Type) := (f : Format α) → Data Leaf → LocalJob n Key Leaf f

def receiveObject (bad : Fallback n Key Leaf α) (f : Format α) :
    Object n Key (Data Leaf) (.arrow .atom (layout f).shape) :=
  .resume fun d =>
    match unpack f d with
    | some v => .value (restore f v)
    | none => bad f d

def glue : Object n Key (Data Leaf) (.arrow .atom (.arrow .atom .atom)) :=
  .resume fun x => .value (.resume fun y => .value (.atom (.pair x y)))

abbrev Helpers (a b : Shape) : List Shape :=
  [.arrow a .atom, .arrow b .atom, .arrow .atom (.arrow .atom .atom)]

abbrev Locals (a b : Shape) : List Shape := .pair a b :: .pair a b :: Helpers a b

/-- Slots zero and one are the evaluated pair and the suspended
argument. The remaining slots contain the two encoders and glue. -/
def assemble (a b : Shape) : Expr n Key (Data Leaf) (Locals a b) .atom :=
  .app (.app (.var (.there (.there (.there (.there .here)))))
     (.app (.var (.there (.there .here))) (.fst (.var .here))))
     (.app (.var (.there (.there (.there .here)))) (.snd (.var .here)))

def sender : (f : Format α) → Object n Key (Data Leaf) (.arrow (layout f).shape .atom)
  | .atom _ => .resume (fun z => .value (.atom z))
  | .pair l r =>
    .closure (.letE (.var .here) (assemble (layout l).shape (layout r).shape))
      (extend (.value (sender l)) (extend (.value (sender r)) (extend (.value glue) empty)))

def codec (bad : Fallback n Key Leaf α) : (a : Adapter α) → Job n Key (Data Leaf) a.layoutOf.shape
  | .send f => .value (sender f)
  | .receive f => .value (receiveObject bad f)

def load (bad : Fallback n Key Leaf α) {Γ : List Layout}
    (env : Store n Key (Data Leaf) (shapes Γ)) :
    (as : List (Adapter α)) → Store n Key (Data Leaf) (shapes (as.map Adapter.layoutOf ++ Γ))
  | [] => env
  | a :: rest => extend (codec bad a) (load bad env rest)

variable [DecidableEq Key] {tag : Leaf → Inference.Base}
  {sig : QualifiedExecution.ProductPackets.Signature Key α} {ρ : α → CoreComp n Key}

theorem restored (f : Format α) (v : Value n Key Leaf f) (ok : Has tag sig ρ f v) :
    Related k ((protocol tag sig).eval ρ) (meaning ρ f) (layout f).shape (restore f v) v := by
  induction f with
  | atom => exact atom_iff.mpr ⟨rfl, PartialEvaluation.atom_iff.mp ok⟩
  | pair l r left right => exact ⟨left v.1 ok.1, right v.2 ok.2⟩

theorem compatible (f : Format α) (x : Tuple n Key Leaf f) (v : Value n Key Leaf f)
    (h : Related k ((protocol tag sig).eval ρ) (meaning ρ f) (layout f).shape x v) :
    Has tag sig ρ f v := by
  induction f with
  | atom =>
    cases x
    exact PartialEvaluation.atom_iff.mpr (atom_iff.mp h).2
  | pair l r left right =>
    cases x
    exact ⟨left _ v.1 h.1, right _ v.2 h.2⟩

section Build
variable {Γ : List Shape} {env : Store n Key (Data Leaf) Γ}

private theorem variable_step (env : Store n Key (Data Leaf) Γ) (i : Var Γ a) :
    Steps k (.eval (.var i) env) (env i) := .step rfl (Nat.zero_le _) .here

private theorem application {f : Expr n Key (Data Leaf) Γ (.arrow a b)}
    {v : Object n Key (Data Leaf) (.arrow a b)}
    (lhs : Steps k (.eval f env) (.value v)) (arg : Expr n Key (Data Leaf) Γ a) :
    Steps k (.eval (.app f arg) env) (call v (.eval arg env)) :=
  .step rfl (Nat.zero_le _) (lhs.accept rfl (.apply (.eval arg env)))

private theorem constructor {x y : Expr n Key (Data Leaf) Γ .atom}
    {fn : Expr n Key (Data Leaf) Γ (.arrow .atom (.arrow .atom .atom))} {l r : Data Leaf}
    (pair : Steps k (.eval fn env) (.value glue))
    (left : Steps k (.eval x env) (.value (.atom l)))
    (right : Steps k (.eval y env) (.value (.atom r))) :
    Steps k (.eval (.app (.app fn x) y) env) (.value (.atom (.pair l r))) := by
  have one : Steps k (.eval (.app fn x) env)
      (.value (.resume fun d => .value (.atom (.pair l d)))) :=
    (application pair x).append (left.accept rfl (.resume _))
  exact (application one y).append (right.accept rfl (.resume _))

private theorem packed (f : Format α) (x : Tuple n Key Leaf f) (v : Value n Key Leaf f)
    (h : Related k ((protocol tag sig).eval ρ) (meaning ρ f) (layout f).shape x v)
    {arg endAt : LocalJob n Key Leaf f} (path : Steps k arg endAt) (ret : next endAt = .finished x) :
    Steps k (call (sender f) arg) (.value (.atom (pack f v))) := by
  induction f with
  | atom t =>
    cases x with
    | atom d =>
      obtain ⟨rfl, _⟩ := atom_iff.mp h
      exact path.accept ret (.resume fun z => .value (.atom z))
  | pair l r left right =>
    cases x with
    | pair x y =>
      let cap : Store n Key (Data Leaf) (Helpers (layout l).shape (layout r).shape) :=
        extend (.value (sender l)) (extend (.value (sender r)) (extend (.value glue) empty))
      let body := assemble (n := n) (Key := Key) (Leaf := Leaf) (layout l).shape (layout r).shape
      let args := @extend n Key (Data Leaf) _ _ arg cap
      let localEnv := @extend n Key (Data Leaf) _ _ (.value (.pair x y)) args
      refine Steps.step rfl (Nat.zero_le _) ?_
      refine (((variable_step args .here).append path).accept ret (.letE body args)).append ?_
      change Steps k (.eval body localEnv) _
      apply constructor
      · exact variable_step _ _
      · refine (application (v := sender l) (variable_step localEnv _) _).append ?_
        apply left x v.1 h.1 _ (show next (.value x) = .finished x from rfl)
        exact .step rfl (Nat.zero_le _) ((variable_step localEnv .here).accept rfl .fst)
      · refine (application (v := sender r) (variable_step localEnv _) _).append ?_
        apply right y v.2 h.2 _ (show next (.value y) = .finished y from rfl)
        exact .step rfl (Nat.zero_le _) ((variable_step localEnv .here).accept rfl .snd)
end Build

private theorem pack_cut (f : Format α)
    {arg atCut later : LocalJob n Key Leaf f}
    (path : Steps k arg atCut) (redex : next atCut = .step (.unfoldAt k) later) :
    ∃ before after, Steps k (call (sender f) arg) before ∧
      next before = .step (.unfoldAt k) after := by
  cases f with
  | atom =>
    refine ⟨_, .chain later (.resume fun z => .value (.atom z)), path.chain (.resume fun z => .value (.atom z)), ?_⟩
    exact congrArg (push (.resume fun z => .value (.atom z))) redex
  | pair l r =>
    let cap : Store n Key (Data Leaf) (Helpers (layout l).shape (layout r).shape) :=
      extend (.value (sender l)) (extend (.value (sender r)) (extend (.value glue) empty))
    let args := @extend n Key (Data Leaf) _ _ arg cap
    let frame := Frame.letE (assemble (layout l).shape (layout r).shape) args
    refine ⟨_, .chain later frame, .step rfl (Nat.zero_le _)
      (((variable_step args .here).append path).chain frame), ?_⟩
    exact congrArg (push frame) redex

theorem send (f : Format α) :
    Related k ((protocol tag sig).eval ρ)
      (.arrow (meaning ρ f) emptyRow (meaning ρ f) emptyRow) _ (sender f)
      (fun arg => thenDo arg (fun v => done (pack f v))) := by
  intro arg t ok
  cases ok with
  | cut path last =>
    obtain ⟨_, _, seen, redex⟩ := pack_cut f path last
    exact .cut seen redex
  | value path ret h =>
    exact .value (packed f _ _ h path ret) rfl
      (atom_iff.mpr ⟨rfl, pack_valid tag sig ρ f _ (compatible f _ _ h)⟩)
  | request _ _ impossible => exact False.elim impossible

theorem get (bad : Fallback n Key Leaf α) (f : Format α) :
    Related k ((protocol tag sig).eval ρ)
      (.arrow (meaning ρ f) emptyRow (meaning ρ f) emptyRow) _ (receiveObject bad f)
      (fun arg => thenDo arg (fun d => .pure (unpack f d))) := by
  intro arg t ok
  unfold receiveObject
  rw [call]
  apply ok.share
  intro v w result
  cases v with
  | atom d =>
    obtain ⟨rfl, packet⟩ := atom_iff.mp (result.atType ok)
    obtain ⟨x, found, valid, _⟩ := unpack_valid tag sig ρ f d packet
    simp only [accept, found]
    exact .returned (restored f x valid)

variable (tag sig ρ)

theorem codec_valid (bad : Fallback n Key Leaf α) (a : Adapter α)
    (η : Nat ⊕ α → CoreComp n Key) (outer : η ∘ Sum.inr = ρ) :
    Executes k ((protocol tag sig).eval ρ) (a.typeTerm.eval (Model n Key) η)
      (codec bad a) a.code := by
  have eq : a.typeTerm.eval (Model n Key) η =
      (.arrow (meaning ρ a.format) emptyRow (meaning ρ a.format) emptyRow, emptyRow) := by
    unfold Adapter.typeTerm
    have e := Inference.TyTerm.eval_rename (Model n Key) η (Sum.inr : α → Nat ⊕ α) (typeOf a.format)
    change _ = meaning (η ∘ Sum.inr) a.format at e
    rw [outer] at e
    exact congrArg (fun t => (StructuralBase.Ty.arrow t emptyRow t emptyRow, emptyRow)) e
  rw [eq]
  cases a with
  | send f => exact .returned (send f)
  | receive f => exact .returned (get bad f)

omit [DecidableEq Key] in
/-- State a nonempty domain for the fallback quantifier, independently
of whether there are atoms in Leaf or operations in Key. -/
theorem fallback_exists : Nonempty (Fallback n Key Leaf α) := by
  let rec fill (d : Data Leaf) : (f : Format α) → Tuple n Key Leaf f
    | .atom _ => .atom d
    | .pair l r => .pair (fill d l) (fill d r)
  exact ⟨fun f d => .value (fill d f)⟩

variable {Γ : List Layout} {ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)}
  {env : Store n Key (Data Leaf) (shapes Γ)}
  {vals : Env (Result n Key (Data Leaf)) (shapes Γ)}

def Inputs (k : Nat) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (η : Nat ⊕ α → CoreComp n Key) (env : Store n Key (Data Leaf) (shapes Γ))
    (vals : Env (Result n Key (Data Leaf)) (shapes Γ)) :=
  ∃ bs, OperationPackets.Related ((protocol tag sig).eval ρ) η ctx bs ∧
    Supplies k ((protocol tag sig).eval ρ) bs env vals

theorem load_valid (bad : Fallback n Key Leaf α) (as : List (Adapter α))
    (η : Nat ⊕ α → CoreComp n Key) (outer : η ∘ Sum.inr = ρ)
    (inputs : Inputs tag sig ρ (Γ := Γ) k ctx η env vals) :
    Inputs tag sig ρ (Γ := as.map Adapter.layoutOf ++ Γ) k (extendCtx as ctx) η
      (load (Γ := Γ) bad env as) (QualifiedExecution.ProductPackets.install (Γ := Γ) vals as) := by
  induction as with
  | nil => exact inputs
  | cons a rest ih =>
    obtain ⟨bs,related,supplied⟩ := ih
    exact ⟨_, related.mono a.typeTerm, supplied.mono _ (codec_valid tag sig ρ bad a η outer)⟩

end Yulang.UnifiedInference.SequentialExecution.Packets
