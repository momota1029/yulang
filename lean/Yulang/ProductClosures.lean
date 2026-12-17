import Yulang.ProductAlternatives

/-! Defunctionalization for a closed family of code alternatives.
A branch contains a lambda body under an argument and a tuple of captures.
One table of lambdas is bound outside the operation. Only a branch tag
and its data cross the operation boundary. We compare this implementation
against evaluating the selected body directly in its lexical environment. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives

open FieldInference (Layout Local Term)
open OperationalTyping (Env)
open Inference (CompTerm)
open PartialEvaluation (Result Val thenDo done)

variable {n : Nat} {Key Leaf α : Type}

inductive Bodies (sig : Signature Key α) (δ : FieldInference.Decls n Key (Data Leaf))
    (Γ : List Layout) (input output : Layout) : Family α → Type where
  | leaf {f : Format α} {src : SourceTerm n Key Leaf} :
      Native sig δ (input :: layout f :: Γ) src output →
      Bodies sig δ Γ input output (.leaf f)
  | fork : Bodies sig δ Γ input output l → Bodies sig δ Γ input output r →
      Bodies sig δ Γ input output (.fork i j apart l r)

variable {sig : Signature Key α} {δ : FieldInference.Decls n Key (Data Leaf)}
  {Γ : List Layout} {input output : Layout} {t : Family α} {f : Format α}

def Bodies.term {t : Family α} :
    Bodies sig δ Γ input output t → SourceTerm n Key Leaf
  | .leaf (f := f) (src := src) _ => .lam (layout f) (.lam input src)
  | .fork l r => .pair l.term r.term

def Bodies.derives {t : Family α} : (bs : Bodies sig δ Γ input output t) →
    Native sig δ Γ bs.term (t.table (.arrow input output))
  | .leaf body => .lam (.lam body)
  | .fork l r => .pair l.derives r.derives

variable [DecidableEq Key]

/-- Lexical semantics, with no conversion, wire values or table lookup. -/
def Bodies.direct (env : Registers n Key Leaf Γ) {t : Family α} {f : Format α} :
    Bodies sig δ Γ input output t → Path t f → Value n Key Leaf f →
      Result n Key (Data Leaf) input.shape → Result n Key (Data Leaf) output.shape
  | .leaf body, .here, v, arg => body.eval (Env.cons arg (Env.cons (done v) env))
  | .fork l _, .left p, v, arg => l.direct env p v arg
  | .fork _ r, .right p, v, arg => r.direct env p v arg

def Bodies.functions (env : Registers n Key Leaf Γ) {t : Family α} :
    Bodies sig δ Γ input output t → Table n Key Leaf t (.arrow input output)
  | .leaf body => fun capture =>
      done (fun arg => body.eval (Env.cons arg (Env.cons capture env)))
  | .fork l r => (l.functions env, r.functions env)

theorem Bodies.creation (env : Registers n Key Leaf Γ) (bs : Bodies sig δ Γ input output t) :
    bs.derives.eval env = done (bs.functions env) := by
  induction bs with
  | leaf => rfl
  | fork l r ih jh =>
    erw [derives, Native.eval, ih, jh]
    rfl

theorem Bodies.selected (env : Registers n Key Leaf Γ) (bs : Bodies sig δ Γ input output t)
    (p : Path t f) (v : Value n Key Leaf f) :
    pick (.arrow input output) p (bs.functions env) (done v) = done (bs.direct env p v) := by
  induction p with
  | here => cases bs; rfl
  | left p ih => cases bs with | fork l r => exact ih l v
  | right p ih => cases bs with | fork l r => exact ih r v

def instructions (p : Path t f) (input output : Layout) (b : CompTerm α) : List (Primitive α) :=
  [.make p, .choose t (.arrow input output) b]

abbrev Lexical (p : Path t f) (Γ : List Layout) (input output : Layout) (b : CompTerm α) :=
  withLayouts (instructions p input output b) Γ

abbrev Saved (p : Path t f) (Γ : List Layout) (input output : Layout) (b : CompTerm α) :=
  t.table (.arrow input output) :: Lexical p Γ input output b

abbrev Captured (p : Path t f) (Γ : List Layout) (input output : Layout) (b : CompTerm α) :=
  layout f :: Saved p Γ input output b

/-- One arbitrary call. The capture expression may itself perform effects.
The actual argument may refer to the original shallow continuation or
the received packet. The table was made in the outer lexical scope. -/
structure Invocation (ch : Channels Key α) (δ : FieldInference.Decls n Key (Data Leaf))
    (k : Key) {f : Format α} (p : Path (ch.input k) f) (Γ : List Layout)
    (input output : Layout) (b : CompTerm α) where
  bodies : Bodies ch.wire δ (Lexical p Γ input output b) input output (ch.input k)
  captureSource : SourceTerm n Key Leaf
  capture : Native ch.wire δ (Saved p Γ input output b) captureSource (layout f)
  retSource : SourceTerm n Key Leaf
  ret : Native ch.wire δ (layout (ch.output k).format :: Captured p Γ input output b)
    retSource output
  argSource : SourceTerm n Key Leaf
  arg : Native ch.wire δ (armContext ch.wire k (layout (ch.output k).format)
    (Captured p Γ input output b)) argSource input

variable {ch : Channels Key α} {k : Key} {p : Path (ch.input k) f} {b : CompTerm α}
variable (call : Invocation ch δ k p Γ input output b) (env : Registers n Key Leaf Γ)

/-- The table is local 3 in the operation arm. The maker and selector
are locals 2 and 5 at their respective uses. -/
def Invocation.term : SourceTerm n Key Leaf :=
  .letE call.bodies.term (.letE call.captureSource
    (.handler k (.request k (.app (.var 2) (.var 0))) call.retSource
      (.app (.app (.var 5) (.pair (.var 0) (.var 3))) call.argSource)))

def Invocation.derives :
    Native ch.wire δ (Lexical p Γ input output b) call.term output :=
  .letE call.bodies.derives (.letE call.capture (.handler
    (.request (.app (.var (.there (.there .here))) (.var .here))) call.ret
    (.app (.app (.var (.there (.there (.there (.there (.there .here))))))
      (.pair (.var .here) (.var (.there (.there (.there .here)))))) call.arg)))

def Invocation.direct : Result n Key (Data Leaf) output.shape :=
  let lexical := withValues env (instructions p input output b)
  let saved := Env.cons (done (call.bodies.functions lexical)) lexical
  thenDo (call.capture.eval saved) fun v =>
    let frame := bindArm ch.wire k (layout (ch.output k).format)
      (Γ := Captured p Γ input output b) (Env.cons (done v) saved) (inject p v) done
    thenDo (call.arg.eval frame) fun x => call.bodies.direct lexical p v (done x)

omit [DecidableEq Key] in
private theorem sequence_done {A B : Type} (v : A)
    (cont : A → PartialEvaluation.Trace n Key (Data Leaf) B) :
    thenDo (done v) cont = cont v := rfl

private theorem capture_visible {A : Type}
    (sig : Signature Key α) (k : Key) (v : Value n Key Leaf (sig.argument k))
    (ret : Option (Value n Key Leaf (sig.reply k)) → PartialEvaluation.Trace n Key (Data Leaf) A)
    (arm : Value n Key Leaf (sig.argument k) →
      (Value n Key Leaf (sig.reply k) → PartialEvaluation.Trace n Key (Data Leaf)
        (Value n Key Leaf (sig.reply k))) → PartialEvaluation.Trace n Key (Data Leaf) A) :
    Directed.Computation.shallowHandle [k] ret (fun _ => receive sig k arm)
      (perform sig k v) = arm v done := by
  have hit : Directed.Capturable [k] (Directed.raw (n := n) k) := by
    simp [Directed.Capturable, Directed.raw]
  simp only [perform, Directed.Computation.shallowHandle, hit, ↓reduceIte, receive,
    roundtrip]
  rfl

theorem Invocation.run_exact :
    Native.eval call.derives (withValues env (instructions p input output b)) =
      call.direct env := by
  let lexical := withValues env (instructions p input output b)
  let saved : Registers n Key Leaf (Saved p Γ input output b) :=
    Env.cons (done (call.bodies.functions lexical)) lexical
  unfold derives direct
  erw [Native.eval, Bodies.creation]
  erw [sequence_done, Native.eval]
  congr 1
  funext v
  let live : Registers n Key Leaf (Captured p Γ input output b) := Env.cons (done v) saved
  let maker : Local (Captured p Γ input output b) 2 (Primitive.make p).layoutOf :=
    .there (.there .here)
  let sel : Local (Captured p Γ input output b) 3
      (Primitive.choose (ch.input k) (.arrow input output) b).layoutOf :=
    .there (.there (.there .here))
  let capture : Native ch.wire δ (Captured p Γ input output b) (.var 0) (layout f) :=
    .var .here
  have sent := request_made ch k live p maker rfl capture
  change _ = perform ch.wire k (inject p v) at sent
  erw [Native.eval, sent, capture_visible]
  let fs : Native ch.wire δ
      (armContext ch.wire k (layout (ch.output k).format) (Captured p Γ input output b))
      (.var 3) ((ch.input k).table (.arrow input output)) :=
    .var (.there (.there (.there .here)))
  have applied := closure_called ch k live (layout (ch.output k).format)
    input output b p sel rfl v done fs call.arg
  erw [applied]
  have read : fs.eval (bindArm ch.wire k (layout (ch.output k).format) live (inject p v) done) =
      done (call.bodies.functions lexical) := rfl
  erw [read, sequence_done, Bodies.selected]
  rfl

open InfiniteOperationalCorrespondence (CoreComp Model)
open Inference (Base TyTerm)
open FieldInference (Emits elaborate)

omit [DecidableEq Key] in
private theorem protocol_rename (tag : Leaf → Base) (ch : Channels Key α)
    (η : Nat ⊕ α → CoreComp n Key) :
    ((protocol tag ch.wire).rename Sum.inr).eval η =
      (protocol tag ch.wire).eval (η ∘ Sum.inr) := by
  unfold OperationPackets.Protocol.eval OperationPackets.Protocol.rename
  congr 1 <;> funext k <;> exact TyTerm.eval_rename (Model n Key) η _ _

/-- For each covered call, the ordinary elaborator succeeds. The same
target expression works in every external environment. Its generated
constraints certify the directly evaluated body, with all the effects
of capture and argument evaluation included. -/
theorem Invocation.compile_exact (keys : List Key) (all : Covered keys call.term) :
    let ps := instructions p input output b
    let as := slots ch.wire keys
    let target := layouts ch.wire keys (Lexical p Γ input output b)
    ∃ translated, lower ch.wire keys (initial 0 as.length) call.term = some translated ∧
      ∃ e, ∃ proof : Emits δ target translated output e,
        elaborate δ target translated = some ⟨output,e,proof⟩ ∧
        (∀ external : Registers n Key Leaf Γ,
          PartialEvaluation.run (install (withValues external ps) as) e = call.direct external) ∧
        ∀ (tag : Leaf → Base) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
          (η : Nat ⊕ α → CoreComp n Key) (c : CoreComp n Key) (external : Registers n Key Leaf Γ),
          UnifiedInference.Instance (OperationPackets.compile ((protocol tag ch.wire).rename Sum.inr)
            (extendCtx as (withContext ps ctx)) (.last e)) η c →
          RecursiveExecution.EnvRel ((protocol tag ch.wire).eval (η ∘ Sum.inr)) ctx η external →
          PartialEvaluation.Good ((protocol tag ch.wire).eval (η ∘ Sum.inr)) c (s := output.shape)
            (call.direct external) := by
  intro ps as target
  obtain ⟨translated,converted⟩ := lower_covered ch.wire (initial 0 as.length) all
  let seed : Registers n Key Leaf Γ := ⟨fun _ => PartialEvaluation.stop⟩
  obtain ⟨e,proof,checked,_⟩ := lower_correct call.derives
    (Corresponds.install ch.wire keys (withValues seed ps)) converted
  have agreed (external : Registers n Key Leaf Γ) :
      PartialEvaluation.run (install (withValues external ps) as) e = call.direct external := by
    obtain ⟨_, _, built, same⟩ := lower_correct call.derives
      (Corresponds.install ch.wire keys (withValues external ps)) converted
    cases Option.some.inj (built.symm.trans checked)
    exact same.trans (call.run_exact external)
  refine ⟨translated, converted, e, proof, checked, agreed, ?_⟩
  intro tag ctx η c external typed inputs
  have ports := withValues_valid tag ch.wire (η ∘ Sum.inr) ps η rfl inputs
  obtain ⟨bs, rel, supplied⟩ :=
    install_valid tag ch.wire (η ∘ Sum.inr) as η rfl ports
  rw [← protocol_rename] at rel supplied ⊢
  have derives := (OperationPackets.compile_exact _ _ (.last e) η c bs rel).mp typed
  rw [← agreed external]
  exact PartialEvaluation.block (.last e) derives supplied


/-- Dispatch on an arbitrary received wire value. Its well-typedness
suffices to recover the source branch, captures, and the entire trace
of its lexical body at every argument. -/
theorem Bodies.dispatch_packet (bs : Bodies sig δ Γ input output t)
    (environment : Registers n Key Leaf Γ) (tag : Leaf → Base) (ρ : α → CoreComp n Key)
    (d : Data Leaf) (ok : OperationPackets.Fits (meaning ρ t.format) (describe tag d)) :
    ∃ x : Branch n Key Leaf t, decode t d = some x ∧
      Has tag sig ρ x.shape x.value ∧ packet x.path x.value = d ∧
      ∀ arg : Result n Key (Data Leaf) input.shape,
        thenDo (.pure (unpack t.format d)) (fun payload =>
          thenDo (select (.arrow input output) t payload (bs.functions environment)) (fun fn => fn arg)) =
        bs.direct environment x.path x.value arg := by
  obtain ⟨x,decoded,valid,rfl⟩ := decode_valid tag sig ρ t d ok
  refine ⟨x, decoded, valid, rfl, ?_⟩
  intro arg
  rw [packet, roundtrip]
  change thenDo (select (.arrow input output) t (inject x.path x.value) (bs.functions environment))
    (fun fn => fn arg) = _
  rw [select_inject, Bodies.selected]
  rfl

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives
