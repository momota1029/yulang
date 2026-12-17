import Yulang.ProductRecovery

/-! Finite families of payloads and closure representations. A path
chooses a branch, whose payload is an arbitrary product. The tags are
resolved identities in the packet language. Only injection and selection
are primitives. Branch functions, including their effects, are checked
and evaluated as ordinary expressions in the client. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives

open FieldInference (Layout Local)
open OperationalTyping (Env Shape)
open PartialEvaluation (Val Result Trace done thenDo Member Good)
open InfiniteOperationalCorrespondence (CoreComp Model)
open Inference (TyTerm CompTerm Base)
open OperationPackets (Fits)

variable {n : Nat} {Key Leaf α : Type}

inductive Family (α : Type) where
  | leaf (f : Format α)
  | fork (i j : Nat) (apart : i ≠ j) (l r : Family α)

def Family.format : Family α → Format α
  | .leaf f => f
  | .fork i j _ l r => .atom (.union (.variant i (typeOf l.format)) (.variant j (typeOf r.format)))

inductive Path : Family α → Format α → Type where
  | here : Path (.leaf f) f
  | left : Path l f → Path (.fork i j apart l r) f
  | right : Path r f → Path (.fork i j apart l r) f

variable {t : Family α} {f : Format α}

def inject {t : Family α} {f : Format α} :
    Path t f → Value n Key Leaf f → Value n Key Leaf t.format
  | .here, x => x
  | .left (i := i) (l := l) p, x => Data.variant i (pack l.format (inject p x))
  | .right (j := j) (r := r) p, x => Data.variant j (pack r.format (inject p x))

def packet (p : Path t f) (x : Value n Key Leaf f) := pack t.format (inject p x)

variable (tag : Leaf → Base) (sig : Signature Key α) (ρ : α → CoreComp n Key)

/-- Injection preserves every leaf, including values produced by
effectful calculations. -/
theorem inject_valid (p : Path t f) (v : Value n Key Leaf f) (ok : Has tag sig ρ f v) :
    Has tag sig ρ t.format (inject p v) := by
  induction p with
  | here => exact ok
  | left p ih =>
    apply PartialEvaluation.atom_iff.mpr
    exact Fits.unionL (Fits.variant (pack_valid tag sig ρ _ _ (ih v ok)))
  | right p ih =>
    apply PartialEvaluation.atom_iff.mpr
    exact Fits.unionR (Fits.variant (pack_valid tag sig ρ _ _ (ih v ok)))

private theorem tagged {i : Nat} (d : Data Leaf)
    (ok : Fits (.variant i (meaning ρ f)) (describe tag d)) :
    ∃ v, Has tag sig ρ f v ∧ Data.variant i (pack f v) = d := by
  cases d <;> simp only [describe] at ok <;> cases ok
  rename_i x valid
  obtain ⟨v,_,h,rfl⟩ := unpack_valid tag sig ρ f x valid
  exact ⟨v,h,rfl⟩

/-- Every accepted payload comes from a real branch. The witness
includes the actual data, not only a proof about its tag. -/
theorem decompose (x : Value n Key Leaf t.format) (ok : Has tag sig ρ t.format x) :
    ∃ f, ∃ p : Path t f, ∃ v, Has tag sig ρ f v ∧ inject p v = x := by
  induction t with
  | leaf f => exact ⟨f,.here,x,ok,rfl⟩
  | fork i j apart l r first second =>
    have fit : Fits (.union (.variant i (meaning ρ l.format)) (.variant j (meaning ρ r.format)))
        (describe tag x) := PartialEvaluation.atom_iff.mp ok
    cases fit with
    | unionL h =>
      obtain ⟨w,valid,rfl⟩ := tagged tag sig ρ (f := l.format) x h
      obtain ⟨f,p,v,hv,rfl⟩ := first w valid
      exact ⟨f,.left p,v,hv,rfl⟩
    | unionR h =>
      obtain ⟨w,valid,rfl⟩ := tagged tag sig ρ (f := r.format) x h
      obtain ⟨f,p,v,hv,rfl⟩ := second w valid
      exact ⟨f,.right p,v,hv,rfl⟩

/-- A branch table is a product of ordinary functions. Different
branches can bind differently shaped captures. The result and the
upper bound on effects are shared. -/
def Family.table (out : Layout) : Family α → Layout
  | .leaf f => .arrow (layout f) out
  | .fork _ _ _ l r => .pair (l.table out) (r.table out)

def Family.tableType (b : CompTerm α) : Family α → TyTerm α
  | .leaf f => .arrow (typeOf f) .empty b.ty b.row
  | .fork _ _ _ l r => .pair (l.tableType b) (r.tableType b)

abbrev Table (n : Nat) (Key Leaf : Type) (t : Family α) (out : Layout) :=
  Val n Key (Data Leaf) (t.table out).shape

def pick (out : Layout) {t : Family α} {f : Format α} :
    Path t f → Table n Key Leaf t out →
      (Result n Key (Data Leaf) (layout f).shape → Result n Key (Data Leaf) out.shape)
  | .here, fn => fn
  | .left p, fs => pick out p fs.1
  | .right p, fs => pick out p fs.2

def select (out : Layout) :
    (t : Family α) → Value n Key Leaf t.format → Table n Key Leaf t out →
      Result n Key (Data Leaf) out.shape
  | .leaf _, v, fn => fn (done v)
  | .fork i j _ l r, d, fs =>
    match (d : Data Leaf) with
    | .variant k x =>
      if k = i then thenDo (.pure (unpack l.format x)) fun y => select out l y fs.1
      else if k = j then thenDo (.pure (unpack r.format x)) fun y => select out r y fs.2
      else PartialEvaluation.stop
    | _ => PartialEvaluation.stop

/-- Selection on the encoded representation agrees with direct indexing
in the original family. It applies exactly one function and passes it
the same captures without re-evaluating them. -/
theorem select_inject (out : Layout) (p : Path t f) (v : Value n Key Leaf f)
    (fs : Table n Key Leaf t out) :
    select out t (inject p v) fs = pick out p fs (done v) := by
  induction p with
  | here => rfl
  | left p ih =>
    simp only [inject, select, ↓reduceIte, roundtrip, pick]
    exact ih v fs.1
  | @right _ _ _ _ apart _ p ih =>
    simp only [inject, select, Ne.symm apart, ↓reduceIte, roundtrip, pick]
    exact ih v fs.2

def AllGood (out : Layout) (b : CompTerm α) (fs : Table n Key Leaf t out) :=
  Member ((protocol tag sig).eval ρ) ((t.tableType b).eval (Model n Key) ρ)
    (t.table out).shape fs

theorem pick_valid (out : Layout) (b : CompTerm α) (p : Path t f) (v : Value n Key Leaf f)
    (fs : Table n Key Leaf t out) (branches : AllGood tag sig ρ out b (t := t) fs)
    (ok : Has tag sig ρ f v) :
    Good ((protocol tag sig).eval ρ) (s := out.shape) (b.eval (Model n Key) ρ)
      (pick out p fs (done v)) := by
  induction p with
  | here => exact branches (done v) ok
  | left p ih => exact ih v fs.1 branches.1 ok
  | right p ih => exact ih v fs.2 branches.2 ok

/-- No fallthrough is possible for data admitted by the operation's
type. The selected function is typed by the caller's branch table. -/
theorem select_valid (out : Layout) (b : CompTerm α) (t : Family α)
    (x : Value n Key Leaf t.format) (fs : Table n Key Leaf t out)
    (ok : Has tag sig ρ t.format x) (branches : AllGood tag sig ρ out b (t := t) fs) :
    Good ((protocol tag sig).eval ρ) (s := out.shape) (b.eval (Model n Key) ρ)
      (select out t x fs) := by
  obtain ⟨_,p,v,h,rfl⟩ := decompose tag sig ρ x ok
  rw [select_inject]
  exact pick_valid tag sig ρ out b p v fs branches h

/-- The payload recovered at a request contains a path and captures.
No values are fabricated from base-type labels. -/
structure Branch (n : Nat) (Key Leaf : Type) (t : Family α) where
  shape : Format α
  path : Path t shape
  value : Value n Key Leaf shape

def decode : (t : Family α) → Data Leaf → Option (Branch n Key Leaf t)
  | .leaf f, d => (unpack f d).map fun x => ⟨f,.here,x⟩
  | .fork i j _ l r, d =>
    match d with
    | .variant k x =>
      if k = i then (decode l x).map fun b => ⟨_,.left b.path,b.value⟩
      else if k = j then (decode r x).map fun b => ⟨_,.right b.path,b.value⟩
      else none
    | _ => none

theorem decode_packet (p : Path t f) (v : Value n Key Leaf f) :
    decode t (packet p v) = some (Branch.mk f p v) := by
  induction p with
  | @here f =>
    change (unpack f (pack f v)).map _ = _
    rw [roundtrip]
    rfl
  | left p ih =>
    change decode _ (Data.variant _ (packet p v)) = _
    rw [decode, ite_eq_left rfl, ih v]
    rfl
  | @right _ _ _ _ apart _ p ih =>
    change decode _ (Data.variant _ (packet p v)) = _
    rw [decode, ite_eq_right (Ne.symm apart), ite_eq_left rfl, ih v]
    rfl

theorem decode_valid (t : Family α) (d : Data Leaf)
    (ok : Fits (meaning ρ t.format) (describe tag d)) :
    ∃ b : Branch n Key Leaf t, decode t d = some b ∧ Has tag sig ρ b.shape b.value ∧
      packet b.path b.value = d := by
  obtain ⟨x,_,good,rfl⟩ := unpack_valid tag sig ρ t.format d ok
  obtain ⟨f,p,v,h,rfl⟩ := decompose tag sig ρ x good
  exact ⟨⟨f,p,v⟩, decode_packet p v, h, rfl⟩

/-- A select primitive operates on an evaluated payload and an evaluated
table. It does not contain the source code for a single branch. -/
inductive Primitive (α : Type) where
  | make {t : Family α} {f : Format α} (p : Path t f)
  | choose (t : Family α) (out : Layout) (b : CompTerm α)

def Primitive.layoutOf : Primitive α → Layout
  | .make (t := t) (f := f) _ => .arrow (layout f) (layout t.format)
  | .choose t out _ => .arrow (.pair (layout t.format) (t.table out)) out

def Primitive.signature : Primitive α → CompTerm α
  | .make (t := t) (f := f) _ =>
    .pure (.arrow (typeOf f) .empty (typeOf t.format) .empty)
  | .choose t _ b =>
    .pure (.arrow (.pair (typeOf t.format) (t.tableType b)) .empty b.ty b.row)

def Primitive.code : (p : Primitive α) → Result n Key (Data Leaf) p.layoutOf.shape
  | .make p => done (fun arg => thenDo arg (fun v => done (inject p v)))
  | .choose t out _ => done (fun arg => thenDo arg (fun v => select out t v.1 v.2))

theorem primitive_good (p : Primitive α) :
    Good ((protocol tag sig).eval ρ) (p.signature.eval (Model n Key) ρ)
      (s := p.layoutOf.shape) p.code := by
  cases p with
  | make path =>
    intro arg ok
    obtain ⟨_ | v,rfl⟩ := PartialEvaluation.Meets.pure ok
    · trivial
    · exact inject_valid tag sig ρ path v ok
  | choose t out b =>
    intro arg ok
    obtain ⟨_ | v,rfl⟩ := PartialEvaluation.Meets.pure ok
    · trivial
    · exact select_valid tag sig ρ out b t v.1 v.2 ok.1 ok.2

variable {Γ : List Layout}

def withLayouts (ps : List (Primitive α)) (Γ : List Layout) :=
  ps.map Primitive.layoutOf ++ Γ

def withContext (ps : List (Primitive α)) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) :=
  ps.map (fun p => RecursiveEffects.Scheme.mono (p.signature.rename Sum.inr)) ++ ctx

def withValues (env : Registers n Key Leaf Γ) : (ps : List (Primitive α)) →
    Registers n Key Leaf (withLayouts ps Γ)
  | [] => env
  | p :: ps => Env.cons p.code (withValues env ps)

theorem withValues_valid (ps : List (Primitive α))
    {ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)} {env : Registers n Key Leaf Γ}
    (η : Nat ⊕ α → CoreComp n Key) (outer : η ∘ Sum.inr = ρ)
    (inputs : RecursiveExecution.EnvRel ((protocol tag sig).eval ρ) ctx η env) :
    RecursiveExecution.EnvRel ((protocol tag sig).eval ρ) (withContext ps ctx) η
      (withValues env ps) := by
  induction ps with
  | nil => exact inputs
  | cons p ps ih =>
    obtain ⟨_, rel, supplied⟩ := ih
    have good : Good ((protocol tag sig).eval ρ)
        ((p.signature.rename Sum.inr).eval (Model n Key) η)
        (s := p.layoutOf.shape) p.code := by
      erw [CompTerm.eval_rename, outer]
      exact primitive_good tag sig ρ p
    exact ⟨_, rel.mono (p.signature.rename Sum.inr), supplied.mono _ _ good⟩

theorem at_port (env : Registers n Key Leaf Γ) (ps : List (Primitive α))
    {p : Primitive α} {i : Nat} (hit : ps[i]? = some p) :
    ∃ q : Local (withLayouts ps Γ) i p.layoutOf, withValues env ps q.index = p.code := by
  induction ps generalizing i with
  | nil => cases i <;> cases hit
  | cons a ps ih =>
    cases i with
    | zero =>
      cases Option.some.inj hit
      exact ⟨.here,rfl⟩
    | succ i =>
      obtain ⟨q,h⟩ := ih (i := i) hit
      exact ⟨.there q,h⟩

structure Channels (Key α : Type) where
  input : Key → Family α
  output : Key → Family α

def Channels.wire (c : Channels Key α) : Signature Key α :=
  ⟨fun k => (c.input k).format, fun k => (c.output k).format⟩

variable (channels : Channels Key α)

/-- Both incoming and outgoing alternatives are explicit. Responses
quantify over all branches and all values in their declared types. -/
def ObserveBranches (c : CoreComp n Key) {s : Shape} :
    Nat → Result n Key (Data Leaf) s → Prop
  | 0, _ => True
  | _+1, .pure none => True
  | _+1, .pure (some v) => Member ((protocol tag channels.wire).eval ρ) c.1 s v
  | depth+1, .request m d resume =>
    c.2 m ∧
    (∃ b : Branch n Key Leaf (channels.input m.key),
      decode (channels.input m.key) d = some b ∧
      Has tag channels.wire ρ b.shape b.value ∧ packet b.path b.value = d) ∧
    ∀ f, ∀ p : Path (channels.output m.key) f, ∀ y, Has tag channels.wire ρ f y →
      ObserveBranches c depth (resume (packet p y))

theorem observe_branches_iff (c : CoreComp n Key) {s : Shape} (depth : Nat)
    (r : Result n Key (Data Leaf) s) :
    ObserveBranches tag ρ channels c depth r ↔ Observe tag channels.wire ρ c depth r := by
  induction depth generalizing r with
  | zero => rfl
  | succ depth ih =>
    cases r with
    | pure x => cases x <;> rfl
    | request m d resume =>
      constructor
      · rintro ⟨row,⟨b,_,hx,rfl⟩,next⟩
        refine ⟨row,⟨inject b.path b.value,roundtrip _ _,inject_valid tag channels.wire ρ _ _ hx,rfl⟩,?_⟩
        intro y hy
        obtain ⟨f,p,v,h,rfl⟩ := decompose tag channels.wire ρ
          (t := channels.output m.key) y hy
        exact (ih _).mp (next f p v h)
      · rintro ⟨row,⟨x,_,hx,rfl⟩,next⟩
        refine ⟨row,decode_valid tag channels.wire ρ (channels.input m.key) _
          (pack_valid tag channels.wire ρ _ x hx),?_⟩
        intro f p v h
        exact (ih _).mpr (next (inject p v) (inject_valid tag channels.wire ρ p v h))

/-- Enumerating paths produces all the constructor bindings for a
family, even when multiple leaves have exactly the same format. -/
def Family.paths : (t : Family α) → List (Σ f, Path t f)
  | .leaf f => [⟨f,.here⟩]
  | .fork _ _ _ l r =>
    l.paths.map (fun p => ⟨p.1,.left p.2⟩) ++ r.paths.map (fun p => ⟨p.1,.right p.2⟩)

theorem listed (p : Path t f) : ⟨f,p⟩ ∈ t.paths := by
  induction p with
  | here => exact .head _
  | left p ih => exact List.mem_append_left _ (List.mem_map.mpr ⟨_,ih,rfl⟩)
  | right p ih => exact List.mem_append_right _ (List.mem_map.mpr ⟨_,ih,rfl⟩)

def Family.bindings (t : Family α) (out : Layout) (b : CompTerm α) : List (Primitive α) :=
  .choose t out b :: t.paths.map (fun p => .make p.2)

theorem loaded (env : Registers n Key Leaf Γ) (t : Family α) (out : Layout) (b : CompTerm α)
    (ps : List (Primitive α)) :
    let ops := t.bindings out b ++ ps
    (∃ i, ∃ q : Local (withLayouts ops Γ) i (Primitive.choose t out b).layoutOf,
      withValues env ops q.index = (Primitive.choose t out b).code) ∧
    ∀ f, ∀ p : Path t f, ∃ j, ∃ r : Local (withLayouts ops Γ) j (Primitive.make p).layoutOf,
      withValues env ops r.index = (Primitive.make p).code := by
  constructor
  · exact ⟨0, .here, rfl⟩
  · intro f p
    have h : Primitive.make p ∈ t.bindings out b ++ ps :=
      List.mem_append_left _ (.tail _ (List.mem_map.mpr ⟨_,listed p,rfl⟩))
    obtain ⟨i, hit⟩ := List.mem_iff_getElem?.mp h
    exact ⟨i, at_port env _ hit⟩

private theorem associate {A B C : Type} (x : Trace n Key (Data Leaf) A)
    (f : A → Trace n Key (Data Leaf) B) (g : B → Trace n Key (Data Leaf) C) :
    thenDo (thenDo x f) g = thenDo x (fun v => thenDo (f v) g) := by
  induction x with
  | pure v => cases v <;> rfl
  | request m d k ih => exact congrArg (Directed.Computation.request m d) (funext ih)

variable [DecidableEq Key] {δ : FieldInference.Decls n Key (Data Leaf)}
  {src tbl : SourceTerm n Key Leaf} {i : Nat}

/-- A computed capture is evaluated first. The operation sends one
packet. Requests encountered while building the capture are preserved. -/
theorem request_made (k : Key) (env : Registers n Key Leaf Γ)
    (p : Path (channels.input k) f) (q : Local Γ i (Primitive.make p).layoutOf)
    (installed : env q.index = (Primitive.make p).code)
    (x : Native channels.wire δ Γ src (layout f)) :
    (Native.request (k := k) (.app (.var q) x)).eval env =
      thenDo (x.eval env) (fun v =>
        .request (Directed.raw k) (packet p v)
          (fun d => .pure (unpack (channels.output k).format d))) := by
  erw [Native.eval, Native.eval, Native.eval, installed]
  change thenDo (thenDo (x.eval env) (fun v => done (inject p v))) _ = _
  erw [associate]
  rfl

/-- Inside a shallow arm, the code for the branches can refer to both
the received value and its true continuation. Only the chosen entry
is called. -/
theorem arm_selected (k : Key) (env : Registers n Key Leaf Γ)
    (a out : Layout) (b : CompTerm α) (p : Path (channels.input k) f)
    (q : Local Γ i (Primitive.choose (channels.input k) out b).layoutOf)
    (installed : env q.index = (Primitive.choose (channels.input k) out b).code)
    (v : Value n Key Leaf f)
    (resume : Value n Key Leaf (channels.output k).format → Result n Key (Data Leaf) a.shape)
    (fs : Native channels.wire δ (armContext channels.wire k a Γ)
      tbl ((channels.input k).table out)) :
    let frame := bindArm channels.wire k a env (inject p v) resume
    (Native.app (.var (.there (.there q))) (.pair (.var .here) fs)).eval frame =
      thenDo (fs.eval frame) (fun table => pick out p table (done v)) := by
  intro frame
  have use : frame (OperationalTyping.Var.there (.there q.index)) =
      (Primitive.choose (channels.input k) out b).code := installed
  erw [Native.eval, Native.eval, Native.eval, Native.eval, Local.index, Local.index, use]
  change thenDo (thenDo (fs.eval frame) (fun w => done (inject p v,w)))
    (fun pair => select out (channels.input k) pair.1 pair.2) = _
  rw [associate]
  change thenDo (fs.eval frame) (fun w => select out (channels.input k) (inject p v) w) = _
  simp only [select_inject]

/-- For a function-valued branch, an ordinary application invokes the
selected closure with exactly its saved environment. Constructing the
closure and evaluating the argument happen in source order. -/
theorem closure_called (k : Key) (env : Registers n Key Leaf Γ)
    (a input output : Layout) (b : CompTerm α) (p : Path (channels.input k) f)
    (q : Local Γ i (Primitive.choose (channels.input k) (.arrow input output) b).layoutOf)
    (installed : env q.index = (Primitive.choose (channels.input k) (.arrow input output) b).code)
    (v : Value n Key Leaf f)
    (resume : Value n Key Leaf (channels.output k).format → Result n Key (Data Leaf) a.shape)
    (fs : Native channels.wire δ (armContext channels.wire k a Γ)
      tbl ((channels.input k).table (.arrow input output)))
    (arg : Native channels.wire δ (armContext channels.wire k a Γ) src input) :
    let frame := bindArm channels.wire k a env (inject p v) resume
    (Native.app (.app (.var (.there (.there q))) (.pair (.var .here) fs)) arg).eval frame =
      thenDo (fs.eval frame) (fun table =>
        thenDo (pick (.arrow input output) p table (done v)) (fun fn =>
          thenDo (arg.eval frame) (fun x => fn (done x)))) := by
  intro frame
  erw [Native.eval, arm_selected channels k env a (.arrow input output) b p q installed v resume fs,
    associate]
  rfl

/-- The expression that selects on a reply returns a genuine request.
The continuation equation holds for every path, every capture value
and every invocation of the continuation. -/
theorem reply_selected (k : Key) (env : Registers n Key Leaf Γ)
    (out : Layout) (b : CompTerm α)
    (q : Local Γ i (Primitive.choose (channels.output k) out b).layoutOf)
    (installed : env q.index = (Primitive.choose (channels.output k) out b).code)
    (x : Native channels.wire δ Γ src (layout (channels.input k).format))
    (fs : Native channels.wire δ Γ tbl ((channels.output k).table out)) :
    ∃ next : Data Leaf → Result n Key (Data Leaf) out.shape,
      (Native.app (.var q) (.pair (.request (k := k) x) fs)).eval env =
        thenDo (x.eval env) (fun v =>
          .request (Directed.raw k) (pack (channels.input k).format v) next) ∧
      ∀ f, ∀ p : Path (channels.output k) f, ∀ v : Value n Key Leaf f,
        next (packet p v) = thenDo (fs.eval env) (fun table => pick out p table (done v)) := by
  let next := fun d =>
    thenDo (.pure (unpack (channels.output k).format d))
      (fun payload => thenDo (fs.eval env)
        (fun table => select out (channels.output k) payload table))
  refine ⟨next, ?_, ?_⟩
  · erw [Native.eval, Native.eval, Native.eval, Native.eval, installed]
    change thenDo (thenDo (thenDo (x.eval env) (perform channels.wire k))
      (fun v => thenDo (fs.eval env) (fun w => done (v,w))))
      (fun pair => select out (channels.output k) pair.1 pair.2) = _
    erw [associate, associate]
    simp only [associate]
    rfl
  · intro f p v
    unfold next packet
    rw [roundtrip]
    change thenDo (fs.eval env) (fun table => select out (channels.output k) (inject p v) table) = _
    simp only [select_inject]

open DictionaryParameters (ValidDecls Assignment instantiate supply extend assign bodyOf
  scope premises Reachable)

variable (keys : List Key) (ps : List (Primitive α))
  (d : DictionaryParameters.Decls n Key (Data Leaf)) (Γ : List Layout)
  (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
  (client : Source n Key (Data Leaf))
  (out : Artifact d (layouts channels.wire keys (withLayouts ps Γ)) α)
  (σ : Assignment n Key α) (c : CoreComp n Key) (env : Registers n Key Leaf Γ)

/-- Compile with the layout and type of each primitive. Their code is
supplied by the kernel at execution, never by the caller's assumptions. -/
def prepare := compile channels.wire keys tag d (withLayouts ps Γ) (withContext ps ctx) client

omit [DecidableEq Key] in
private theorem prepared_env
    (inputs : EnvRel d (protocol tag channels.wire) Γ ctx σ env) :
    EnvRel d (protocol tag channels.wire) (withLayouts ps Γ) (withContext ps ctx) σ
      (withValues env ps) :=
  withValues_valid tag channels.wire σ.outer ps (assign d σ σ.nominal ∘ Sum.inr) rfl inputs

/-- Every request has exactly the original path and a valid tuple of
captures. Every typed path and tuple of reply values is an admissible
resumption. The same derivation works for all recursive unfoldings. -/
theorem sound (depth : Nat) (valid : ValidDecls d)
    (ok : prepare tag channels keys ps d Γ ctx client = some out)
    (typed : Instance d (scheme d (layouts channels.wire keys (withLayouts ps Γ)) out) σ c)
    (inputs : EnvRel d (protocol tag channels.wire) Γ ctx σ env) :
    ∃ t : NativeGroups channels.wire d.core (extend d client.requires (withLayouts ps Γ))
        client.body out.client.layout,
      ∀ fuel, ∃ args,
        supply d (instantiate d σ out.requires out.methods fuel) σ.nominal
          (withValues env ps) client.requires = some args ∧
        execute channels.wire keys d (withLayouts ps Γ) out σ (withValues env ps) fuel =
          some (t.eval fuel args) ∧
        ObserveBranches tag σ.outer channels c (s := out.client.layout.shape)
          depth (t.eval fuel args) := by
  have installed := prepared_env tag channels ps d Γ ctx σ env inputs
  obtain ⟨t,runs⟩ := native_sound channels.wire keys tag d (withLayouts ps Γ)
    (withContext ps ctx) client out σ c (withValues env ps) depth valid ok typed installed
  refine ⟨t, ?_⟩
  intro fuel
  obtain ⟨args, linked, r, obs⟩ := runs fuel
  exact ⟨args, linked, r, (observe_branches_iff tag σ.outer channels c depth _).mpr obs⟩

/-- The linked method bodies still use their own lexical frames. -/
theorem methods (valid : ValidDecls d)
    (ok : prepare tag channels keys ps d Γ ctx client = some out)
    (typed : Instance d (scheme d (layouts channels.wire keys (withLayouts ps Γ)) out) σ c)
    (inputs : EnvRel d (protocol tag channels.wire) Γ ctx σ env)
    (fuel : Nat) (g : Roles.Goal) (reach : Reachable d σ client.requires g) :
    let cache := instantiate d σ out.requires out.methods fuel
    ∃ i, Roles.candidates (scope d σ).cores g = [i] ∧
      ∃ body, bodyOf d i = some body ∧
        ∃ t : NativeGroups channels.wire d.core (extend d i.constraints [])
            body (DictionaryParameters.layoutOf d g.role),
          ∃ args, supply d cache (premises i g) (Γ := []) Env.nil i.constraints = some args ∧
            cache g = some (t.eval fuel args) :=
  native_method channels.wire keys tag d (withLayouts ps Γ) (withContext ps ctx) client out
    σ c (withValues env ps) valid ok typed
    (prepared_env tag channels ps d Γ ctx σ env inputs) fuel g reach

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets.Alternatives
