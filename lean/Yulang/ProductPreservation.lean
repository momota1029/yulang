import Yulang.ProductDispatch

/-! Execution of name-resolved terms with product-valued operations.
The source binds an ordinary product and a function on product replies.
Only the external request tree has a single packet at each node.
We compare entire partial computation trees, including cuts, forwarded
requests and every resumption, before and after placing the converters. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ProductPackets

open FieldInference (Layout Local shapes Slot Term Emits localAt elaborate)
open OperationalTyping (Env Shape Expr)
open PartialEvaluation (Val Trace Result done stop continueWith thenDo)
open Directed (Computation raw)
open StrictApplication (Renaming rename pull pull_lift_cons pull_there_cons forceApplication)

variable {n : Nat} {Key Leaf α : Type}

abbrev Registers (n : Nat) (Key Leaf : Type) (Γ : List Layout) :=
  Env (Result n Key (Data Leaf)) (shapes Γ)

abbrev TermCode (n : Nat) (Key Leaf : Type) (Γ : List Layout) (a : Layout) :=
  Expr n Key (Data Leaf) (shapes Γ) a.shape

def armContext (sig : Signature Key α) (k : Key) (a : Layout) (Γ : List Layout) :=
  layout (sig.argument k) :: .arrow (layout (sig.reply k)) a :: Γ

/-- A layout derivation for the original syntax. No indices into the
adapter table, packet locals, or translated subterms occur here. -/
inductive Native (sig : Signature Key α) (δ : FieldInference.Decls n Key (Data Leaf)) :
    List Layout → SourceTerm n Key Leaf → Layout → Type where
  | var (v : Local Γ i a) : Native sig δ Γ (.var i) a
  | lit : Native sig δ Γ (.lit v) .atom
  | head {h : FieldInference.Head n Key (Data Leaf)} :
      δ.lookup key = some h → Native sig δ Γ (.head key) h.layout
  | pair : Native sig δ Γ x a → Native sig δ Γ y b → Native sig δ Γ (.pair x y) (.pair a b)
  | record : δ.fields owner = some names → names.Nodup → FieldInference.Fits names a →
      Native sig δ Γ x a → Native sig δ Γ (.record owner x) (.record owner a)
  | field : δ.fields owner = some names → names.Nodup → FieldInference.Fits names a →
      Slot names a key b → Native sig δ Γ x (.record owner a) → Native sig δ Γ (.field x key) b
  | letE : Native sig δ Γ x a → Native sig δ (a :: Γ) y b → Native sig δ Γ (.letE x y) b
  | lam : Native sig δ (a :: Γ) x b → Native sig δ Γ (.lam a x) (.arrow a b)
  | app : Native sig δ Γ f (.arrow a b) → Native sig δ Γ x a → Native sig δ Γ (.app f x) b
  | request : Native sig δ Γ x (layout (sig.argument k)) →
      Native sig δ Γ (.request k x) (layout (sig.reply k))
  | boundary : Native sig δ Γ x a → Native sig δ Γ (.boundary bd x) a
  | handler : Native sig δ Γ x a → Native sig δ (a :: Γ) ret b →
      Native sig δ (armContext sig k a Γ) arm b →
      Native sig δ Γ (.handler k x ret arm) b

variable {Γ Δ : List Layout} {a b : Layout}
variable {sig : Signature Key α} {δ : FieldInference.Decls n Key (Data Leaf)}
  {src dst : SourceTerm n Key Leaf}

def projectValue {names id l out} : Slot names l id out →
    Val n Key (Data Leaf) l.shape → Val n Key (Data Leaf) out.shape
  | .last, v => v
  | .first, v => v.1
  | .next _ p, v => projectValue p v.2

/-- The protocol boundary alone encodes data. A handler observes
products, with no obligation to reinstall itself on resumption. -/
def perform (sig : Signature Key α) (k : Key) (x : Value n Key Leaf (sig.argument k)) :
    Result n Key (Data Leaf) (layout (sig.reply k)).shape :=
  .request (raw k) (pack (sig.argument k) x) (fun d => .pure (unpack (sig.reply k) d))

def receive (sig : Signature Key α) (k : Key) {A B : Type}
    (arm : Value n Key Leaf (sig.argument k) →
      (Value n Key Leaf (sig.reply k) → Trace n Key (Data Leaf) A) →
      Trace n Key (Data Leaf) B)
    (d : Data Leaf) (resume : Data Leaf → Trace n Key (Data Leaf) A) :
    Trace n Key (Data Leaf) B :=
  match unpack (sig.argument k) d with
  | none => stop
  | some v => arm v (fun y => resume (pack (sig.reply k) y))

/-- No representation change is observable across a direct send and
capture, even when the arm discards or repeatedly calls its resumption. -/
theorem receive_perform [DecidableEq Key] (k : Key) {A B : Type}
    (v : Value n Key Leaf (sig.argument k))
    (next : Value n Key Leaf (sig.reply k) → Trace n Key (Data Leaf) A)
    (ret : Option A → Trace n Key (Data Leaf) B)
    (arm : Value n Key Leaf (sig.argument k) →
      (Value n Key Leaf (sig.reply k) → Trace n Key (Data Leaf) A) →
      Trace n Key (Data Leaf) B) :
    Computation.shallowHandle [k] ret (fun _ => receive sig k arm)
      (thenDo (perform sig k v) next) = arm v next := by
  have hit : Directed.Capturable [k] (raw (n := n) k) := by
    simp [Directed.Capturable, Directed.raw]
  simp only [thenDo, perform, Computation.bind, Computation.shallowHandle, hit,
    ↓reduceIte, receive, roundtrip, continueWith]

def bindArm (sig : Signature Key α) (k : Key) (a : Layout) (env : Registers n Key Leaf Γ)
    (v : Value n Key Leaf (sig.argument k))
    (resume : Value n Key Leaf (sig.reply k) → Result n Key (Data Leaf) a.shape) :
    Registers n Key Leaf (armContext sig k a Γ) :=
  Env.cons (done v) (Env.cons (s := .arrow (layout (sig.reply k)).shape a.shape)
    (done (fun arg => thenDo arg resume)) env)

variable [DecidableEq Key]

def Native.eval {Γ : List Layout} {a : Layout} {src : SourceTerm n Key Leaf} :
    Native sig δ Γ src a → Registers n Key Leaf Γ → Result n Key (Data Leaf) a.shape
  | .var v, env => env v.index
  | .lit (v := v), env => done v
  | .head (h := h) _, env => PartialEvaluation.run Env.nil h.body
  | .pair x y, env => thenDo (x.eval env) fun l => thenDo (y.eval env) fun r => done (l,r)
  | .record _ _ _ x, env => x.eval env
  | .field _ _ _ p x, env => thenDo (x.eval env) fun v => done (projectValue p v)
  | .letE x y, env => thenDo (x.eval env) fun v => y.eval (Env.cons (done v) env)
  | .lam x, env => done (fun arg => x.eval (Env.cons arg env))
  | .app f x, env => thenDo (f.eval env) fun fn => thenDo (x.eval env) fun v => fn (done v)
  | .request (k := k) x, env => thenDo (x.eval env) (perform sig k)
  | .boundary (bd := bd) x, env => (x.eval env).mapRequests bd.transform
  | .handler (k := k) (a := l) x ret arm, env =>
      Computation.shallowHandle [k]
        (continueWith fun v => ret.eval (Env.cons (done v) env))
        (fun _ => receive sig k (fun v resume => arm.eval (bindArm sig k l env v resume)))
        (x.eval env)

section Evaluation
variable {G H : List Shape} {s t : Shape}

private theorem rename_run (e : Expr n Key (Data Leaf) G s) (r : Renaming G H)
    (env : Env (Result n Key (Data Leaf)) H) :
    PartialEvaluation.run env (rename r e) = PartialEvaluation.run (pull r env) e := by
  induction e generalizing H with
  | var | lit => rfl
  | lam _ _ ih =>
    simp only [rename, PartialEvaluation.run, done]
    congr 2
    funext arg
    rw [ih, pull_lift_cons]
  | _ => simp only [rename, PartialEvaluation.run, *, pull_lift_cons]

private theorem apply_run (env : Env (Result n Key (Data Leaf)) G)
    (f : Expr n Key (Data Leaf) G (.arrow s t)) (x : Expr n Key (Data Leaf) G s) :
    PartialEvaluation.run env (forceApplication f x) =
      thenDo (PartialEvaluation.run env f) (fun g =>
        thenDo (PartialEvaluation.run env x) (fun v => g (done v))) := by
  simp only [forceApplication, PartialEvaluation.run, rename_run, pull_there_cons,
    Env.cons_here, Env.cons_there, thenDo, done, Computation.bind, continueWith]

omit [DecidableEq Key] in
private theorem associate {A B C : Type} (x : Trace n Key (Data Leaf) A)
    (f : A → Trace n Key (Data Leaf) B) (g : B → Trace n Key (Data Leaf) C) :
    thenDo (thenDo x f) g = thenDo x (fun v => thenDo (f v) g) := by
  induction x with
  | pure v => cases v <;> rfl
  | request m d k ih => exact congrArg (Computation.request m d) (funext ih)

private theorem project_run {names key} (p : Slot names a key b)
    (env : Env (Result n Key (Data Leaf)) G) (e : Expr n Key (Data Leaf) G a.shape) :
    PartialEvaluation.run env (p.emit e) =
      thenDo (PartialEvaluation.run env e) (fun v => done (projectValue p v)) := by
  induction p with
  | last =>
    simp only [Slot.emit, projectValue]
    induction PartialEvaluation.run env e with
    | pure x => cases x <;> rfl
    | request m d k ih => exact congrArg (Computation.request m d) (funext ih)
  | first => rfl
  | next _ _ ih =>
    rw [Slot.emit, ih]
    simp only [PartialEvaluation.run, associate]
    rfl
end Evaluation

section Elaboration
omit [DecidableEq Key]

private theorem local_read {i : Nat} (p : Local Γ i a) : localAt Γ i = some ⟨a,p⟩ := by
  induction p with
  | here => rfl
  | there _ ih => rw [localAt, ih]; rfl

private theorem slot_read {names key} (p : Slot names a key b) :
    FieldInference.slot key names a = some ⟨b,p⟩ := by
  induction p with
  | last | first => simp [FieldInference.slot]
  | next ne _ ih => rw [FieldInference.slot, dite_eq_right ne, ih]; rfl

private theorem checked {e : TermCode n Key Leaf Γ a} (p : Emits δ Γ src a e) :
    elaborate δ Γ src = some ⟨a,e,p⟩ := by
  induction p with
  | var v => rw [elaborate,local_read v]; rfl
  | lit => rfl
  | head h =>
    rw [elaborate]
    split
    next err => simp [h] at err
    next v found => cases Option.some.inj (found.symm.trans h); rfl
  | record h nodup fit _ ih =>
    simp only [elaborate, ih, bind, Option.bind]
    split
    next err => simp [h] at err
    next names found =>
      cases Option.some.inj (found.symm.trans h)
      rw [dite_eq_left ⟨nodup, fit⟩]
  | field h nodup fit p _ ih =>
    simp only [elaborate, ih, bind, Option.bind]
    split
    next err => simp [h] at err
    next names found =>
      cases Option.some.inj (found.symm.trans h)
      rw [dite_eq_left ⟨nodup, fit⟩, slot_read p]
      rfl
  | _ => simp only [elaborate, *, bind, Option.bind, ↓reduceDIte] <;> rfl

private theorem same_code {x y : TermCode n Key Leaf Γ a}
    (px : Emits δ Γ src a x) (py : Emits δ Γ src a y) : x = y := by
  have eq := Option.some.inj ((checked px).symm.trans (checked py))
  cases eq
  rfl

end Elaboration

def wireContext (a : Layout) (Γ : List Layout) := Layout.atom :: .arrow .atom a :: Γ

def bindWire (a : Layout) (env : Registers n Key Leaf Γ)
    (d : Data Leaf) (resume : Data Leaf → Result n Key (Data Leaf) a.shape) :
    Registers n Key Leaf (wireContext a Γ) :=
  Env.cons (s := .atom) (done d) (Env.cons (s := .arrow .atom a.shape)
    (done (fun arg => thenDo arg resume)) env)

variable {keys : List Key} {s : Scope}

/-- The two otherwise unused converters in each four-slot block provide
the receiver for the original packet and the sender for reply values. -/
private theorem armPorts {base i : Nat} {k : Key} {env : Registers n Key Leaf Δ}
    (installedHere : Installed sig keys base env) (loc : offset k keys = some i) :
    Found env (base + i + 1) (.receive (sig.argument k)) ∧
    Found env (base + i + 3) (.send (sig.reply k)) := by
  have four := selected sig keys k i loc
  have recv := congrArg (fun xs => xs[1]?) four
  have send := congrArg (fun xs => xs[3]?) four
  simp [List.getElem?_drop, ports] at recv send
  rw [Nat.add_assoc, Nat.add_assoc]
  exact ⟨installedHere _ _ recv, installedHere _ _ send⟩

private theorem adaptArm_tree {base i : Nat} {k : Key} {env : Registers n Key Leaf Δ}
    (installedHere : Installed sig keys base env) (loc : offset k keys = some i)
    {body : TermCode n Key Leaf (armContext sig k a (wireContext a Δ)) b}
    (built : Emits δ (armContext sig k a (wireContext a Δ)) dst b body) :
    ∃ code, Emits δ (wireContext a Δ) (adaptArm sig k (base+i) dst) b code ∧
      ∀ d (resume : Data Leaf → Result n Key (Data Leaf) a.shape),
        PartialEvaluation.run (bindWire a env d resume) code =
          receive sig k (fun v next =>
            PartialEvaluation.run (bindArm sig k a (bindWire a env d resume) v next) body)
            d resume := by
  obtain ⟨⟨recv, _, hr⟩, ⟨send, _, hs⟩⟩ := armPorts installedHere loc
  refine ⟨_, .letE (.lam (.app (.var (.there (.there .here)))
    (.app (.var (.there (.there (.there send)))) (.var .here))))
    (.letE (.app (.var (.there (.there (.there recv)))) (.var (.there .here))) built), ?_⟩
  intro d resume
  let sent (arg : Result n Key (Data Leaf) (layout (sig.reply k)).shape) :=
    thenDo (env send.index) fun f => thenDo arg (fun v => f (done v))
  let decoded := thenDo (env recv.index) fun f => f (done d)
  change thenDo decoded (fun v =>
      PartialEvaluation.run (Env.cons (done v)
        (Env.cons (s := .arrow (layout (sig.reply k)).shape a.shape)
          (done (fun arg => thenDo (sent arg) resume)) (bindWire a env d resume))) body) = _
  have recvd : decoded = .pure (unpack (sig.argument k) d) := by
    unfold decoded
    rw [hr]
    rfl
  have resumed (arg : Result n Key (Data Leaf) (layout (sig.reply k)).shape) :
      thenDo (sent arg) resume =
        thenDo arg (fun v => resume (pack (sig.reply k) v)) := by
    unfold sent
    rw [hs]
    change thenDo (thenDo arg (fun v => done (pack (sig.reply k) v))) resume = _
    rw [associate]
    rfl
  simp only [recvd, resumed, receive]
  cases unpack (n := n) (Key := Key) (sig.argument k) d <;> rfl

/-- Recover the typed argument and the exact computation of the original
arm for every protocol-valid packet. The continuation is the action's
own continuation, accepting the encoding of each product reply. -/
theorem adaptArm_correct {base i : Nat} {k : Key} {env : Registers n Key Leaf Δ}
    (installedHere : Installed sig keys base env) (loc : offset k keys = some i)
    {body : TermCode n Key Leaf (armContext sig k a (wireContext a Δ)) b}
    (built : Emits δ (armContext sig k a (wireContext a Δ)) dst b body)
    (tag : Leaf → Inference.Base) (ρ : α → InfiniteOperationalCorrespondence.CoreComp n Key) :
    ∃ code, ∃ p : Emits δ (wireContext a Δ) (adaptArm sig k (base+i) dst) b code,
      elaborate δ (wireContext a Δ) (adaptArm sig k (base+i) dst) = some ⟨b,code,p⟩ ∧
      ∀ d, OperationPackets.Fits (meaning ρ (sig.argument k)) (describe tag d) →
        ∃ v, Has tag sig ρ (sig.argument k) v ∧ pack (sig.argument k) v = d ∧
          ∀ resume : Data Leaf → Result n Key (Data Leaf) a.shape,
            PartialEvaluation.run (bindWire a env d resume) code =
              PartialEvaluation.run (bindArm sig k a (bindWire a env d resume) v
                (fun y => resume (pack (sig.reply k) y))) body := by
  obtain ⟨code, deriv, runs⟩ := adaptArm_tree installedHere loc built
  refine ⟨code, deriv, checked deriv, ?_⟩
  intro d ok
  obtain ⟨v, decoded, typed, exactPacket⟩ := unpack_valid tag sig ρ (sig.argument k) d ok
  refine ⟨v, typed, exactPacket, ?_⟩
  intro resume
  rw [runs, receive, decoded]

/-- Captures and all source binders have the same values on both sides.
Every extra dictionary lookup used by the converters is fixed by the
runtime table. There is no premise about the behavior of a subterm. -/
structure Corresponds (sig : Signature Key α) (keys : List Key) (s : Scope)
    (env : Registers n Key Leaf Γ) (target : Registers n Key Leaf Δ) : Prop where
  placed : Installed sig keys s.start target
  read : ∀ {i l} (v : Local Γ i l), ∃ w : Local Δ (s.index i) l, target w.index = env v.index

section Scopes
omit [DecidableEq Key]
variable {env : Registers n Key Leaf Γ} {target : Registers n Key Leaf Δ}

theorem Corresponds.local (h : Corresponds sig keys s env target)
    (a : Layout) (v : Result n Key (Data Leaf) a.shape) :
    Corresponds sig keys s.local (Γ := a :: Γ) (Δ := a :: Δ)
      (Env.cons v env) (Env.cons v target) := by
  refine ⟨push sig keys h.placed a v, ?_⟩
  intro i l p
  cases p with
  | here => exact ⟨.here, rfl⟩
  | there p =>
    obtain ⟨w, hw⟩ := h.read p
    exact ⟨.there w, hw⟩

theorem Corresponds.arm (h : Corresponds sig keys s env target)
    (x y z w : Layout)
    (v : Result n Key (Data Leaf) x.shape) (u : Result n Key (Data Leaf) y.shape)
    (p : Result n Key (Data Leaf) z.shape) (q : Result n Key (Data Leaf) w.shape) :
    Corresponds sig keys s.arm (Γ := x :: y :: Γ) (Δ := x :: y :: z :: w :: Δ)
      (Env.cons v (Env.cons u env)) (Env.cons v (Env.cons u (Env.cons p (Env.cons q target)))) := by
  refine ⟨push sig keys (push sig keys (push sig keys (push sig keys h.placed w q) z p) y u) x v,
    ?_⟩
  intro i l ref
  cases ref with
  | here => exact ⟨.here,rfl⟩
  | there ref =>
    cases ref with
    | here => exact ⟨.there .here,rfl⟩
    | there ref =>
      obtain ⟨r, hr⟩ := h.read ref
      rw [(binder_order s).2.2.1]
      exact ⟨.there (.there (.there (.there r))), hr⟩

end Scopes

section Supply
omit [DecidableEq Key]

private theorem shift {i : Nat} (env : Registers n Key Leaf Γ) (p : Local Γ i a)
    (as : List (Adapter α)) :
    ∃ q : Local (as.map Adapter.layoutOf ++ Γ) (i + as.length) a,
      (install env as) q.index = env p.index := by
  induction as with
  | nil => exact ⟨p, rfl⟩
  | cons a as ih =>
    obtain ⟨q, value⟩ := ih
    exact ⟨.there q, value⟩

theorem Corresponds.install (sig : Signature Key α) (keys : List Key)
    (env : Registers n Key Leaf Γ) :
    Corresponds sig keys (initial 0 (slots sig keys).length) (Δ := layouts sig keys Γ)
      env (ProductPackets.install env (slots sig keys)) := by
  constructor
  · intro i a hit
    rw [show (initial 0 (slots sig keys).length).start + i = i by simp [initial]]
    exact installed env _ _ _ hit
  · intro i l p
    exact shift env p _

private theorem local_initial (d h : Nat) :
    (initial d h).local = initial (d + 1) h := by
  unfold Scope.local Scope.enter initial
  simp only [Nat.add_zero, Scope.mk.injEq, true_and]
  funext i
  split <;> split <;> first | omega | split <;> omega

open DictionaryParameters (supply extend layoutOf Cache)

/-- Supplying any prefix of dictionaries on top of the converters
agrees with supplying the same dictionaries to the original environment. -/
theorem supply_corresponds (sig : Signature Key α) (keys : List Key)
    (d : DictionaryParameters.Decls n Key (Data Leaf)) (cache : Cache d) (θ : Roles.Subst)
    (env : Registers n Key Leaf Γ) (qs : List Roles.Goal)
    (actual : Registers n Key Leaf (extend d qs (layouts sig keys Γ)))
    (linked : supply d cache θ (install env (slots sig keys)) qs = some actual) :
    ∃ original, supply d cache θ env qs = some original ∧
      Corresponds sig keys (initial qs.length (slots sig keys).length)
        (Γ := extend d qs Γ) original actual := by
  induction qs with
  | nil =>
    cases Option.some.inj linked
    exact ⟨env, rfl, Corresponds.install sig keys env⟩
  | cons q qs ih =>
    rw [supply] at linked
    obtain ⟨v, found, more⟩ := Option.bind_eq_some_iff.mp linked
    obtain ⟨tail, ok, eq⟩ := Option.bind_eq_some_iff.mp more
    cases Option.some.inj eq
    obtain ⟨original,h,r⟩ := ih tail ok
    refine ⟨Env.cons v original, ?_, ?_⟩
    · rw [supply, found, Option.bind_eq_bind, Option.bind_some, h]
      rfl
    · rw [List.length_cons, ← local_initial]
      exact r.local (layoutOf d q.role) v

end Supply

variable {env : Registers n Key Leaf Γ} {target : Registers n Key Leaf Δ}

private def Realizes (δ : FieldInference.Decls n Key (Data Leaf))
    (target : Registers n Key Leaf Δ) (dst : SourceTerm n Key Leaf) (a : Layout)
    (x : Result n Key (Data Leaf) a.shape) : Prop :=
  ∃ code, Emits δ Δ dst a code ∧ PartialEvaluation.run target code = x

private theorem Realizes.run {x : Result n Key (Data Leaf) a.shape}
    {code : TermCode n Key Leaf Δ a} (h : Realizes δ target dst a x)
    (p : Emits δ Δ dst a code) : PartialEvaluation.run target code = x := by
  obtain ⟨_,q,r⟩ := h
  rw [same_code p q,r]

private theorem lower_tree (t : Native sig δ Γ src a)
    (related : Corresponds sig keys s env target)
    (ok : lower sig keys s src = some dst) :
    Realizes δ target dst a (t.eval env) := by
  induction t generalizing Δ s dst with
  | var v =>
    cases Option.some.inj ok
    obtain ⟨w, r⟩ := related.read v
    exact ⟨_, .var w, r⟩
  | lit =>
    cases Option.some.inj ok
    exact ⟨_, .lit, rfl⟩
  | @head _ _ h found =>
    cases Option.some.inj ok
    refine ⟨_, .head found, ?_⟩
    rw [Native.eval, FieldInference.Head.weaken, rename_run]
    congr 1
    apply congrArg Env.mk
    funext l i
    cases i
  | pair x y left right =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, l, _, r, rfl⟩ := ok
    obtain ⟨_, lx, el⟩ := left related l
    obtain ⟨_, ry, er⟩ := right related r
    exact ⟨_, .pair lx ry, by erw [Native.eval, PartialEvaluation.run, el, er]; rfl⟩
  | record found nodup fit x ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, l, rfl⟩ := ok
    obtain ⟨_, p, r⟩ := ih related l
    exact ⟨_, .record found nodup fit p, r⟩
  | field found nodup fit path x ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, l, rfl⟩ := ok
    obtain ⟨_, p, r⟩ := ih related l
    refine ⟨_, .field found nodup fit path p, ?_⟩
    erw [Native.eval, project_run, r]
    rfl
  | @letE _ _ l _ _ x body first rest =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, _, j, rfl⟩ := ok
    obtain ⟨_, px, rx⟩ := first related h
    obtain ⟨_, py, _⟩ := rest (related.local l stop) j
    refine ⟨_, .letE px py, ?_⟩
    erw [Native.eval, PartialEvaluation.run, rx]
    congr 1
    funext v
    exact (rest (related.local l (done v)) j).run py
  | @lam l _ _ _ body ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    obtain ⟨_, p, _⟩ := ih (related.local l stop) h
    refine ⟨_, .lam p, ?_⟩
    erw [Native.eval, PartialEvaluation.run]
    congr 1
    funext v
    exact (ih (related.local l v) h).run p
  | app f x left right =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, _, j, rfl⟩ := ok
    obtain ⟨_, pf, rf⟩ := left related h
    obtain ⟨_, px, rx⟩ := right related j
    refine ⟨_, .app pf px, ?_⟩
    erw [Native.eval, apply_run, rf, rx]
    rfl
  | @request _ _ k x ih =>
    have steps := ok
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at steps
    obtain ⟨_, _, _, h, _⟩ := steps
    obtain ⟨e, p, r⟩ := ih related h
    obtain ⟨_, q, _, ex⟩ := dispatch sig keys δ target s related.placed k _ _ _ ok h e p (checked p)
    rw [r] at ex
    exact ⟨_, q, ex⟩
  | boundary x ih =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    obtain ⟨_, p, r⟩ := ih related h
    exact ⟨_, .boundary p, by erw [Native.eval, PartialEvaluation.run, r]⟩
  | @handler _ _ l _ _ k _ action ret arm act back op =>
    simp only [lower, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, loc, _, actOK, _, backOK, _, opOK, rfl⟩ := ok
    obtain ⟨_, px, rx⟩ := act related actOK
    obtain ⟨_, py, _⟩ := back (related.local l stop) backOK
    obtain ⟨_, pz, _⟩ := op (related.arm (layout (sig.argument k))
      (.arrow (layout (sig.reply k)) l) .atom (.arrow .atom l) stop stop stop stop) opOK
    obtain ⟨_, adapted, exactArm⟩ := adaptArm_tree related.placed loc pz
    refine ⟨_, .handler px py adapted, ?_⟩
    erw [Native.eval, PartialEvaluation.run, rx]
    congr 1
    · congr 1
      funext v
      exact (back (related.local l (done v)) backOK).run py
    · funext m d resume
      erw [exactArm]
      unfold receive
      split
      · rfl
      next v _ =>
        exact (op (related.arm (layout (sig.argument k))
          (.arrow (layout (sig.reply k)) l) .atom (.arrow .atom l) (done v)
          (done (fun arg => thenDo arg (fun y => resume (pack (sig.reply k) y))))
          (done d) (done (fun arg => thenDo arg resume))) opOK).run pz

/-- Layout checking of the original term and successful adapter lookup
suffice for successful target elaboration and equality of all observations. -/
theorem lower_correct (t : Native sig δ Γ src a)
    (related : Corresponds sig keys s env target)
    (ok : lower sig keys s src = some dst) :
    ∃ code, ∃ p : Emits δ Δ dst a code,
      elaborate δ Δ dst = some ⟨a,code,p⟩ ∧ PartialEvaluation.run target code = t.eval env := by
  obtain ⟨_, p, e⟩ := lower_tree t related ok
  exact ⟨_, p, checked p, e⟩

/-- Exactly the syntactic operations requiring entries in the table.
A closed head is already compiled and does not use this table. -/
def Covered (keys : List Key) : SourceTerm n Key Leaf → Prop
  | .var _ | .lit _ | .head _ => True
  | .record _ x | .field x _ | .lam _ x | .boundary _ x => Covered keys x
  | .pair x y | .app x y | .letE x y => Covered keys x ∧ Covered keys y
  | .request k x => k ∈ keys ∧ Covered keys x
  | .handler k x y z => k ∈ keys ∧ Covered keys x ∧ Covered keys y ∧ Covered keys z

private theorem hasOffset (k : Key) (hit : k ∈ keys) : ∃ i, offset k keys = some i := by
  induction keys with
  | nil => cases hit
  | cons h rest ih =>
    rw [offset]
    split
    · exact ⟨0, rfl⟩
    next ne =>
      obtain ⟨i, ok⟩ := ih ((List.mem_cons.mp hit).resolve_left ne)
      exact ⟨4+i, by rw [ok]; rfl⟩

theorem lower_covered (sig : Signature Key α) (s : Scope)
    (all : Covered keys src) : ∃ dst, lower sig keys s src = some dst := by
  induction src generalizing s with
  | var | head | lit => exact ⟨_, rfl⟩
  | record _ _ ih | field _ _ ih | boundary _ _ ih =>
    obtain ⟨_, h⟩ := ih s all
    rw [lower, h]
    exact ⟨_, rfl⟩
  | lam _ _ ih =>
    obtain ⟨_, h⟩ := ih s.local all
    rw [lower, h]
    exact ⟨_, rfl⟩
  | pair _ _ l r | app _ _ l r =>
    obtain ⟨_, h⟩ := l s all.1
    obtain ⟨_, j⟩ := r s all.2
    rw [lower, h, j]
    exact ⟨_, rfl⟩
  | letE _ _ l r =>
    obtain ⟨_, h⟩ := l s all.1
    obtain ⟨_, j⟩ := r s.local all.2
    rw [lower, h, j]
    exact ⟨_, rfl⟩
  | request k _ ih =>
    obtain ⟨_, atKey⟩ := hasOffset k all.1
    obtain ⟨_, h⟩ := ih s all.2
    rw [lower, atKey, h]
    exact ⟨_, rfl⟩
  | handler k _ _ _ x y z =>
    obtain ⟨_, atKey⟩ := hasOffset k all.1
    obtain ⟨_, h⟩ := x s all.2.1
    obtain ⟨_, j⟩ := y s.local all.2.2.1
    obtain ⟨_, o⟩ := z s.arm all.2.2.2
    rw [lower, atKey, h, j, o]
    exact ⟨_, rfl⟩

open FieldInference (Program Compiles)

inductive NativeBlock (sig : Signature Key α) (δ : FieldInference.Decls n Key (Data Leaf)) :
    List Layout → Program n Key (Data Leaf) → Layout → Type where
  | last : Native sig δ ctx x l → NativeBlock sig δ ctx (.last x) l
  | bind : Native sig δ ctx x l → NativeBlock sig δ (l :: ctx) tail out →
      NativeBlock sig δ ctx (.bind x tail) out

def NativeBlock.eval {ctx : List Layout} {p : Program n Key (Data Leaf)} {l : Layout} :
    NativeBlock sig δ ctx p l → Registers n Key Leaf ctx → Result n Key (Data Leaf) l.shape
  | .last x, e => x.eval e
  | .bind x y, e => thenDo (x.eval e) (fun v => y.eval (Env.cons (done v) e))

variable {p q : Program n Key (Data Leaf)}

omit [DecidableEq Key] in
private theorem compiled {z : Block n Key (Data Leaf) (shapes Δ) a.shape}
    (proof : Compiles δ Δ q a z) : FieldInference.lower δ Δ q = some ⟨a,z,proof⟩ := by
  induction proof with
  | last e => rw [FieldInference.lower, checked e]; rfl
  | bind e _ ih =>
    rw [FieldInference.lower, checked e, Option.bind_eq_bind, Option.bind_some, ih]
    rfl

/-- Preservation extends across successive bindings in a placed program. -/
theorem block_correct (t : NativeBlock sig δ Γ p a)
    (related : Corresponds sig keys s env target)
    (ok : block sig keys s p = some q) :
    ∃ z, ∃ proof : Compiles δ Δ q a z, FieldInference.lower δ Δ q = some ⟨a,z,proof⟩ ∧
      PartialEvaluation.run target (code z) = t.eval env := by
  induction t generalizing Δ s q with
  | last x =>
    simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, rfl⟩ := ok
    obtain ⟨_, e, r⟩ := lower_tree x related h
    exact ⟨_, .last e, compiled (.last e), r⟩
  | @bind _ _ l _ _ x body ih =>
    simp only [block, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at ok
    obtain ⟨_, h, _, j, rfl⟩ := ok
    obtain ⟨_, px, rx⟩ := lower_tree x related h
    obtain ⟨_, py, fixed, _⟩ := ih (related.local l stop) j
    refine ⟨_, .bind px py, compiled (.bind px py), ?_⟩
    erw [NativeBlock.eval, code, PartialEvaluation.run, rx]
    congr 1
    funext v
    obtain ⟨_, py', h', r⟩ := ih (related.local l (done v)) j
    cases Option.some.inj (h'.symm.trans fixed)
    exact r

section RecursiveClients

open RecursiveExecution (partUsing)
variable {d : RecursiveExecution.Decls n Key (Data Leaf)}
  {depth dictionaries : Nat} {β : Type} {protocol : OperationPackets.Protocol Key (Data Leaf) β}
  {ctx : RecursiveExecution.Ctx n Key β}

/-- Companion placement is shared with the existing language. The
resulting block is checked here in the original, shorter context. -/
structure NativePart (sig : Signature Key α) (d : RecursiveExecution.Decls n Key (Data Leaf))
    (Γ : List Layout) (p : Program n Key (Data Leaf)) (a : Layout) where
  resolved : Program n Key (Data Leaf)
  placed : CompanionInference.Placed d p [] d.members resolved
  tree : NativeBlock sig (MethodInference.declarations (CompanionInference.roles d)) Γ resolved a

inductive NativeGroups (sig : Signature Key α) (d : RecursiveExecution.Decls n Key (Data Leaf)) :
    List Layout → RecursiveExecution.Program n Key (Data Leaf) → Layout → Type where
  | finish : NativePart sig d frame p₁ l → NativeGroups sig d frame (.finish p₁) l
  | group : NativePart sig d (l :: frame) (.last rhs) l →
      NativeGroups sig d (l :: frame) rest out →
      NativeGroups sig d frame (.group l rhs rest) out

def NativePart.unroll (part : NativePart sig d (a :: Γ) p a) (env : Registers n Key Leaf Γ) :
    Nat → Result n Key (Data Leaf) a.shape
  | 0 => stop
  | k+1 => part.tree.eval (Env.cons (part.unroll env k) env)

def NativeGroups.eval (fuel : Nat) {frame : List Layout}
    {prog : RecursiveExecution.Program n Key (Data Leaf)} {l : Layout} :
    NativeGroups sig d frame prog l → Registers n Key Leaf frame → Result n Key (Data Leaf) l.shape
  | .finish part, e => part.tree.eval e
  | .group rhs rest, e => thenDo (rhs.unroll e fuel)
      (fun v => rest.eval fuel (Env.cons (done v) e))

private theorem part_correct (part : NativePart sig d Γ p a)
    (related : Corresponds sig keys (initial (depth + dictionaries) (slots sig keys).length)
      env target) {e : TermCode n Key Leaf Δ a} {scheme}
    (ok : partUsing (conversion sig keys dictionaries) depth d protocol p Δ ctx =
      some ⟨a, e, scheme⟩) : PartialEvaluation.run target e = part.tree.eval env := by
  unfold partUsing at ok
  split at ok
  · rw [(CompanionInference.place_exact _ _ _ _ _).mpr part.placed, Option.bind_some] at ok
    obtain ⟨q, converted, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨_, _, compiled, same⟩ := block_correct part.tree related converted
    rw [compiled, Option.bind_some] at ok
    cases Option.some.inj ok
    exact same
  · contradiction

omit [DecidableEq Key] in
private theorem Corresponds.deeper
    (h : Corresponds sig keys (initial (depth + dictionaries) (slots sig keys).length) env target)
    (l : Layout) (x : Result n Key (Data Leaf) l.shape) :
    Corresponds sig keys (initial (depth + 1 + dictionaries) (slots sig keys).length)
      (Γ := l :: Γ) (Δ := l :: Δ) (Env.cons x env) (Env.cons x target) := by
  rw [Nat.add_right_comm, ← local_initial]
  exact h.local l x

/-- Every finite unfolding uses the same original partial value at the
self-reference. No agreement of recursive functions is assumed. -/
theorem groups_correct {prog : RecursiveExecution.Program n Key (Data Leaf)}
    {out : RecursiveExecution.Artifact n Key (Data Leaf) Δ β}
    (t : NativeGroups sig d Γ prog out.layout)
    (related : Corresponds sig keys (initial (depth + dictionaries) (slots sig keys).length)
      env target)
    (ok : RecursiveExecution.inferUsing (conversion sig keys dictionaries) depth d protocol Δ ctx prog = some out)
    (fuel : Nat) : RecursiveExecution.run fuel target out.code = t.eval fuel env := by
  induction prog generalizing Γ Δ depth ctx with
  | finish p =>
    rw [RecursiveExecution.inferUsing] at ok
    obtain ⟨⟨l, e, scheme⟩, h, eq⟩ := Option.bind_eq_some_iff.mp ok
    cases Option.some.inj eq
    cases t with
    | finish part => exact part_correct part related h
  | group l rhs rest ih =>
    rw [RecursiveExecution.inferUsing] at ok
    obtain ⟨_, _, ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨⟨actual, e, scheme⟩, built, ok⟩ := Option.bind_eq_some_iff.mp ok
    split at ok
    · rename_i layoutEq
      change actual = l at layoutEq
      subst actual
      obtain ⟨more, compiled, eq⟩ := Option.bind_eq_some_iff.mp ok
      cases Option.some.inj eq
      cases t with
      | group part tail =>
        have same (k : Nat) : RecursiveExecution.unroll target e k = part.unroll env k := by
          induction k with
          | zero => rfl
          | succ k u =>
            erw [RecursiveExecution.unroll, NativePart.unroll, u]
            exact part_correct part (related.deeper l (part.unroll env k)) built
        change thenDo (RecursiveExecution.unroll target e fuel)
          (fun v => RecursiveExecution.run fuel (Env.cons (done v) target) more.code) = _
        rw [NativeGroups.eval, same]
        congr 1
        funext v
        exact ih (out := more) tail (related.deeper l (done v)) compiled
    · contradiction

end RecursiveClients

open DictionaryParameters (supply extend instantiate ValidDecls Assignment)

/-- Transfer the checked kernel's safety result to the original client.
The additional source premise checks only lexical layout and companion
placement. The dictionaries are the ones linked by the compiler.
This theorem applies to the specific product conversion. -/
theorem source_sound (sig : Signature Key α) (keys : List Key)
    (tag : Leaf → Inference.Base) (d : DictionaryParameters.Decls n Key (Data Leaf))
    (Γ : List Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (client : Source n Key (Data Leaf)) (out : Artifact d (layouts sig keys Γ) α)
    (σ : Assignment n Key α) (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (env : Registers n Key Leaf Γ) (depth : Nat)
    (valid : ValidDecls d) (ok : compile sig keys tag d Γ ctx client = some out)
    (typed : Instance d (scheme d (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel d (protocol tag sig) Γ ctx σ env)
    (t : NativeGroups sig d.core (extend d client.requires Γ) client.body out.client.layout) :
    ∀ fuel, ∃ args,
      supply d (instantiate d σ out.requires out.methods fuel) σ.nominal env client.requires =
        some args ∧
      execute sig keys d Γ out σ env fuel = some (t.eval fuel args) ∧
      Observe tag sig σ.outer c (s := out.client.layout.shape) depth (t.eval fuel args) := by
  intro fuel
  obtain ⟨x, run, safe⟩ := (sound sig keys tag d Γ ctx client out σ c env depth
    valid ok typed inputs).1 fuel
  unfold compile inferWith at ok
  obtain ⟨_, _, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_, checked, eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  have linked := run
  unfold execute QualifiedExecution.run at linked
  obtain ⟨actual, supplyOK, done⟩ := Option.bind_eq_some_iff.mp linked
  obtain ⟨args, original, matchEnv⟩ :=
    supply_corresponds sig keys d _ σ.nominal env client.requires actual supplyOK
  have m : Corresponds sig keys (initial (0 + client.requires.length) (slots sig keys).length)
      args actual := by rw [Nat.zero_add]; exact matchEnv
  have same : x = t.eval fuel args :=
    (Option.some.inj done).symm.trans (groups_correct t m checked fuel)
  rw [same] at run safe
  exact ⟨args, original, run, safe⟩

end Yulang.UnifiedInference.QualifiedExecution.ProductPackets
