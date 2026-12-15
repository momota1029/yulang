import Yulang.MethodCallbacks

/-! A resolved constructor can store a function as its payload. The tag
determines the payload layout, independently of the other constructors.
The action is not run when storing or selecting the alternative. -/
namespace Yulang.UnifiedInference.QualifiedExecution.StoredArrows

open DictionaryParameters
open PartialEvaluation (Result Trace Val Meets Member Good done thenDo)
open InfiniteOperationalCorrespondence (CoreType)
open InfiniteRowHygiene (emptyRow joinRow Included residualRow)
open OperationalTyping (Shape Env)
open RecursiveRows (SetRow)
open RecursiveExecution (Prefix)

variable {n : Nat} {Key Atom α Tag : Type}

structure Family (n : Nat) (Key Tag : Type) where
  layout : Tag → FieldInference.Layout
  payload : Tag → CoreType n Key

variable (F : Family n Key Tag)

abbrev Value (Atom : Type) := (i : Tag) × Val n Key Atom (F.layout i).shape

def pack (i : Tag) (t : Result n Key Atom (F.layout i).shape) : Trace n Key Atom (Value F Atom) :=
  thenDo t fun v => done ⟨i, v⟩

def Fits (api : OperationPackets.Interface n Key Atom) (v : Value F Atom) :=
  Member api (F.payload v.1) (F.layout v.1).shape v.2

variable {api : OperationPackets.Interface n Key Atom} {row effects : SetRow n Key}

theorem store (i : Tag) {actual : CoreType n Key} {t : Result n Key Atom (F.layout i).shape}
    (sub : StructuralBase.Subtype Included actual (F.payload i))
    (ok : Good api (actual, row) t) : Meets api row (Fits F api) (pack F i t) := by
  have h := ok.bind (r := emptyRow) (q := Fits F api)
    (f := fun v => done ⟨i, v⟩) (fun v hv => PartialEvaluation.member_mono sub _ v hv)
  exact h.mono (fun _ mark => mark.elim id False.elim) (fun _ => id)

def select {s : Shape} (t : Trace n Key Atom (Value F Atom))
    (arms : (i : Tag) → Val n Key Atom (F.layout i).shape → Result n Key Atom s) :=
  thenDo t fun v => arms v.1 v.2

theorem select_safe {s : Shape} {t : Trace n Key Atom (Value F Atom)}
    {arms : (i : Tag) → Val n Key Atom (F.layout i).shape → Result n Key Atom s}
    {ty : CoreType n Key} (ok : Meets api row (Fits F api) t)
    (checked : ∀ i v, Member api (F.payload i) (F.layout i).shape v → Good api (ty, effects) (arms i v)) :
    Good api (ty, joinRow row effects) (select F t arms) :=
  ok.bind (fun v hv => checked v.1 v.2 hv)

/-- One arm can force the selected closure. Other arms need no such
bound. The result type can refer to the same nominal owner again. -/
theorem invoke {x y : Shape} {u v : CoreType n Key} {keys : List Key}
    {f : Val n Key Atom (.arrow x y)} {arg : Result n Key Atom x}
    (stored : Member api (.arrow u emptyRow v (Directed.Capturable keys)) (.arrow x y) f)
    (input : Good api (u, emptyRow) arg) :
    Good api (v, Directed.Capturable keys) (s := y) (f arg) :=
  stored arg input

variable [DecidableEq Key]

/-- An arm is compiled with its payload at index zero. Its new type
variable is local to that arm. No executable arm or behaviour of a
handler is supplied to the safety theorem. -/
structure Arm (Γ : List FieldInference.Layout) (α Atom : Type) (s : Shape) (i : Tag) where
  src : RecursiveExecution.Program n Key Atom
  code : RecursiveExecution.Artifact n Key Atom (F.layout i :: Γ) (Option (Slots α))
  shape : code.layout.shape = s

variable {Γ : List FieldInference.Layout} {s : Shape}

def runArm (arms : (j : Tag) → Arm F Γ α Atom s j)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ)) (k : Nat)
    (i : Tag) (v : Val n Key Atom (F.layout i).shape) : Result n Key Atom s :=
  (arms i).shape ▸ RecursiveExecution.run k (Env.cons (done v) env) (arms i).code.code

def Checked (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (arms : (j : Tag) → Arm F Γ α Atom s j) :=
  ∀ i, RecursiveExecution.infer δ.core ((liftProtocol p).rename some) (F.layout i :: Γ)
      (RecursiveExecution.inside (context [] ctx)) (arms i).src = some (arms i).code ∧
    UnifiedInference.Instance (arms i).code.scheme
      (Inference.extend (m := InfiniteOperationalCorrespondence.Model n Key)
        (assign δ σ σ.nominal) (RecursiveExecution.pureType (F.payload i))) c

theorem arm_safe (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (σ : Assignment n Key α)
    (c : InfiniteOperationalCorrespondence.CoreComp n Key)
    (arms : (j : Tag) → Arm F Γ α Atom s j)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (inputs : EnvRel δ p Γ ctx σ env) (checked : Checked F δ p ctx σ c arms)
    (k : Nat) (i : Tag) (v : Val n Key Atom (F.layout i).shape)
    (hv : Member (p.eval σ.outer) (F.payload i) (F.layout i).shape v) :
    Good (p.eval σ.outer) c (runArm F arms env k i v) := by
  obtain ⟨_, rel, supplied⟩ := inputs
  obtain ⟨ok, typed⟩ := checked i
  have valid := RecursiveExecution.valid _ _ _ _ _ _ _ _
    (Env.cons (done v) env) k ok typed
  rw [OperationPackets.Protocol.lift, protocol_eq] at valid
  apply MethodCallbacks.cast_good (arms i).shape
  apply valid
  exact ⟨_, ((rel.rename Sum.inr (assign δ σ σ.nominal) rfl).lift
    (RecursiveExecution.pureType (F.payload i))).mono (.pure (.var none)), supplied.mono (RecursiveExecution.pureType (F.payload i)) (done v) hv⟩

theorem sound (δ : Decls n Key Atom) (p : OperationPackets.Protocol Key Atom α)
    (Γ : List FieldInference.Layout) (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α))
    (src : Source n Key Atom) (out : Artifact δ Γ α) (σ : Assignment n Key α)
    (env : Env (Result n Key Atom) (FieldInference.shapes Γ))
    (i : Tag) (u v input output : CoreType n Key) (keys : List Key)
    (immediate latent : SetRow n Key)
    (valid : ValidDecls δ) (ok : infer δ p Γ ctx src = some out)
    (typed : Instance δ (scheme δ Γ out) σ (.arrow u emptyRow v latent, immediate))
    (inputs : EnvRel δ p Γ ctx σ env)
    (layout : out.client.layout.shape = (F.layout i).shape)
    (declared : F.payload i = .arrow input emptyRow output (Directed.Capturable keys))
    (contra : StructuralBase.Subtype Included input u)
    (co : StructuralBase.Subtype Included v output)
    (empty : Included (residualRow keys latent) emptyRow)
    {s : Shape} (ty : CoreType n Key) (armsRow : SetRow n Key)
    (arms : (j : Tag) → Arm F Γ α Atom s j)
    (checked : Checked F δ p ctx σ (ty, armsRow) arms) (depth k : Nat) :
    ∃ t, run δ Γ out σ env k = some t ∧
      Meets (p.eval σ.outer) immediate (Fits F (p.eval σ.outer)) (pack F i (layout ▸ t)) ∧
      Prefix (p.eval σ.outer) (ty, joinRow immediate armsRow) depth
        (select F (pack F i (layout ▸ t)) (runArm F arms env k)) := by
  let c : InfiniteOperationalCorrespondence.CoreComp n Key := (.arrow u emptyRow v latent, immediate)
  obtain ⟨t, found, h⟩ := MethodCallbacks.run_good δ p Γ ctx src out σ env c valid ok typed inputs k
  have moved := MethodCallbacks.cast_good layout h
  have sub : StructuralBase.Subtype Included c.1 (F.payload i) := by
    rw [declared]
    exact MethodCallbacks.fits_arrow keys latent u v input output contra co empty
  have packed := store F i sub moved
  exact ⟨t, found, packed, RecursiveExecution.prefix_of_valid _ _ _
    (select_safe F packed (arm_safe F δ p ctx σ _ arms env inputs checked k))⟩

end Yulang.UnifiedInference.QualifiedExecution.StoredArrows
