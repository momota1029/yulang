import Yulang.QualifiedUnfolding
import Yulang.ProductPreservation

/-! Open environments made by linking checked programs.
Each provider may use earlier slots, recursive groups, methods and
product-valued operations. A slot contains the provider's computation
at its declared monomorphic instance. A successful return therefore
supplies its actual value, even at higher order. Cuts and requests
remain explicit, and failure to link is never replaced by a cut.

The base environment is empty or contains only first-order data.
No assumption of extensionality is made on an arbitrary host function. -/
namespace Yulang.UnifiedInference

open OperationalTyping (Env Shape)
open FieldInference (Layout shapes)
open PartialEvaluation (Val Result Good)
open RecursiveExecution (Extends ExtEnv ExtVal Ctx)
open DictionaryParameters (Assignment Decls ValidDecls assign)
open InfiniteOperationalCorrespondence (CoreComp Model)
open Inference (CompTerm Base)
open Roles (Goal)

variable {n : Nat} {Key Leaf Atom α : Type} {s : Shape} {Γ : List Layout}

namespace RecursiveExecution

/-- This is a property of runtime layouts. An atom cannot contain a
callable value in the evaluator, regardless of the nominal type. -/
def FirstOrder : Shape → Prop
  | .atom => True
  | .pair a b => FirstOrder a ∧ FirstOrder b
  | .arrow .. => False

theorem FirstOrder.value (h : FirstOrder s) (v : Val n Key Atom s) : ExtVal s v v := by
  induction s with
  | atom => rfl
  | pair _ _ l r => exact ⟨l h.1 v.1,r h.2 v.2⟩
  | arrow => exact False.elim h

theorem FirstOrder.trace (h : FirstOrder s) (r : Result n Key Atom s) :
    Extends (ExtVal s) r r := by
  induction r with
  | pure x =>
    cases x with
    | none => exact .cut
    | some v => exact .value (h.value v)
  | request _ _ _ ih => exact .request ih

def DataOnly (Γ : List Layout) := ∀ l ∈ Γ, FirstOrder l.shape

theorem DataOnly.ext (h : DataOnly Γ) (env : Env (Result n Key Atom) (shapes Γ)) :
    ExtEnv env env := by
  intro s i
  have find {xs : List Shape} {a : Shape} (v : OperationalTyping.Var xs a) : a ∈ xs := by
    induction v with
    | here => exact .head _
    | there _ ih => exact .tail _ ih
  obtain ⟨l,m,eq⟩ := List.mem_map.mp (find i)
  exact FirstOrder.trace (s := s) (eq ▸ h l m) (env i)

end RecursiveExecution

namespace QualifiedExecution.ProductPackets

variable {sig : Signature Key α} {keys : List Key} {tag : Leaf → Base}
  {δ : Decls n Key (Data Leaf)} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {σ : Assignment n Key α} {c : CoreComp n Key} {env : Registers n Key Leaf Γ}

private theorem good_of_prefix {p : OperationPackets.Interface n Key Atom}
    {t : Result n Key Atom s} (all : ∀ depth, RecursiveExecution.Prefix p c depth t) :
    Good p c t := by
  induction t with
  | pure v => cases v <;> exact all 1
  | request m x k ih =>
    exact ⟨(all 1).1,(all 1).2.1,fun v ok => ih v fun d => (all (d+1)).2.2 v ok⟩

variable [DecidableEq Key]

/-- For use as an input in the next module we need the entire
computation, including all continuations at all finite depths. -/
theorem execute_good (valid : ValidDecls δ)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (protocol tag sig) Γ ctx σ env) (k : Nat) :
    ∃ v, execute sig keys δ Γ out σ env k = some v ∧
      Good ((protocol tag sig).eval σ.outer) (s := out.client.layout.shape) c v := by
  have finite (d : Nat) :=
    (sound sig keys tag δ Γ ctx src out σ c env d valid ok typed inputs).1 k
  obtain ⟨v,ran,_⟩ := finite 0
  refine ⟨v,ran,good_of_prefix ?_⟩
  intro d
  obtain ⟨w,same,h⟩ := finite d
  cases Option.some.inj (same.symm.trans ran)
  exact (observe_iff tag sig σ.outer c d v).mp h

/-- The shared roots can differ between separate executions. -/
def shared (sig : Signature Key α) (keys : List Key) (δ : Decls n Key (Data Leaf))
    (Γ : List Layout) (out : Artifact δ (layouts sig keys Γ) α)
    (σ : Assignment n Key α) (env : Registers n Key Leaf Γ) (extra : List Goal) (k : Nat) :=
  runShared δ (layouts sig keys Γ) out σ (install env (slots sig keys)) extra k

theorem shared_eq (extra : List Goal) (k : Nat) :
    shared sig keys δ Γ out σ env extra k = execute sig keys δ Γ out σ env k :=
  runShared_eq _ _ _ _ _ extra k

/-- A finite collection of providers in dependency order. The context
records the published instance for each slot. Each program can refer to
all earlier slots, with its own set of operation keys. -/
inductive Providers (δ : Decls n Key (Data Leaf)) (sig : Signature Key α) (tag : Leaf → Base) :
    List Layout → Ctx n Key (Nat ⊕ α) → Type 1 where
  | empty : Providers δ sig tag [] []
  | data {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)}
      (env : Registers n Key Leaf Γ) (first : RecursiveExecution.DataOnly Γ) :
      Providers δ sig tag Γ ctx
  | bind {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} (earlier : Providers δ sig tag Γ ctx)
      (keys : List Key) (src : Source n Key (Data Leaf))
      (out : Artifact δ (layouts sig keys Γ) α)
      (checked : compile sig keys tag δ Γ ctx src = some out)
      (slot : CompTerm (Nat ⊕ α)) :
      Providers δ sig tag (out.client.layout :: Γ) (.mono slot :: ctx)

namespace Providers

def Typed (σ : Assignment n Key α) {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} :
    Providers δ sig tag Γ ctx → Prop
  | .empty => True
  | .data (Γ := Γ) (ctx := ctx) inputs _ => EnvRel δ (protocol tag sig) Γ ctx σ inputs
  | .bind (Γ := Γ) prev keys _ out _ slot =>
    prev.Typed σ ∧ Instance δ (scheme δ (layouts sig keys Γ) out) σ
      (slot.eval (Model n Key) (assign δ σ σ.nominal ∘ Sum.inr))

def load (σ : Assignment n Key α) (extra : List Goal) (k : Nat)
    {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} :
    Providers δ sig tag Γ ctx → Option (Registers n Key Leaf Γ)
  | .empty => some Env.nil
  | .data inputs _ => some inputs
  | .bind (Γ := Γ) prev keys _ out _ _ => do
      let inputs ← prev.load σ extra k
      let value ← shared sig keys δ Γ out σ inputs extra k
      return Env.cons value inputs

variable (sources : Providers δ sig tag Γ ctx)

theorem load_eq (σ : Assignment n Key α) (extra : List Goal) (k : Nat) :
    sources.load σ extra k = sources.load σ [] k := by
  induction sources with
  | empty | data => rfl
  | bind _ _ _ _ _ _ ih => simp only [load, ih, shared_eq]

private theorem bind_mono {X Y : Type} {P : X → X → Prop} {Q : Y → Y → Prop}
    {x y : Option X} (h : Option.Rel P x y) (f g : X → Option Y)
    (step : ∀ a b, P a b → Option.Rel Q (f a) (g b)) :
    Option.Rel Q (x.bind f) (y.bind g) := by
  cases h with
  | none => exact .none
  | some valid => exact step _ _ valid

/-- Monotonicity of linking itself does not require satisfiability of
the schemes. Even the outer failure of linking is preserved. -/
theorem load_mono (σ : Assignment n Key α) {k m : Nat} (le : k ≤ m) (first second : List Goal) :
    Option.Rel ExtEnv (sources.load σ first k) (sources.load σ second m) := by
  induction sources with
  | empty => exact .some (fun i => nomatch i)
  | data env plain => exact .some (plain.ext env)
  | bind _ _ _ _ ok _ ih =>
    simp only [load,shared_eq]
    exact bind_mono ih _ _ fun _ _ related =>
      bind_mono (execute_mono (σ := σ) ok le related) _ _ fun _ _ slot =>
        .some (related.cons slot)

theorem load_valid (valid : ValidDecls δ) (typed : sources.Typed σ)
    (extra : List Goal) (k : Nat) :
    ∃ env, sources.load σ extra k = some env ∧ EnvRel δ (protocol tag sig) Γ ctx σ env := by
  induction sources with
  | empty => exact ⟨_,rfl,[],RecursiveEffects.EnvRel.nil _ _ _ _,fun i => nomatch i⟩
  | data => exact ⟨_,rfl,typed⟩
  | bind prev keys src out ok t ih =>
    obtain ⟨args,supplied,inputs⟩ := ih typed.1
    obtain ⟨v,ran,good⟩ := execute_good valid ok typed.2 inputs k
    refine ⟨Env.cons v args, ?_, ?_⟩
    · simp only [load,supplied,shared_eq,Option.bind_eq_bind,Option.bind_some,ran]
      rfl
    · obtain ⟨_,rel,base⟩ := inputs
      exact ⟨_,rel.mono t,base.mono _ v good⟩

structure Provides (σ : Assignment n Key α) (envs : Nat → Registers n Key Leaf Γ) : Prop where
  loaded : ∀ extra k, sources.load σ extra k = some (envs k)
  inputs : ∀ k, EnvRel δ (protocol tag sig) Γ ctx σ (envs k)
  extendsAt : ∀ ⦃k m⦄, k ≤ m → ExtEnv (envs k) (envs m)

private theorem total {X Y : Type} (f : X → Option Y) (present : ∀ x, ∃ y, f x = some y) :
    ∃ g : X → Y, ∀ x, f x = some (g x) := by
  let ok (x : X) := Option.isSome_iff_exists.mpr (present x)
  exact ⟨fun x => (f x).get (ok x), fun x => Option.eq_some_of_isSome (ok x)⟩

/-- There is one family of actual supplies for all possible sharing
contexts. Taking equal bounds gives self-related, typed environments. -/
theorem generate (valid : ValidDecls δ) (typed : sources.Typed σ) :
    ∃ envs, sources.Provides σ envs := by
  obtain ⟨envs,known⟩ := total (sources.load σ []) (fun k => by
    obtain ⟨env,h,_⟩ := sources.load_valid valid typed [] k
    exact ⟨env,h⟩)
  refine ⟨envs,fun extra k => (sources.load_eq σ extra k).trans (known k), ?_, ?_⟩
  · intro k
    obtain ⟨env,h,inputs⟩ := sources.load_valid valid typed [] k
    cases Option.some.inj (h.symm.trans (known k))
    exact inputs
  · intro k m le
    have h := sources.load_mono σ le [] []
    rw [known,known,Option.rel_some_some] at h
    exact @h

end Providers

abbrev Actual (δ : Decls n Key (Data Leaf)) (Γ : List Layout) (out : Artifact δ Γ α) :=
  Registers n Key Leaf (DictionaryParameters.extend δ out.requires Γ)

def arguments (sig : Signature Key α) (keys : List Key) (δ : Decls n Key (Data Leaf))
    (Γ : List Layout) (out : Artifact δ (layouts sig keys Γ) α)
    (σ : Assignment n Key α) (env : Registers n Key Leaf Γ) (extra : List Goal) (k : Nat) :=
  let table := DictionaryParameters.instantiate δ σ (extra ++ out.requires) out.methods k
  DictionaryParameters.supply δ table σ.nominal (install env (slots sig keys)) out.requires

open DictionaryParameters (prepareUsing instantiate supply_valid instantiate_mono supply_mono)

private theorem catalog (ok : compile sig keys tag δ Γ ctx src = some out) :
    prepareUsing δ (protocol tag sig) (methodFrame sig keys tag)
      δ.library.cores = some out.methods := by
  unfold compile inferWith at ok
  obtain ⟨cat,prepared,next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨_,_,eq⟩ := Option.bind_eq_some_iff.mp next
  cases Option.some.inj eq
  exact prepared

theorem arguments_eq (extra : List Goal) (k : Nat) :
    arguments sig keys δ Γ out σ env extra k = arguments sig keys δ Γ out σ env [] k := by
  unfold arguments
  rw [List.nil_append]
  exact DictionaryParameters.supply_congr δ _ _ _ _ _ (fun q h =>
    DictionaryParameters.shared_entry δ σ out.methods k _ _ _
      (.root q (List.mem_append_right _ h)) (.root q h))

theorem arguments_mono {left right : Registers n Key Leaf Γ} {k m : Nat}
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (le : k ≤ m) (ext : ExtEnv left right) (first second : List Goal) :
    Option.Rel ExtEnv
      (arguments sig keys δ Γ out σ left first k)
      (arguments sig keys δ Γ out σ right second m) := by
  rw [arguments_eq first, arguments_eq second]
  have table := instantiate_mono (σ := σ) (catalog ok) (methodFrame_mono sig keys tag)
    le out.requires
  exact supply_mono table (install_mono _ ext) _ _

abbrev Inputs (sig : Signature Key α) (keys : List Key) (tag : Leaf → Base)
    (δ : Decls n Key (Data Leaf)) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α)
    (args : Actual δ (layouts sig keys Γ) out) :=
  RecursiveExecution.EnvRel ((DictionaryParameters.liftProtocol (protocol tag sig)).eval
    (assign δ σ σ.nominal))
    (DictionaryParameters.context out.requires (extendCtx (slots sig keys) ctx))
    (assign δ σ σ.nominal) args

theorem arguments_valid (valid : ValidDecls δ)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (protocol tag sig) Γ ctx σ env) (extra : List Goal) (k : Nat) :
    ∃ args, arguments sig keys δ Γ out σ env extra k = some args ∧
      Inputs sig keys tag δ Γ ctx out σ args := by
  rw [arguments_eq extra]
  have all := DictionaryParameters.linkedUsing δ σ (protocol tag sig)
    (methodFrame sig keys tag) (catalog ok) valid typed.1 k
  have installed := install_valid tag sig σ.outer (slots sig keys)
    (assign δ σ σ.nominal ∘ Sum.inr) rfl inputs
  exact supply_valid δ σ (protocol tag sig) (instantiate δ σ out.requires out.methods k)
    σ.nominal installed out.requires (fun q h => (all _ (.root q h)).1)

/-- The program loaded with its hidden and explicit inputs. The two
indices independently bound the providers and the consumer. -/
structure Linked (sig : Signature Key α) (keys : List Key) (tag : Leaf → Base)
    (δ : Decls n Key (Data Leaf)) (Γ : List Layout) (ctx : Ctx n Key (Nat ⊕ α))
    (out : Artifact δ (layouts sig keys Γ) α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (envs : Nat → Registers n Key Leaf Γ)
    (frames : Nat → Nat → Actual δ (layouts sig keys Γ) out) : Prop where
  linked : ∀ i j extra, arguments sig keys δ Γ out σ (envs i) extra j = some (frames i j)
  inputs : ∀ i j, Inputs sig keys tag δ Γ ctx out σ (frames i j)
  extendsAt : ∀ ⦃i a j b⦄, i ≤ a → j ≤ b → ExtEnv (frames i j) (frames a b)
  executed : ∀ i j extra, shared sig keys δ Γ out σ (envs i) extra j =
    some (RecursiveExecution.run j (frames i j) out.client.code)
  good : ∀ i j, Good ((protocol tag sig).eval σ.outer) (s := out.client.layout.shape) c
    (RecursiveExecution.run j (frames i j) out.client.code)

theorem Linked.run_mono {envs frames}
    (link : Linked sig keys tag δ Γ ctx out σ c envs frames)
    {i a j b : Nat} (producer : i ≤ a) (consumer : j ≤ b) :
    Extends (ExtVal out.client.layout.shape)
      (RecursiveExecution.run j (frames i j) out.client.code)
      (RecursiveExecution.run b (frames a b) out.client.code) :=
  RecursiveExecution.run_mono out.client.code consumer (link.extendsAt producer consumer)

/-- Freeze all prior programs at a chosen bound and vary the client alone. -/
theorem Providers.frozen (sources : Providers δ sig tag Γ ctx) (valid : ValidDecls δ)
    (typed : sources.Typed σ) (extra : List Goal) (k : Nat) :
    ∃ inputs, sources.load σ extra k = some inputs ∧
      EnvRel δ (protocol tag sig) Γ ctx σ inputs ∧ ExtEnv inputs inputs := by
  obtain ⟨envs,h⟩ := sources.generate valid typed
  exact ⟨envs k,h.loaded extra k,h.inputs k,h.extendsAt (Nat.le_refl k)⟩

/-- A complete link, including all dictionary arguments, for every
pair of unfolding bounds. The inputs are generated from the providers.
No successful execution or monotonicity hypothesis is required. -/
theorem Providers.connect (sources : Providers δ sig tag Γ ctx)
    (valid : ValidDecls δ) (typed : sources.Typed σ)
    (ok : compile sig keys tag δ Γ ctx src = some out)
    (client : Instance δ (scheme δ (layouts sig keys Γ) out) σ c) :
    ∃ envs frames, sources.Provides σ envs ∧ Linked sig keys tag δ Γ ctx out σ c envs frames := by
  obtain ⟨envs,generated⟩ := sources.generate valid typed
  obtain ⟨f,loaded⟩ := Providers.total
    (fun p : Nat × Nat => arguments sig keys δ Γ out σ (envs p.1) [] p.2) (fun p => by
      obtain ⟨args,h,_⟩ := arguments_valid valid ok client (generated.inputs p.1) [] p.2
      exact ⟨args,h⟩)
  let frames (i j : Nat) := f (i,j)
  have linked (i j : Nat) (extra : List Goal) :
      arguments sig keys δ Γ out σ (envs i) extra j = some (frames i j) :=
    (arguments_eq extra j).trans (loaded (i,j))
  have executed (i j : Nat) (extra : List Goal) :
      shared sig keys δ Γ out σ (envs i) extra j =
        some (RecursiveExecution.run j (frames i j) out.client.code) := by
    change (arguments sig keys δ Γ out σ (envs i) extra j).bind
      (fun args => some (RecursiveExecution.run j args out.client.code)) = _
    rw [linked]
    rfl
  refine ⟨envs,frames,generated,linked,?_,?_,executed,?_⟩
  · intro i j
    obtain ⟨args,h,inputs⟩ := arguments_valid valid ok client (generated.inputs i) [] j
    cases Option.some.inj (h.symm.trans (linked i j []))
    exact inputs
  · intro i a j b producer consumer
    have more := arguments_mono (σ := σ) ok consumer (generated.extendsAt producer) [] []
    rw [linked,linked,Option.rel_some_some] at more
    exact @more
  · intro i j
    obtain ⟨v,ran,good⟩ := execute_good valid ok client (generated.inputs i) j
    have real := executed i j []
    rw [shared_eq,ran] at real
    cases Option.some.inj real
    exact good

end QualifiedExecution.ProductPackets
end Yulang.UnifiedInference
