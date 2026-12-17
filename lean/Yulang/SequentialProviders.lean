import Yulang.SequentialLink

/-!
# Sequential programs supplied as inputs to other programs

A provider in dependency order is run with the very same jobs for all
earlier slots. Its finite approximants may be different at every depth.
The final job has no unfolding bound, even when one provider returns a
closure that another one passes to a third program.

Only a foreign first-order input can contain an unexplained cut. Such
cuts are excluded on protocol-admissible histories. No such condition
is needed for a provider built from a checked program.
-/
namespace Yulang.UnifiedInference.SequentialExecution.Feeding

open OperationalTyping (Shape Env Var)
open FieldInference (Layout shapes)
open DictionaryParameters (Assignment Decls ValidDecls assign)
open QualifiedExecution (Artifact Source scheme)
open QualifiedExecution.ProductPackets
open RecursiveExecution (FirstOrder DataOnly Ctx Permitted Replay)
open InfiniteOperationalCorrespondence (CoreComp CoreType)
open PartialEvaluation (Member Val Good Result stop)
open OperationPackets (Interface)
open TypedRun (Tracks Related Executes)
open Linked (Jobs Adequate)

variable {n : Nat} {Key Leaf Atom α : Type} {Γ : List Layout} {s : Shape}

def dataValue : (s : Shape) → FirstOrder s → Val n Key Atom s → Object n Key Atom s
  | .atom, _, v => .atom v
  | .pair a b, h, v => .pair (dataValue a h.1 v.1) (dataValue b h.2 v.2)
  | .arrow .., h, _ => False.elim h

variable [DecidableEq Key]

theorem data_read (h : FirstOrder s) (v : Val n Key Atom s) (k : Nat) :
    read k (dataValue s h v) = v := by
  induction s with
  | atom => rfl
  | pair _ _ a b => exact Prod.ext (a h.1 v.1) (b h.2 v.2)
  | arrow => exact False.elim h

theorem data_related {api : Interface n Key Atom} {ty : CoreType n Key}
    (h : FirstOrder s) {v : Val n Key Atom s} (ok : Member api ty s v) (k : Nat) :
    Related k api ty s (dataValue s h v) v := by
  induction ty generalizing s
  all_goals cases s
  all_goals try exact TypedRun.atom_iff.mpr ⟨rfl, PartialEvaluation.atom_iff.mp ok⟩
  all_goals try exact False.elim h
  all_goals try exact False.elim ok
  case top.pair =>
    change TypedRun.Same _ _
    unfold TypedRun.Same
    rw [data_read]
  case union.pair a b _ _ => exact Or.imp (a h) (b h) ok
  case inter.pair a b _ _ => exact ⟨a h ok.1, b h ok.2⟩
  case pair.pair a b _ _ => exact ⟨a h.1 ok.1, b h.2 ok.2⟩

def NoForeignCut (api : Interface n Key Atom) (t : Result n Key Atom s) :=
  ∀ log, Permitted api log → ¬ Replay t log stop

/-- The first clause is a parameter, only reached for invalid responses
under NoForeignCut. It has no effect on typed observations. -/
def restore (h : FirstOrder s) (invalid : Job n Key Atom s) :
    Result n Key Atom s → Job n Key Atom s
  | .pure none => invalid
  | .pure (some v) => .value (dataValue s h v)
  | .request m d f => .ask m d (fun z => restore h invalid (f z))

theorem restores {api : Interface n Key Atom} {c : CoreComp n Key} {t : Result n Key Atom s}
    (h : FirstOrder s) (invalid : Job n Key Atom s)
    (ok : Good api c t) (real : NoForeignCut api t) (k : Nat) :
    Executes k api c (restore h invalid t) t := by
  induction t with
  | pure v =>
    cases v with
    | none => exact False.elim (real [] (by simp [Permitted]) .done)
    | some v => exact .returned (data_related h ok k)
  | request m d f ih =>
    rw [restore]
    refine .request .here rfl ok.1 ok.2.1 fun z hz =>
      ih z (ok.2.2 z hz) (fun log allowed seen => ?_)
    apply real (⟨m,d,z⟩ :: log) _ (.step (e := ⟨m,d,z⟩) (cont := f) seen)
    intro e mem
    cases List.mem_cons.mp mem with
    | inl eq => exact eq ▸ hz
    | inr later => exact allowed e later

def invalidData : (s : Shape) → FirstOrder s → Object n Key (Data Leaf) s
  | .atom, _ => .atom .empty
  | .pair a b, h => .pair (invalidData a h.1) (invalidData b h.2)
  | .arrow .., h => False.elim h

theorem dataSlot (first : DataOnly Γ) (i : Var (shapes Γ) s) : FirstOrder s := by
  have find {xs : List Shape} {a : Shape} (v : Var xs a) : a ∈ xs := by
    induction v with
    | here => exact .head _
    | there _ ih => exact .tail _ ih
  obtain ⟨l,m,eq⟩ := List.mem_map.mp (find i)
  exact eq ▸ first l m

def supplyData (first : DataOnly Γ) (inputs : Registers n Key Leaf Γ) :
    Jobs n Key (Data Leaf) Γ :=
  ⟨fun i => restore (dataSlot first i) (.value (invalidData _ (dataSlot first i))) (inputs i)⟩

variable {sig : QualifiedExecution.ProductPackets.Signature Key α} {keys : List Key}
  {tag : Leaf → Inference.Base} {δ : Decls n Key (Data Leaf)} {ctx : Ctx n Key (Nat ⊕ α)}
  {src : Source n Key (Data Leaf)} {out : Artifact δ (layouts sig keys Γ) α}
  {σ : Assignment n Key α} {c : CoreComp n Key}

def NoImports {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} :
    Providers δ sig tag Γ ctx → Prop
  | .empty => True
  | .data .. => False
  | .bind prev .. => NoImports prev

def Origin (σ : Assignment n Key α) {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} :
    Providers δ sig tag Γ ctx → Prop
  | .empty => True
  | .data inputs _ => ∀ {s} i, NoForeignCut ((protocol tag sig).eval σ.outer) (s := s) (inputs i)
  | .bind prev .. => Origin σ prev

def provision (bad : Packets.Fallback n Key Leaf α) (σ : Assignment n Key α)
    {Γ : List Layout} {ctx : Ctx n Key (Nat ⊕ α)} :
    Providers δ sig tag Γ ctx → Option (Jobs n Key (Data Leaf) Γ)
  | .empty => some Env.nil
  | .data inputs first => some (supplyData first inputs)
  | .bind (Γ := Γ) prev keys _ out _ _ => do
    let jobs ← provision bad σ prev
    let next ← Linked.run bad sig keys δ Γ out σ jobs
    return Env.cons next jobs

variable (sources : Providers δ sig tag Γ ctx)

theorem no_imports (only : NoImports sources) : Origin σ sources := by
  induction sources with
  | empty => trivial
  | data => exact False.elim only
  | bind _ _ _ _ _ _ ih => exact ih only

theorem realizes (bad : Packets.Fallback n Key Leaf α)
    (valid : ValidDecls δ) (typed : sources.Typed σ) (origin : Origin σ sources) :
    ∃ js, provision bad σ sources = some js ∧
      ∀ k vals, sources.load σ [] k = some vals →
        Packets.Inputs tag sig σ.outer (Γ := Γ) k ctx (assign δ σ σ.nominal ∘ Sum.inr)
          js.get vals := by
  induction sources with
  | empty =>
    refine ⟨_, rfl, fun k vals loaded => ?_⟩
    cases Option.some.inj loaded
    exact ⟨[], RecursiveEffects.EnvRel.nil _ _ _ _, fun i => nomatch i⟩
  | data inputs first =>
    refine ⟨supplyData first inputs, rfl, fun k vals loaded => ?_⟩
    cases Option.some.inj loaded
    obtain ⟨bs, matched, supplied⟩ := typed
    exact ⟨bs, matched, fun i t lookup =>
      restores (dataSlot first i) _ (supplied i t lookup) (origin i) k⟩
  | bind prev names body artifact ok slot ih =>
    obtain ⟨js, previous, holds⟩ := ih typed.1 origin
    obtain ⟨args, supplied, inputs⟩ := prev.load_valid valid typed.1 [] 0
    obtain ⟨_,cert⟩ := (Assurance.sound valid ok typed.2 inputs).core
    obtain ⟨j, _, found, _, _⟩ := Linked.client bad cert ok (holds 0 _ supplied)
    refine ⟨Env.cons j js, ?_, fun k vals loaded => ?_⟩
    · simp [provision, previous, found]
    obtain ⟨older, prior, _⟩ := prev.load_valid valid typed.1 [] k
    obtain ⟨x, v, actual, ran, eval⟩ := Linked.client bad cert ok (holds k _ prior)
    cases Option.some.inj (actual.symm.trans found)
    simp only [Providers.load, prior, shared_eq, Option.bind_eq_bind,
      Option.bind_some, ran] at loaded
    cases Option.some.inj loaded
    obtain ⟨_, related, earlier⟩ := holds k _ prior
    exact ⟨_, related.mono slot, earlier.mono _ eval⟩

variable {cut : Nat} {sc : QualifiedExecution.Scheme n Key α}

/-- The very same linked run as in Assurance.linked on its diagonal.
Each input and the client have one real job across all approximants.
Provider and consumer bounds are not free steps of that machine. -/
def MachineLink (src : Source n Key (Data Leaf)) (σ : Assignment n Key α) (out : Artifact δ (layouts sig keys Γ) α)
    (c : CoreComp n Key) :=
  ∃ envs frames, sources.Provides σ envs ∧
    QualifiedExecution.ProductPackets.Linked sig keys tag δ Γ ctx out σ c envs frames ∧
    (∀ i, Assurance.SafePrefix δ sig keys tag Γ ctx src out σ (envs i) c) ∧
    Linked.Methods δ sig keys tag (Γ := Γ) out σ ∧
    ∀ bad, ∃ js j, provision bad σ sources = some js ∧
      Linked.run bad sig keys δ Γ out σ js = some j ∧
      Adequate ((protocol tag sig).eval σ.outer) c j
        (fun k => RecursiveExecution.run k (frames k k) out.client.code)

theorem connect (valid : ValidDecls δ) (typed : sources.Typed σ)
    (ok : Assurance.build δ sig keys tag cut Γ ctx src = some (out,sc))
    (caller : QualifiedExecution.Instance δ sc σ c) (origin : Origin σ sources) :
    MachineLink sources src σ out c := by
  obtain ⟨envs, frames, supplied, linked, safe, _⟩ :=
    Assurance.linked sources valid typed ok caller
  obtain ⟨_, cert⟩ := (safe 0).core
  refine ⟨envs, frames, supplied, linked, safe, Linked.methods cert, fun bad => ?_⟩
  rw [Assurance.algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨js, wired, inputs⟩ := realizes sources bad valid typed origin
  obtain ⟨j, hit, each⟩ := Linked.execute_all (vals := envs) bad cert checked
    (fun k => inputs k _ (supplied.loaded [] k))
  refine ⟨js, j, wired, hit, fun k => ?_⟩
  obtain ⟨t, same, tracks⟩ := each k
  cases Option.some.inj ((same []).symm.trans (linked.executed k k []))
  exact tracks

/-- With a chain of checked programs from an empty base, neither an
environment relation on compiled jobs nor absence of cuts is assumed.
Slots of higher-order shape and nonterminating providers are allowed. -/
theorem programs (only : NoImports sources) (valid : ValidDecls δ) (typed : sources.Typed σ)
    (ok : Assurance.build δ sig keys tag cut Γ ctx src = some (out,sc))
    (caller : QualifiedExecution.Instance δ sc σ c) :
    MachineLink sources src σ out c :=
  connect sources valid typed ok caller (no_imports sources only)

/-- For ordinary data slots there is no need to supply a machine
implementation of a potentially arbitrary higher-order host. Their
actual requests and replies directly define the input jobs. -/
theorem first_order {vals : Registers n Key Leaf Γ} (first : DataOnly Γ)
    (real : ∀ {s} i, NoForeignCut ((protocol tag sig).eval σ.outer) (s := s) (vals i))
    (valid : ValidDecls δ) (ok : Assurance.build δ sig keys tag cut Γ ctx src = some (out,sc))
    (typed : QualifiedExecution.Instance δ sc σ c)
    (inputs : QualifiedExecution.EnvRel δ (protocol tag sig) Γ ctx σ vals) :
    Assurance.SafePrefix δ sig keys tag Γ ctx src out σ vals c ∧
    Linked.Methods δ sig keys tag (Γ := Γ) out σ ∧
    ∃ seq, Assurance.Observations δ sig keys tag Γ out σ vals c seq ∧
      (∀ d, RecursiveExecution.Limit.Safe ((protocol tag sig).eval σ.outer) c d seq) ∧
      ∀ bad, ∃ j, Linked.run bad sig keys δ Γ out σ (supplyData first vals) = some j ∧
        Adequate ((protocol tag sig).eval σ.outer) c j seq := by
  have member := (Assurance.instance_iff ok).mp typed
  rw [Assurance.algorithm] at ok
  obtain ⟨_, checked, eq⟩ := Option.map_eq_some_iff.mp ok
  cases eq
  obtain ⟨safe, methods, seq, obs, links⟩ := Linked.sound valid checked member inputs
  refine ⟨safe, methods, seq, obs, (obs.limits (first.ext vals)).safe,
    links (supplyData first vals) (fun k => ?_)⟩
  obtain ⟨bs, matched, supplied⟩ := inputs
  exact ⟨bs, matched, fun i t lookup =>
    restores (dataSlot first i) _ (supplied i t lookup) (real i) k⟩

end Yulang.UnifiedInference.SequentialExecution.Feeding
