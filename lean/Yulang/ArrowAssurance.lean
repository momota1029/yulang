import Yulang.ArrowHelpers
import Yulang.ArrowShared

/-!
§6 for a resolved recursive client, its dictionary library and the
source of the helpers captured by that library. Start with `sound`.
Compilation and execution use the position between any two lists of
sibling clients. No typing of those siblings or supplied method or
helper values is required.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Assurance

open DictionaryParameters (Decls Assignment Slots assign Reachable Resolved)
open OperationPackets (Protocol Interface)
open InfiniteOperationalCorrespondence (CoreComp Model rowView)
open QualifiedJudgment (Bindings Agrees)
open QualifiedExecution (Scheme)
open RecursiveExecution (Ctx)
open Session (Client Call)
open Link (Jobs Inputs Outer)

variable {n : Nat} {Key Atom α : Type}

structure Source (n : Nat) (Key Atom α : Type) where
  outer : List (Capture.Slot n Key α)
  indices : List Nat
  helpers : Helpers.Programs n Key Atom
  methods : Link.Bodies n Key Atom
  requires : List Roles.Goal
  body : Program n Key Atom

variable (δ : Decls n Key Atom) (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (src : Source n Key Atom α)

def query : Client n Key Atom α :=
  ⟨Capture.context src.outer,src.requires,src.body⟩

def captured (env : Jobs n Key Atom) : Jobs n Key Atom :=
  Helpers.install src.helpers (Capture.jobs env src.indices)

/-- No generated formulas or jobs occur in the source judgment. -/
def Typing (σ : Assignment n Key α) (api : Interface n Key Atom)
    (bs : Bindings n Key) (c : CoreComp n Key) :=
  ∃ inherited final,
    Capture.Picks src.outer src.indices inherited ∧
    Helpers.Derives M api src.helpers (Capture.bindings bs src.indices) final ∧
    Catalog.Typing δ σ M api (fun _ => final) bs ((query src).code src.methods) c

def support (plan : Helpers.Plan n Key α) : Ctx n Key (Nat ⊕ α) :=
  plan.scope.rename Sum.inr

/-- Helper obligations belong to the public client result, even when
the set of requested dictionaries is empty. -/
def require (plan : Helpers.Plan n Key α) (s : Scheme n Key α) : Scheme n Key α :=
  { s with result := .and (plan.required.rename (fun i => some (.inr (.inr i)))) s.result }

variable [DecidableEq Key]

def prepare : Option (Helpers.Plan n Key α) :=
  (Capture.select src.outer src.indices).map (Helpers.generate M p src.helpers)

def reference : Option (Scheme n Key α) := do
  let plan ← prepare M p src
  let raw ← Session.reference δ M p (support plan) src.methods (query src)
  return require plan raw

/-- Infer the full batch and read the position of this source. -/
def compile (cut : Nat) (before after : List (Client n Key Atom α)) :
    Option (Scheme n Key α) := do
  let plan ← prepare M p src
  let qs := before ++ (query src :: after)
  let results := Session.batch δ M p (support plan) src.methods cut qs
  let published ← results.2[before.length]?.join
  return require plan published

def run (σ : Assignment n Key α) (env : Jobs n Key Atom)
    (before after : List (Call n Key Atom α)) : Option (Job n Key Atom) :=
  let calls := before ++ (⟨query src,env⟩ :: after)
  (Session.run δ σ src.methods (captured src env) calls)[before.length]?.join

omit [DecidableEq Key] in
theorem run_eq (σ : Assignment n Key α) (env : Jobs n Key Atom)
    (before after : List (Call n Key Atom α)) :
    run δ src σ env before after =
      Link.start δ σ ((query src).code src.methods) (captured src env) env := by
  simp [run,Session.run_eq]

theorem compile_eq (cut : Nat) (before after : List (Client n Key Atom α)) :
    compile δ M p src cut before after =
      (prepare M p src).bind fun plan =>
        (Catalog.infer cut δ M p (support plan) (query src).ctx
          ((query src).code src.methods)).map (require plan) := by
  simp [compile,Session.batch_exact,Option.map_eq_bind,Function.comp_def]

variable {δ M p src} {σ : Assignment n Key α} {c : CoreComp n Key}
    {bs : Bindings n Key} {plan : Helpers.Plan n Key α}

omit [DecidableEq Key] in
private theorem require_iff (s : Scheme n Key α) :
    QualifiedExecution.Instance δ (require plan s) σ c ↔
      plan.required.Holds (Model n Key) (rowView n Key) σ.outer ∧
        QualifiedExecution.Instance δ s σ c := by
  unfold QualifiedExecution.Instance require Instance
  dsimp only
  rw [RecursiveEffects.Formula.Holds, RecursiveEffects.Formula.holds_rename]
  exact and_left_comm

def Admits (δ : Decls n Key Atom) (σ : Assignment n Key α)
    (answer : Option (Scheme n Key α)) (c : CoreComp n Key) :=
  ∃ s, answer = some s ∧ QualifiedExecution.Instance δ s σ c

/-- Rejection and the complete set of solutions, with no validity
assumptions, no runtime, and no dependence on the sibling clients. -/
theorem equivalent (δ : Decls n Key Atom) (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (src : Source n Key Atom α) (cut : Nat) (before after : List (Client n Key Atom α)) :
    let fast := compile δ M p src cut before after
    let slow := reference δ M p src
    (fast = none ↔ slow = none) ∧
    ∀ (τ : Assignment n Key α) (d : CoreComp n Key), Admits δ τ fast d ↔ Admits δ τ slow d := by
  rw [compile_eq,reference]
  cases prepare M p src with
  | none => simp
  | some plan =>
    have eq := Session.reference_eq δ M p (support plan) src.methods cut (query src)
    rw [Session.use, Session.prepared_exact] at eq
    simp only [Option.bind_eq_bind,Option.bind_some,eq]
    cases Session.reference δ M p (support plan) src.methods (query src) <;>
      simp [Admits,require_iff,QualifiedSession.instance_iff]

private theorem scope_agrees {ctx : Ctx n Key α} {final : Bindings n Key}
    (related : Agrees δ σ p σ.nominal (query src).ctx bs)
    (picks : Capture.Picks src.outer src.indices ctx)
    (derives : Helpers.Derives M (p.eval σ.outer) src.helpers
      (Capture.bindings bs src.indices) final) (θ : Roles.Subst) :
    Agrees δ σ p θ (support (Helpers.generate M p src.helpers ctx)) final :=
  (derives.related (picks.related related)).rename Sum.inr _ rfl

/-- Complete static correspondence at every compatible interpretation
of the outer context. Missing declarations, invalid projections and
untypable unused helpers are included in the reverse implication. -/
theorem compile_iff (cut : Nat) (before after : List (Client n Key Atom α))
    (valid : DictionaryParameters.ValidDecls δ)
    (related : Agrees δ σ p σ.nominal (query src).ctx bs) :
    Admits δ σ (compile δ M p src cut before after) c ↔
      Typing δ M src σ (p.eval σ.outer) bs c := by
  rw [compile_eq,prepare]
  constructor
  · rintro ⟨_,ok,typed⟩
    obtain ⟨plan,present,ok⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨ctx,selected,rfl⟩ := Option.map_eq_some_iff.mp present
    obtain ⟨_,inferred,rfl⟩ := Option.map_eq_some_iff.mp ok
    have picks := Capture.select_iff.mp selected
    obtain ⟨required,body⟩ := (require_iff _).mp typed
    obtain ⟨final,derives⟩ := (Helpers.generate_iff (picks.related related)).mp required
    refine ⟨ctx,final,picks,derives,?_⟩
    exact (Catalog.infer_iff cut valid (scope_agrees related picks derives) related).mp
      ⟨_,inferred,body⟩
  · rintro ⟨ctx,final,picks,derives,typing⟩
    have required := (Helpers.generate_iff (picks.related related)).mpr
      (show ∃ b, Helpers.Derives M (p.eval σ.outer) src.helpers
        (Capture.bindings bs src.indices) b from ⟨final,derives⟩)
    obtain ⟨s,ok,typed⟩ :=
      (Catalog.infer_iff cut valid (scope_agrees related picks derives) related).mpr typing
    exact ⟨_,by simp [Capture.select_iff.mpr picks,ok],(require_iff s).mpr ⟨required,typed⟩⟩

/-- The ordered list used to build the shared execution table. -/
def calls (src : Source n Key Atom α) (env : Jobs n Key Atom)
    (before after : List (Call n Key Atom α)) :=
  before ++ (⟨query src,env⟩ :: after)

/-- The source derivation constructs its own helper jobs. No symbolic
context agreement is required once a derivation is available. -/
theorem Typing.execute {env : Jobs n Key Atom}
    (typing : Typing δ M src σ (p.eval σ.outer) bs c)
    (given : Inputs M (p.eval σ.outer) bs env) :
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
      Link.Ready δ σ M (p.eval σ.outer)
        (Link.table δ σ src.methods (captured src env) src.requires) g) ∧
    Link.Runs M (p.eval σ.outer) c
      (Link.start δ σ ((query src).code src.methods) (captured src env) env) := by
  obtain ⟨_,_,_,derives,body⟩ := typing
  have provided := derives.inputs (Capture.inputs given src.indices)
  obtain ⟨ready,client⟩ := body.execution (fun _ => provided)
  exact ⟨fun g reach => ⟨(body.methods g reach).1,ready g reach⟩,client env given⟩

/-- The source and assignment determine a single starting job. On
each response path, every result instance is retained simultaneously. -/
structure Guarantee (δ : Decls n Key Atom) (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (src : Source n Key Atom α) (before after : List (Call n Key Atom α))
    (published : Scheme n Key α) (σ : Assignment n Key α) (c : CoreComp n Key)
    (env : Jobs n Key Atom) : Prop where
  validSource : ∃ bs, Agrees δ σ p σ.nominal (query src).ctx bs ∧
    Inputs M (p.eval σ.outer) bs env ∧ Typing δ M src σ (p.eval σ.outer) bs c
  uncompressed : ∀ τ d, QualifiedExecution.Instance δ published τ d ↔
    Admits δ τ (reference δ M p src) d
  exact : ∀ τ d bindings, Agrees δ τ p τ.nominal (query src).ctx bindings →
    (QualifiedExecution.Instance δ published τ d ↔
      Typing δ M src τ (p.eval τ.outer) bindings d)
  methods : ∀ g, Reachable δ σ src.requires g →
    Resolved δ σ g ∧
    Link.Ready δ σ M (p.eval σ.outer)
      (Session.joint δ σ src.methods (captured src env) (calls src env before after)) g
  safe : ∃ start,
    run δ src σ env before after = some start ∧
    Link.start δ σ ((query src).code src.methods) (captured src env) env = some start ∧
    ∀ last, Walk M (p.eval σ.outer) start last →
      Typed M (p.eval σ.outer) c last ∧
      ∀ d, QualifiedExecution.Instance δ published σ d → Typed M (p.eval σ.outer) d last

/-- The four §6 premises. `Outer` ranges only over the client's own
bindings. Projection, the recursive helpers and the dictionary entries
are consequences. The source occupies index `before.length` in both
batches. -/
theorem sound {cut : Nat} {before after : List (Call n Key Atom α)}
    {published : Scheme n Key α} {env : Jobs n Key Atom}
    (valid : DictionaryParameters.ValidDecls δ)
    (ok : compile δ M p src cut (before.map Call.query) (after.map Call.query) = some published)
    (typed : QualifiedExecution.Instance δ published σ c)
    (outer : Outer δ σ M p σ.nominal (query src).ctx env) :
    Guarantee δ M p src before after published σ c env := by
  have all τ d bindings (related : Agrees δ τ p τ.nominal (query src).ctx bindings) :
      QualifiedExecution.Instance δ published τ d ↔
        Typing δ M src τ (p.eval τ.outer) bindings d := by
    rw [← compile_iff cut (before.map Call.query) (after.map Call.query) valid related]
    simp [Admits,ok]
  obtain ⟨bs,related,inputs⟩ := outer
  have source := (all σ c bs related).mp typed
  obtain ⟨methods,start,linked,paths⟩ := source.execute inputs
  refine ⟨⟨bs,related,inputs,source⟩,?_,all,?_,start,?_,linked,?_⟩
  · intro τ d
    have same := (equivalent δ M p src cut (before.map Call.query) (after.map Call.query)).2 τ d
    simpa [Admits,ok] using same
  · intro g reach
    have member : (⟨query src,env⟩ : Call n Key Atom α) ∈ calls src env before after :=
      List.mem_append_right _ (.head _)
    obtain ⟨solved,ready⟩ := methods g reach
    refine ⟨solved,?_⟩
    unfold Link.Ready
    rw [Session.entry_eq δ σ _ _ member reach]
    exact ready
  · rw [run_eq,linked]
  · intro last path
    refine ⟨paths last path,?_⟩
    intro d instanceAt
    obtain ⟨other,same,good⟩ := (((all σ d bs related).mp instanceAt).execute inputs).2
    cases Option.some.inj (same.symm.trans linked)
    exact good last path

end Yulang.UnifiedInference.ArrowPackets.Assurance
