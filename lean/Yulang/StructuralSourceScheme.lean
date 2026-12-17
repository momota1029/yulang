import Yulang.StructuralSourceRead

/-!
A resolved client whose final expression generates its own graph. The
methods and the helpers they capture can be arbitrary recursive programs
of the higher-order machine. The client reads the dictionaries followed
by its monomorphic outer slots. See `instances` and `execute`.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source

open Call (Op)
open ArrowPackets
open ArrowPackets.Assurance (query compile Admits Typing Guarantee)
open DictionaryParameters (Decls Assignment ValidDecls Reachable Resolved assign methodType scope premises)
open QualifiedJudgment (Agrees arguments)
open InfiniteOperationalCorrespondence (Model rowView)
open OperationPackets (Protocol)
open RecursiveExecution (pureType)

variable {Atom α : Type} {n : Nat}

/-- Shared variables can be projected by helpers. Client-private slot
types can also mention the current nominal substitution. -/
abbrev Slot (α : Type) := α ⊕ Inference.CompTerm (Nat ⊕ α)

def formal : Slot α → Capture.Slot n Op α
  | .inl a => .inl (.mono (.var a))
  | .inr t => .inr (.mono t)

structure Context (n : Nat) (Atom α : Type) where
  outer : List (Slot α)
  indices : List Nat
  helpers : Helpers.Programs n Op Atom
  methods : Link.Bodies n Op Atom
  requires : List Roles.Goal

variable (δ : Decls n Op Atom) (σ : Assignment n Op α)
    (M : Machine n Op Atom) (p : Protocol Op Atom α)
    (f : Context n Atom α) (e : Expr Atom)

def resolvedClient (body : Program n Op Atom) : ArrowPackets.Assurance.Source n Op Atom α where
  outer := f.outer.map formal
  indices := f.indices
  helpers := f.helpers
  methods := f.methods
  requires := f.requires
  body := body

def client := resolvedClient f (.finish e.term)

def inspect (label : Atom → Inference.Base) : Program n Op Atom → Option (Net × Nat)
  | .finish t => (extract t).map (generate label)
  | .group .. => none

def instantiate : Slot α → Computation n
  | .inl a => σ.outer a
  | .inr t => t.eval (Model n Op) (assign δ σ σ.nominal ∘ Sum.inr)

def lexical := f.outer.map (instantiate δ σ)

def contextTypes : List (Computation n) :=
  f.requires.map (fun q => pureType (methodType δ σ (q.subst σ.nominal))) ++ lexical δ σ f

private theorem related (xs : List (Slot α)) :
    Agrees δ σ p σ.nominal (Capture.context (xs.map formal))
      (bindings (xs.map (instantiate δ σ))) := by
  induction xs with
  | nil => exact RecursiveEffects.EnvRel.nil _ _ _ _
  | cons head _ ih =>
    cases head with
    | inl a => exact ih.mono (.var (.inr a))
    | inr t => exact ih.mono t

private theorem slots_eq :
    arguments δ σ σ.nominal f.requires (bindings (lexical δ σ f)) =
      bindings (contextTypes δ σ f) := by
  simp [arguments,contextTypes,bindings,Function.comp_def]

/-- Obligations of the surrounding library, independent of the client's
expression, its graph, its solution and the execution environment. -/
def Library : Prop :=
  (∀ i ∈ δ.library.cores, ∃ body, f.methods i = some body) ∧
  ∃ inherited final,
    Capture.Picks (f.outer.map (formal (n := n))) f.indices inherited ∧
    Helpers.Derives M (p.eval σ.outer) f.helpers
      (Capture.bindings (bindings (lexical δ σ f)) f.indices) final ∧
    ∀ g, Reachable δ σ f.requires g → Resolved δ σ g ∧
      ∀ i ∈ (scope δ σ).cores, Roles.Matches i g →
        ∃ body, f.methods i = some body ∧
          Checks M (p.eval σ.outer) (arguments δ σ (premises i g) i.constraints final) body
            (pureType (methodType δ σ g))

theorem no_methods (hs : f.indices = []) (hh : f.helpers = []) (hr : f.requires = []) :
    Library δ σ M p f ↔ ∀ i ∈ δ.library.cores, ∃ body, f.methods i = some body := by
  refine ⟨And.left,fun all => ⟨all,?_⟩⟩
  rw [hs,hh,hr]
  refine ⟨[],_,.nil,.nil,?_⟩
  intro g reach
  exfalso
  induction reach with
  | root _ mem => contradiction
  | child _ _ ih => exact ih

private theorem separate (c : Computation n) :
    Typing δ M (client f e) σ (p.eval σ.outer) (bindings (lexical δ σ f)) c ↔
      Library δ σ M p f ∧
      OperationPackets.Typing (p.eval σ.outer) (bindings (contextTypes δ σ f))
        (e.term.erase M.tag) c := by
  rw [← slots_eq]
  constructor
  · rintro ⟨inherited,final,picks,helpers,lib,methods,typed⟩
    refine ⟨⟨lib,inherited,final,picks,helpers,methods⟩,?_⟩
    cases typed with | finish term => exact term
  · rintro ⟨⟨lib,inherited,final,picks,helpers,methods⟩,term⟩
    exact ⟨inherited,final,picks,helpers,lib,methods,.finish term⟩

variable (cut : Nat) (before after : List (Session.Client n Op Atom α))

/-- The public solution set, including rejection. Neither graph is an
input. Every compatible outer assignment and every candidate result
can be tested independently of any runtime values or sibling clients. -/
theorem instances (decls : ValidDecls δ) (c : Computation n) :
    let (g,i) := generate M.tag e
    let api := p.eval σ.outer
    let Γ := contextTypes δ σ f
    Admits δ σ (compile δ M p (client f e) cut before after) c ↔
      Library δ σ M p f ∧ Ready api Γ g ∧ Below (least api Γ g i) c := by
  dsimp only
  obtain ⟨ok,root⟩ := generate_ok M.tag e
  have agree : Agrees δ σ p σ.nominal (query (client f e)).ctx (bindings (lexical δ σ f)) :=
    related δ σ p f.outer
  rw [ArrowPackets.Assurance.compile_iff cut before after decls agree,separate,
    At.typing M _ _ root,least_iff _ _ ok root.lt]
  have check := ready_iff (p.eval σ.outer) (contextTypes δ σ f) M.tag e
  dsimp only at check
  rw [check]

/-- The equivalent entry point for existing machine programs. A
successful inspection checks only the syntax of the client and builds
the graph. No type, equality of types or instance is given to it. -/
theorem inspected (decls : ValidDecls δ) (body : Program n Op Atom)
    {g : Net} {i : Nat} (built : inspect M.tag body = some (g,i)) (c : Computation n) :
    let api := p.eval σ.outer
    let Γ := contextTypes δ σ f
    Admits δ σ (compile δ M p (resolvedClient f body) cut before after) c ↔
      Library δ σ M p f ∧ Ready api Γ g ∧ Below (least api Γ g i) c := by
  cases body with
  | group => contradiction
  | finish t =>
    obtain ⟨x,found,same⟩ := Option.map_eq_some_iff.mp built
    rw [(extract_iff t x).mp found]
    have h := instances δ σ M p f x cut before after decls c
    rw [same] at h
    exact h

/-- Existence of an instance is equivalent to the library and input
obligations. If any candidate succeeds, both computed answers succeed. -/
theorem solvable (decls : ValidDecls δ) :
    let (g,i) := generate M.tag e
    let api := p.eval σ.outer
    let Γ := contextTypes δ σ f
    let instanceAt := Admits δ σ (compile δ M p (client f e) cut before after)
    ((∃ c, instanceAt c) ↔ Library δ σ M p f ∧ Ready api Γ g) ∧
    ((∃ c, instanceAt c) → instanceAt (least api Γ g i) ∧ instanceAt (projected api Γ g i)) := by
  dsimp only
  have equivalence := instances δ σ M p f e cut before after decls
  obtain ⟨ok,root⟩ := generate_ok M.tag e
  have answer := widened (p.eval σ.outer) (contextTypes δ σ f) ok root.lt
  constructor
  · constructor
    · rintro ⟨c,h⟩
      obtain ⟨lib,valid,_⟩ := (equivalence c).mp h
      exact ⟨lib,valid⟩
    · rintro ⟨lib,valid⟩
      exact ⟨_,(equivalence _).mpr ⟨lib,valid,answer⟩⟩
  · rintro ⟨c,h⟩
    obtain ⟨lib,valid,_⟩ := (equivalence c).mp h
    exact ⟨(equivalence _).mpr ⟨lib,valid,.refl _,fun _ h => h⟩,
      (equivalence _).mpr ⟨lib,valid,answer⟩⟩

/-- A projected result suffices to describe *every* public instance
exactly when its numeric alternatives add no new representation. This
criterion is tested against the least value, which can already contain
a tag through another branch, an outer variable or a protocol reply. -/
theorem all_instances (decls : ValidDecls δ) (lib : Library δ σ M p f)
    (inputs : Ready (p.eval σ.outer) (contextTypes δ σ f) (generate M.tag e).1) :
    let (g,i) := generate M.tag e
    let api := p.eval σ.outer
    let Γ := contextTypes δ σ f
    (∀ c, Admits δ σ (compile δ M p (client f e) cut before after) c ↔
      Below (projected api Γ g i) c) ↔
    ∀ b, (result g i).2.Has (tag b) →
      StructuralBase.Subtype InfiniteRowHygiene.Included (.base b) (exactValue api Γ g i) := by
  dsimp only
  obtain ⟨ok,root⟩ := generate_ok M.tag e
  rw [← widening_exact (p.eval σ.outer) (contextTypes δ σ f) ok root.lt]
  apply forall_congr'
  intro c
  have eq := instances δ σ M p f e cut before after decls c
  dsimp only at eq
  rw [eq,and_iff_right lib,and_iff_right inputs]
  exact iff_comm

variable (env : Link.Jobs n Op Atom)

/-- Only jobs actually named by the lexical context require evidence. -/
def Given : Prop := ∀ (j : Nat) c, (lexical δ σ f)[j]? = some c →
  Typed M (p.eval σ.outer) c (env[j]?.getD .stuck)

private theorem outer (given : Given δ σ M p f env) :
    Link.Outer δ σ M p σ.nominal (query (client f e)).ctx env := by
  refine ⟨_,related δ σ p f.outer,?_⟩
  intro k j b hit c typed
  rw [bindings,List.getElem?_map] at hit
  obtain ⟨d,mem,rfl⟩ := Option.map_eq_some_iff.mp hit
  cases typed with | mono sub => exact (given j d mem k).widen sub

/-- Use the generated structural read at the original position in the
batch. The exact answer remains a simultaneous instance through every
higher-order response, even when the projected type is strictly wider. -/
theorem execute (left right : List (Session.Call n Op Atom α))
    (decls : ValidDecls δ) (lib : Library δ σ M p f) (given : Given δ σ M p f env)
    (inputs : Ready (p.eval σ.outer) (contextTypes δ σ f) (generate M.tag e).1) :
    let (g,i) := generate M.tag e
    let api := p.eval σ.outer
    let Γ := contextTypes δ σ f
    let read := projected api Γ g i
    let args := params api Γ g
    (boundary g).At args (i,true) read.1 ∧
    (boundary g).project args [(i,true)] (i,true) = some read.1 ∧
    ∃ published,
      compile δ M p (client f e) cut (left.map Session.Call.query) (right.map Session.Call.query) =
        some published ∧
      Guarantee δ M p (client f e) left right published σ read env ∧
      ∃ start, ArrowPackets.Assurance.run δ (client f e) σ env left right = some start ∧
        ∀ last, Walk M api start last →
          Typed M api (least api Γ g i) last ∧ Typed M api read last := by
  dsimp only
  obtain ⟨ok,root⟩ := generate_ok M.tag e
  obtain ⟨original,fast⟩ := projected_read (p.eval σ.outer) (contextTypes δ σ f) ok root.lt
  have success := solvable δ σ M p f e cut (left.map Session.Call.query)
    (right.map Session.Call.query) decls
  obtain ⟨⟨s,built,minimum⟩,published,chosen,typed⟩ := success.2 (success.1.mpr ⟨lib,inputs⟩)
  cases Option.some.inj (chosen.symm.trans built)
  have all := ArrowPackets.Assurance.sound decls chosen typed (outer δ σ M p f e env given)
  obtain ⟨start,run,_,safe⟩ := all.safe
  exact ⟨original,fast,_,chosen,all,start,run,
    fun last path => ⟨(safe last path).2 _ minimum,(safe last path).1⟩⟩

/-- No outer context, helper or implementation is needed here. The
signature of each operation can still involve the chosen assignment. -/
def closed (n : Nat) (Atom α : Type) : Context n Atom α := ⟨[],[],[],fun _ => none,[]⟩

theorem closed_execution (left right : List (Session.Call n Op Atom α))
    (decls : ValidDecls δ) (empty : δ.library.cores = [])
    (inputs : Ready (p.eval σ.outer) [] (generate M.tag e).1) :
    let (g,i) := generate M.tag e
    let api := p.eval σ.outer
    let src := client (closed n Atom α) e
    ∃ published start,
      compile δ M p src cut (left.map Session.Call.query) (right.map Session.Call.query) =
        some published ∧
      ArrowPackets.Assurance.run δ src σ [] left right = some start ∧
      (∀ c, QualifiedExecution.Instance δ published σ c ↔ Below (least api [] g i) c) ∧
      ∀ last, Walk M api start last →
        Typed M api (least api [] g i) last ∧ Typed M api (projected api [] g i) last := by
  let ctx := closed n Atom α
  have lib : Library δ σ M p ctx :=
    (no_methods δ σ M p ctx rfl rfl rfl).mpr (by simp [empty])
  have given : Given δ σ M p ctx [] := by simp [Given,lexical,ctx,closed]
  obtain ⟨_,_,published,built,_,start,run,paths⟩ :=
    execute δ σ M p ctx e cut [] left right decls lib given inputs
  refine ⟨published,start,built,run,?_,paths⟩
  intro c
  have eq := instances δ σ M p ctx e cut (left.map Session.Call.query)
    (right.map Session.Call.query) decls c
  dsimp only at eq
  have ready : Ready (p.eval σ.outer) (contextTypes δ σ ctx) (generate M.tag e).1 := inputs
  rw [and_iff_right lib,and_iff_right ready] at eq
  simp [Admits,built] at eq
  exact eq

/- Regression: the condition and both payloads contribute effects.
Only the result request and the rational literal supply values. -/
section

private def trial (test answer : Op) : Program 1 Op Inference.Base :=
  .finish (.branch (.request test (.var 0)) (.lit .rat) (.request answer (.var 1)))

private def checkTrial (test answer : Op) : Bool :=
  match inspect id (trial test answer) with
  | none => false
  | some (g,i) =>
    decide (requirements g =
      [.bound 0,.payload test 0,.bound 1,.payload answer 3,.condition 1]) &&
    decide (ids g Node.values Node.kept i = [2,4]) &&
    decide (ids g Node.rows Node.named i = [0,1,3,4]) &&
    decide (result g i = ([4],mask .rat))

#guard checkTrial (1,2) (3,4)
#guard checkTrial (1,2) (1,2)

example (decls : ValidDecls δ) (c : Computation n) :
    ¬ Admits δ σ (compile δ M p (client f (.var (contextTypes δ σ f).length))
        cut before after) c := by
  intro admits
  have rejected := instances δ σ M p f (.var (contextTypes δ σ f).length)
    cut before after decls c
  dsimp only at rejected
  have inputs := (rejected.mp admits).2.1
  exact Nat.lt_irrefl _ (inputs (.bound (contextTypes δ σ f).length) (.head _))

end

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source
