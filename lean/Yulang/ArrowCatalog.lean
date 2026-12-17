import Yulang.ArrowLink
import Yulang.QualifiedCompression

/-!
At the resolved object level, both methods and client may use the full
packet language. The bodies are supplied as programs, never as trusted
values. `Link.Code.methods` replaces the layout language's body field.
As in §6, every declared implementation must be present, including
hidden and unused ones. Only reachable bodies have an instantiated goal
at which to check the method type.

`infer_iff` is independent of runtime inhabitants. `sound` links and
runs the same programs from a public (compressed) instance. This second
entry point complements `ArrowPackets.Qualified.compiled`, which takes
the original layout-indexed source and artifact.
-/
namespace Yulang.UnifiedInference.ArrowPackets.Catalog

open Roles (Impl Goal Matches candidates)
open DictionaryParameters
open RecursiveExecution (pureType Ctx)
open OperationPackets (Interface Protocol)
open QualifiedJudgment (arguments Agrees context_agrees Bindings Captures)
open InfiniteOperationalCorrespondence (CoreComp)
open Link (Code Jobs Outer Inputs)

variable {n : Nat} {Key Atom α : Type}

private theorem selected {is : List Impl} {g : Goal} {i : Impl}
    (present : i ∈ is) (hit : Matches i g) (only : ∀ j ∈ is, Matches j g → j = i) :
    candidates is g = [i] := by
  have mem := Roles.mem_candidates.mpr ⟨present, hit⟩
  have nodup := Roles.candidates_nodup is g
  have each : ∀ j ∈ candidates is g, j = i := fun j m =>
    only j (Roles.mem_candidates.mp m).1 (Roles.mem_candidates.mp m).2
  generalize candidates is g = xs at *
  match xs with
  | [] => contradiction
  | [j] => exact congrArg (fun x => [x]) (each j (.head _))
  | j :: k :: _ =>
    have same : k = j := (each k (.tail _ (.head _))).trans (each j (.head _)).symm
    exact ((List.nodup_cons.mp nodup).1 (same ▸ List.mem_cons_self)).elim

variable {δ : Decls n Key Atom} {σ : Assignment n Key α}
    {M : Machine n Key Atom} {p : Protocol Key Atom α} {src : Code n Key Atom}
    {ctx support : Ctx n Key (Nat ⊕ α)} {helpers : Captures n Key}
    {bs : Bindings n Key} {c : CoreComp n Key}

/-- Resolution is independent of the syntax of implementation bodies. -/
theorem resolved {methods : Schemes n Key α} {roots : List Goal} (valid : ValidDecls δ)
    (clauses : ∀ g, Reachable δ σ roots g → Clause δ σ methods g)
    (g : Goal) (reach : Reachable δ σ roots g) : Resolved δ σ g := by
  obtain ⟨decl,mem,hit,only,assoc,row,_⟩ := clauses g reach
  have chosen := selected (is := (scope δ σ).cores) (List.mem_map.mpr ⟨decl,mem,rfl⟩) hit only
  have sub (q) (h : q ∈ decl.impl.constraints) := by
    have child : q.subst (premises decl.impl g) ∈ children δ σ g := by
      unfold children
      rw [chosen]
      exact List.mem_map_of_mem h
    exact (resolved valid clauses _ (.child reach child)).1
  have solved : Roles.resolve (scope δ σ).cores (decreasing δ σ) g = .resolved :=
    (Roles.resolve_resolved_iff _ _ _).mpr ⟨decl.impl, chosen, fun q h =>
      (RoleConstraints.resolve_exact _ _ _).mpr (sub q h)⟩
  let d := δ.core.roles
  have eq := (Roles.assoc_independent_of_constraints _ d.roles _ _ (d.result g.role)
    solved decl mem chosen).trans assoc
  exact ⟨(RoleConstraints.resolve_exact _ _ _).mp solved, eq, fun _ h =>
    Option.some.inj ((Roles.assoc_derivation_agrees _ _ _ (scope_valid δ σ valid)
      _ _ solved h).symm.trans eq), decl.impl, chosen, row⟩
termination_by Roles.argsSize g.args
decreasing_by exact smaller δ σ g _ child

structure Typing (δ : Decls n Key Atom) (σ : Assignment n Key α) (M : Machine n Key Atom)
    (api : Interface n Key Atom) (helpers : Captures n Key) (bs : Bindings n Key)
    (src : Code n Key Atom) (c : CoreComp n Key) : Prop where
  library : ∀ i ∈ δ.library.cores, ∃ body, src.methods i = some body
  methods : ∀ g, Reachable δ σ src.requires g → Resolved δ σ g ∧
    ∀ i ∈ (scope δ σ).cores, Matches i g →
      let θ := premises i g
      ∃ body, src.methods i = some body ∧
        Checks M api (arguments δ σ θ i.constraints (helpers θ)) body (pureType (methodType δ σ g))
  client : Checks M api (arguments δ σ σ.nominal src.requires bs) src.client c

variable [DecidableEq Key]

def scheme (M : Machine n Key Atom) (p : Protocol Key Atom α)
    (support ctx : Ctx n Key (Nat ⊕ α)) (src : Code n Key Atom) :
    QualifiedExecution.Scheme n Key α where
  requires := src.requires
  methods i := (src.methods i).map (inferGroups M (liftProtocol p) (context i.constraints support))
  result := inferGroups M (liftProtocol p) (context src.requires ctx) src.client

def infer (cut : Nat) (δ : Decls n Key Atom) (M : Machine n Key Atom)
    (p : Protocol Key Atom α) (support ctx : Ctx n Key (Nat ⊕ α)) (src : Code n Key Atom) :
    Option (QualifiedExecution.Scheme n Key α) :=
  if δ.library.cores.all (fun i => (src.methods i).isSome) then
    some (QualifiedSession.publish cut δ (scheme M p support ctx src))
  else none

private theorem satisfied {θ : Roles.Subst} (related : Agrees δ σ p θ ctx bs)
    (goals : List Goal) (body : Program n Key Atom) :
    Instance (inferGroups M (liftProtocol p) (context goals ctx) body) (assign δ σ θ) c ↔
      Checks M (p.eval σ.outer) (arguments δ σ θ goals bs) body c := by
  have rule := groups_iff (M := M) (c := c) (context_agrees related goals) body
  rw [protocol_eq] at rule
  exact rule

private theorem choice_iff (agree : ∀ θ, Agrees δ σ p θ support (helpers θ))
    (i : Impl) (g : Goal) :
    (∃ formula, (scheme M p support ctx src).methods i = some formula ∧
      Instance formula (assign δ σ (premises i g)) (pureType (methodType δ σ g))) ↔
    ∃ body, src.methods i = some body ∧ Checks M (p.eval σ.outer)
      (arguments δ σ (premises i g) i.constraints (helpers (premises i g)))
      body (pureType (methodType δ σ g)) := by
  cases h : src.methods i with
  | none => simp [scheme,h]
  | some body => simp [scheme,h,satisfied (agree (premises i g))]

private theorem instance_iff (valid : ValidDecls δ)
    (agree : ∀ θ, Agrees δ σ p θ support (helpers θ))
    (related : Agrees δ σ p σ.nominal ctx bs) :
    ((∀ i ∈ δ.library.cores, ∃ body, src.methods i = some body) ∧
      QualifiedExecution.Instance δ (scheme M p support ctx src) σ c) ↔
      Typing δ σ M (p.eval σ.outer) helpers bs src c := by
  constructor
  · rintro ⟨library,clauses,client⟩
    refine ⟨library,?_,(satisfied related src.requires src.client).mp client⟩
    intro g reach
    refine ⟨resolved valid clauses g reach,?_⟩
    obtain ⟨decl,_,_,unique,_,_,checked⟩ := clauses g reach
    intro i mem hit
    cases unique i mem hit
    exact (choice_iff (ctx := ctx) agree decl.impl g).mp checked
  · intro typing
    refine ⟨typing.library,?_,(satisfied related src.requires src.client).mpr typing.client⟩
    intro g reach
    obtain ⟨⟨solved,assoc,_,i,chosen,row⟩,body⟩ := typing.methods g reach
    have present : i ∈ candidates (scope δ σ).cores g := chosen ▸ List.mem_singleton_self i
    obtain ⟨visible,hit⟩ := Roles.mem_candidates.mp present
    have formula := (choice_iff (ctx := ctx) agree i g).mpr (body i visible hit)
    obtain ⟨decl,mem,rfl⟩ := List.mem_map.mp visible
    have checked := (RoleConstraints.resolve_exact _ (decreasing δ σ) _).mpr solved
    rw [Roles.assoc_independent_of_constraints _ _ _ _ _ checked decl mem chosen] at assoc
    refine ⟨decl,mem,hit,?_,assoc,row,formula⟩
    intro j visible hit
    have found := Roles.mem_candidates.mpr ⟨visible,hit⟩
    rw [chosen] at found
    exact List.mem_singleton.mp found

/-- Includes failure before publication, independently of the cut used
to share the public formula table. -/
theorem infer_iff (cut : Nat) (valid : ValidDecls δ)
    (agree : ∀ θ, Agrees δ σ p θ support (helpers θ))
    (related : Agrees δ σ p σ.nominal ctx bs) :
    (∃ published, infer cut δ M p support ctx src = some published ∧
      QualifiedExecution.Instance δ published σ c) ↔
      Typing δ σ M (p.eval σ.outer) helpers bs src c := by
  rw [← instance_iff valid agree related, infer]
  split <;> rename_i ok <;>
    simp only [List.all_eq_true, Option.isSome_iff_exists] at ok
  · simp [QualifiedSession.instance_iff]
    exact fun _ => ok
  · simp [ok]

/-- Captures are shared between dictionary jobs. Their interpretation may
vary with a method's nominal substitution. -/
theorem Typing.execution
    (typing : Typing δ σ M (p.eval σ.outer) helpers bs src c)
    {captured : Jobs n Key Atom}
    (supplied : ∀ θ, Inputs M (p.eval σ.outer) (helpers θ) captured) :
    (∀ g, Reachable δ σ src.requires g →
      Link.Ready δ σ M (p.eval σ.outer) (Link.table δ σ src.methods captured src.requires) g) ∧
    ∀ env, Inputs M (p.eval σ.outer) bs env →
      Link.Runs M (p.eval σ.outer) c (Link.start δ σ src captured env) := by
  have ok : Link.Methods δ σ src.methods captured M (p.eval σ.outer) src.requires := by
    intro g reach
    obtain ⟨⟨_,_,_,i,chosen,_⟩,body⟩ := typing.methods g reach
    have mem : i ∈ candidates (scope δ σ).cores g := chosen ▸ List.mem_singleton_self i
    obtain ⟨visible,hit⟩ := Roles.mem_candidates.mp mem
    obtain ⟨method,found,checked⟩ := body i visible hit
    exact ⟨i,chosen,method,_,found,supplied _,fun _ args k => checked.safe (args k)⟩
  exact ⟨Link.linked δ σ _ _ _ _ ok,fun _ inputs =>
    Link.launch δ σ _ _ ok inputs (fun _ args k => typing.client.safe (args k))⟩

/-- All reachable method jobs are typed even when there is no client
environment. The scheme, program and selected method bodies are fixed
before quantifying the captured jobs and all paths of the client. -/
theorem sound {cut : Nat} {published : QualifiedExecution.Scheme n Key α}
    (valid : ValidDecls δ)
    (ok : infer cut δ M p support ctx src = some published)
    (typed : QualifiedExecution.Instance δ published σ c) :
    (∀ g, Reachable δ σ src.requires g → Resolved δ σ g) ∧
    ∀ captured, (∀ θ, Outer δ σ M p θ support captured) →
      (∀ g, Reachable δ σ src.requires g →
        Link.Ready δ σ M (p.eval σ.outer) (Link.table δ σ src.methods captured src.requires) g) ∧
      ∀ env, Outer δ σ M p σ.nominal ctx env →
        Link.Runs M (p.eval σ.outer) c (Link.start δ σ src captured env) := by
  have base : QualifiedExecution.Instance δ (scheme M p support ctx src) σ c := by
    unfold infer at ok
    split at ok
    · cases Option.some.inj ok
      exact (QualifiedSession.instance_iff _ _ _ _ _).mp typed
    · contradiction
  have solved := resolved valid base.1
  refine ⟨solved,?_⟩
  intro captured outer
  obtain ⟨bindings,h⟩ := Classical.axiomOfChoice outer
  have agree := fun θ => (h θ).1
  constructor
  · have linked : Link.Methods δ σ src.methods captured M (p.eval σ.outer) src.requires := by
      intro g reach
      obtain ⟨decl,mem,hit,only,_,_,formula⟩ := base.1 g reach
      have chosen := selected (is := (scope δ σ).cores) (List.mem_map.mpr ⟨decl,mem,rfl⟩) hit only
      obtain ⟨method,found,checked⟩ := (choice_iff (ctx := ctx) agree decl.impl g).mp formula
      exact ⟨_,chosen,method,_,found,(h _).2,fun _ args k => checked.safe (args k)⟩
    exact Link.linked δ σ _ _ _ _ linked
  · rintro env ⟨bs,related,given⟩
    have derivation := (infer_iff cut valid agree related).mp ⟨_,ok,typed⟩
    exact (derivation.execution (fun θ => (h θ).2)).2 env given

end Yulang.UnifiedInference.ArrowPackets.Catalog
