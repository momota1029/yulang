import Yulang.ResolvedMethodUses
import Yulang.CheckedRoles
import Yulang.MemberCalls

/-! Resolve the dictionary prefix of all members of one impl, before
assembling the record. The caller chooses declaration identities, not
the child requirements or their positions. A source member is checked
even when no client projects that field. -/
namespace Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses.ResolvedMemberRequirements

open DictionaryParameters
open BindingClauses (Demand Binders requirement additional)
open Roles (Goal Impl)
open FieldInference (Layout)
open RecursiveExecution (Program)

variable {n : Nat} {Key Atom : Type}

abbrev Members (Atom : Type) := List (Nat × Client Atom)
abbrev Tables := Nat → Binders

/-- A use retains the enclosing member identity: parameter names from
two method declarations need not refer to the same receiver. -/
def uses : Members Atom → List (Nat × Use)
  | [] => []
  | (label,t) :: tail => (references t).map (label, ·) ++ uses tail

theorem uses_append (left right : Members Atom) :
    uses (left ++ right) = uses left ++ uses right := by
  induction left with
  | nil => rfl
  | cons h tail ih =>
    rcases h with ⟨label,t⟩
    simp only [List.cons_append, uses, ih, List.append_assoc]

def child (δ : Decls n Key Atom) (binders : Tables) (site : Nat × Use) :=
  goal δ (binders site.1) site.2

/-- Occurrence order is separate from dictionary order. Repeated
uses of the same interpreted goal share one dictionary argument. -/
def slot (roots distinct : List Goal) (occ : Nat) : Nat :=
  match roots[occ]? with
  | none => distinct.length
  | some q => distinct.idxOf q

def definitions (roots distinct : List Goal) (first : Nat) :
    Members Atom → Bundle.Bodies n Key Atom
  | [] => []
  | (label,t) :: tail =>
      (label, emitUsing (slot roots distinct) distinct.length first 0 t) ::
        definitions roots distinct (first + (references t).length) tail

theorem definitions_append (roots distinct : List Goal) (start : Nat) (left right : Members Atom) :
    definitions (n := n) (Key := Key) roots distinct start (left ++ right) =
    definitions roots distinct start left ++ definitions roots distinct (start + (uses left).length) right := by
  induction left generalizing start with
  | nil => simp [definitions, uses]
  | cons h tail ih =>
    rcases h with ⟨label,t⟩
    simp only [List.cons_append, definitions, uses, ih, List.length_append, List.length_map,
      Nat.add_assoc]

structure Header where
  role : Nat
  head : List Roles.Term
  key : Nat

structure Built (n : Nat) (Key Atom : Type) where
  impl : Impl
  members : Bundle.Bodies n Key Atom
  body : Program n Key Atom

/-- Keep the declared dictionary order, then add each newly discovered
direct key in first-occurrence order. Both the source elaborator and
the replay checker use this same ordering. -/
def sharedRequirements [BEq A] (written : List A) (members : List (List A)) : List A :=
  (written ++ members.flatten).eraseDups

/-- Replay the sequence recorded before merging, and the actual lists
installed in the table and every member. The replay covers direct
requirements; indirect helper propagation and output bounds are not
erased into this key check. -/
def checkDirect (written : List Nat) (members : List (List Nat))
    (table : List Nat) (bodies : List (List Nat)) : Bool :=
  decide (table = sharedRequirements written members ∧ bodies = members.map (fun _ => table))

theorem checkDirect_exact (written : List Nat) (members : List (List Nat))
    (table : List Nat) (bodies : List (List Nat)) :
    checkDirect written members table bodies = true ↔
      table = sharedRequirements written members ∧ bodies = members.map (fun _ => table) := by
  simp [checkDirect]

namespace Propagation

/-- The input keys carried by the Rust dependency graph. Scalar and
nominal identities are opaque; only head parameters are substituted. -/
inductive InputKey where
  | unary
  | fixed (tag : Nat)
  | nominal (declaration : Nat)
  | parameter (column : Nat)
  deriving DecidableEq

structure Need where
  receiver : Nat
  role : Nat
  key : InputKey
  deriving DecidableEq

structure Fact where
  group : Nat
  need : Need
  deriving DecidableEq

structure Edge where
  child : Nat
  parent : Nat
  arguments : List (Option InputKey)

def Edge.lift (edge : Edge) (fact : Fact) : Option Fact := do
  if fact.group != edge.child then none else
    let .parameter receiver ← (edge.arguments[fact.need.receiver]?).join | none
    let key ← match fact.need.key with
      | .parameter column => (edge.arguments[column]?).join
      | key => some key
    if key == .parameter receiver then none else
      some ⟨edge.parent, ⟨receiver, fact.need.role, key⟩⟩

def atGroup (facts : List Fact) (group : Nat) : List Need :=
  (facts.filter (·.group == group)).map (·.need)

def advance (facts : List Fact) (edge : Edge) : List Fact :=
  (facts ++ facts.filterMap edge.lift).eraseDups

theorem mem_advance {facts : List Fact} {edge : Edge} {fact : Fact} :
    fact ∈ advance facts edge ↔ fact ∈ facts ∨
      ∃ source, source ∈ facts ∧ edge.lift source = some fact := by
  simp [advance, List.mem_filterMap]

/-- A step names the actual edge, and records the child and parent
tables before the update and the parent table after it. -/
structure Observation where
  edge : Nat
  child : List Need
  beforeParent : List Need
  afterParent : List Need

def step (edges : List Edge) (facts : List Fact) (observed : Observation) :
    Option (List Fact) := do
  let edge ← edges[observed.edge]?
  let next := advance facts edge
  if atGroup facts edge.child = observed.child ∧
      atGroup facts edge.parent = observed.beforeParent ∧
      atGroup next edge.parent = observed.afterParent then
    some next
  else none

theorem step_exact {edges : List Edge} {facts next : List Fact} {observed : Observation}
    (ok : step edges facts observed = some next) :
    ∃ edge, edges[observed.edge]? = some edge ∧ next = advance facts edge ∧
      atGroup facts edge.child = observed.child ∧
      atGroup facts edge.parent = observed.beforeParent ∧
      atGroup next edge.parent = observed.afterParent := by
  unfold step at ok
  obtain ⟨edge, found, ok⟩ := Option.bind_eq_some_iff.mp ok
  dsimp only at ok
  split at ok
  · rename_i agrees
    have same := (Option.some.inj ok).symm
    subst next
    exact ⟨edge, found, rfl, agrees⟩
  · contradiction

def replay (edges : List Edge) (facts : List Fact) :
    List Observation → Option (List Fact)
  | [] => some facts
  | observed :: tail => (step edges facts observed).bind (replay edges · tail)

/-- A key can only start in a written/directly inferred table or travel
along an actual recorded graph edge. Parallel edges remain distinct. -/
inductive Reach (seed : List Fact) (edges : List Edge) : Fact → Prop where
  | seed {fact} : fact ∈ seed → Reach seed edges fact
  | transport {edge source target} :
      edge ∈ edges → Reach seed edges source → edge.lift source = some target →
      Reach seed edges target

def checkClosed (edges : List Edge) (facts : List Fact) : Bool :=
  edges.all (fun edge => facts.all (fun source =>
    match edge.lift source with
    | none => true
    | some target => facts.contains target))

theorem closed_exact {edges : List Edge} {facts : List Fact} (ok : checkClosed edges facts = true)
    {edge source target} (registered : edge ∈ edges) (present : source ∈ facts)
    (lifted : edge.lift source = some target) : target ∈ facts := by
  have h := List.all_eq_true.mp (List.all_eq_true.mp ok edge registered) source present
  simpa [lifted] using h

/-- Compare each present group's exact sequence, not just its set. -/
def sameGroups (left right : List Fact) : Bool :=
  (left ++ right).all (fun fact =>
    atGroup left fact.group == atGroup right fact.group)

/-- The final table is checked independently for closure, including
edges not present in the update trace. -/
def check (seed : List Fact) (edges : List Edge) (history : List Observation)
    (published : List Fact) : Bool :=
  match replay edges seed history with
  | none => false
  | some computed =>
    sameGroups computed published && checkClosed edges published

private theorem group_mem {facts : List Fact} {fact : Fact} :
    fact.need ∈ atGroup facts fact.group ↔ fact ∈ facts := by
  rcases fact with ⟨group, need⟩
  simp only [atGroup, List.mem_map, List.mem_filter, beq_iff_eq]
  constructor
  · rintro ⟨⟨g,n⟩, ⟨hx, hg⟩, hn⟩
    simp only at hg hn
    cases hg
    cases hn
    exact hx
  · intro hx
    exact ⟨⟨group, need⟩, ⟨hx, rfl⟩, rfl⟩

private theorem replay_sound {seed computed facts : List Fact} {edges : List Edge}
    {history : List Observation} (ok : replay edges facts history = some computed)
    (sound : ∀ fact ∈ facts, Reach seed edges fact)
    (initial : ∀ fact ∈ seed, fact ∈ facts) :
    (∀ fact ∈ computed, Reach seed edges fact) ∧
    (∀ fact ∈ seed, fact ∈ computed) := by
  induction history generalizing facts with
  | nil =>
    have eq : facts = computed := Option.some.inj ok
    subst computed
    exact ⟨sound, initial⟩
  | cons observed tail ih =>
    obtain ⟨next, stepOk, rest⟩ := Option.bind_eq_some_iff.mp ok
    obtain ⟨edge, found, eq, _⟩ := step_exact stepOk
    subst next
    apply ih rest
    · intro fact mem
      rcases mem_advance.mp mem with old | ⟨source, sourceMem, step⟩
      · exact sound fact old
      · exact .transport (List.mem_of_getElem? found) (sound source sourceMem) step
    · intro fact mem
      exact mem_advance.mpr (Or.inl (initial fact mem))

/-- On the recorded graph, the installed key table is exactly the
reachable closure. This is a claim about the projected input keys, not
about the worklist's handling of output ceilings or finding the graph. -/
theorem check_exact {seed published : List Fact} {edges : List Edge}
    {history : List Observation} (ok : check seed edges history published = true)
    (fact : Fact) : fact ∈ published ↔ Reach seed edges fact := by
  unfold check at ok
  split at ok
  · contradiction
  · rename_i computed replayOk
    obtain ⟨tables, closed⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨sound, initial⟩ := replay_sound replayOk (fun _ h => .seed h) (fun _ h => h)
    have agree (f : Fact) (mem : f ∈ computed ++ published) :
        atGroup computed f.group = atGroup published f.group :=
      beq_iff_eq.mp (List.all_eq_true.mp tables f mem)
    constructor
    · intro mem
      apply sound fact (group_mem.mp ?_)
      rw [agree fact (List.mem_append_right computed mem)]
      exact group_mem.mpr mem
    · intro reached
      induction reached with
      | @seed f mem =>
        have c := initial f mem
        apply group_mem.mp
        rw [← agree f (List.mem_append_left published c)]
        exact group_mem.mpr c
      | transport registered _ lifted ih => exact closed_exact closed registered ih lifted

/-- Every set that contains the recorded seeds and is closed on the
same edges contains the certified published keys. -/
theorem least {seed published : List Fact} {edges : List Edge}
    {history : List Observation} (ok : check seed edges history published = true)
    (other : Fact → Prop) (containsSeed : ∀ fact ∈ seed, other fact)
    (closed : ∀ edge ∈ edges, ∀ source target,
      other source → edge.lift source = some target → other target)
    (fact : Fact) (installed : fact ∈ published) : other fact := by
  have reaches := (check_exact ok fact).mp installed
  clear installed
  induction reaches with
  | seed mem => exact containsSeed _ mem
  | transport registered _ lifted ih => exact closed _ registered _ _ ih lifted

end Propagation

/-- The checked body is the ordinary bundled program, not a separate
oracle for used members. Paterson decrease is checked on the generated
requirements, including explicit trailing requirements. -/
def build (δ : Decls n Key Atom) (binders : Tables) (whereBinders : Binders)
    (h : Header) (written : List Demand) (members : Members Atom) : Option (Built n Key Atom) := do
  let bundle ← δ.bundle h.role
  let roots ← (uses members).mapM (child δ binders)
  let declared ← written.mapM (requirement δ whereBinders)
  let qs := sharedRequirements declared [roots]
  let impl : Impl := ⟨h.role,h.head,qs,h.key⟩
  if CheckedRoles.checkImpl impl then
    let fields := definitions roots qs 0 members
    let program ← bundle.assemble δ.core fields
    return ⟨impl,fields,program⟩
  else none

variable {δ : Decls n Key Atom} {binders : Tables} {whereBinders : Binders}
  {h : Header} {written : List Demand} {members : Members Atom} {out : Built n Key Atom}

/-- A successful build determines the actual child list and bundled body,
and supplies a checked decrease condition for the very impl it builds. -/
theorem built (ok : build δ binders whereBinders h written members = some out) :
    ∃ bundle roots declared,
      δ.bundle h.role = some bundle ∧ (uses members).mapM (child δ binders) = some roots ∧
      written.mapM (requirement δ whereBinders) = some declared ∧
      out.impl = ⟨h.role,h.head,sharedRequirements declared [roots],h.key⟩ ∧
      out.members = definitions roots out.impl.constraints 0 members ∧
      bundle.assemble δ.core out.members = some out.body ∧
      out.impl.WellFormed := by
  unfold build at ok
  obtain ⟨b, hb, next⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨roots, hr, next⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨declared, hd, next⟩ := Option.bind_eq_some_iff.mp next
  dsimp only at next
  split at next
  · rename_i decreasing
    obtain ⟨program, assembled, eq⟩ := Option.bind_eq_some_iff.mp next
    cases Option.some.inj eq
    exact ⟨b, roots, declared, hb, hr, hd, rfl, rfl, assembled,
      (CheckedRoles.checkImpl_exact _).mp decreasing⟩
  · contradiction

/-- Bundle installation recomputes exactly the body checked by build. -/
theorem installed (ok : build δ binders whereBinders h written members = some out)
    (installed : δ.members out.impl = out.members) :
    bodyOf δ out.impl = some out.body := by
  obtain ⟨b, roots, explicit, hb, _, _, impl, _, assembled, _⟩ := built ok
  unfold bodyOf
  rw [show out.impl.role = h.role from congrArg Impl.role impl, hb, installed]
  exact assembled


/-- No inferred child is left over from an unused placeholder table. -/
theorem constraints_exact (ok : build δ binders whereBinders h written members = some out)
    (q : Goal) :
    q ∈ out.impl.constraints ↔
      (∃ site ∈ uses members, child δ binders site = some q) ∨
      ∃ d ∈ written, requirement δ whereBinders d = some q := by
  obtain ⟨_, roots, declared, _, hr, hd, impl, _, _, _⟩ := built ok
  rw [congrArg Impl.constraints impl]
  simp only [sharedRequirements, List.flatten_cons, List.flatten_nil, List.append_nil,
    List.mem_eraseDups, List.mem_append]
  exact or_comm.trans (or_congr (mappedMem hr q) (mappedMem hd q))

private theorem member_index (ok : build δ binders whereBinders h written members = some out)
    {before after : Members Atom} {label : Nat} {t : Client Atom}
    (location : members = before ++ (label,t) :: after)
    {path : List Step} {i depth : Nat} {u : Use} (hit : occurrence t path = some (i,depth,u)) :
    ∃ roots q, goal δ (binders label) u = some q ∧
      out.impl.constraints[out.impl.constraints.idxOf q]? = some q ∧
      slot roots out.impl.constraints ((uses before).length + i) = out.impl.constraints.idxOf q ∧
      (label,emitUsing (slot roots out.impl.constraints) out.impl.constraints.length
        (uses before).length 0 t) ∈ out.members := by
  obtain ⟨_, roots, declared, _, hr, _, impl, fields, _, _⟩ := built ok
  have found := occurrence_reference hit
  have bounded := (List.getElem?_eq_some_iff.mp found).choose
  have sourceHit : (uses members)[(uses before).length + i]? = some (label,u) := by
    rw [location, uses_append, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
    rw [uses, List.getElem?_append_left (by simpa using bounded), List.getElem?_map, found]
    rfl
  obtain ⟨q, hg, inRoots⟩ := mappedAt hr sourceHit
  have constraints := congrArg Impl.constraints impl
  have kept : q ∈ out.impl.constraints := by
    rw [constraints]
    simp only [sharedRequirements, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.mem_eraseDups, List.mem_append]
    exact Or.inr (List.mem_of_getElem? inRoots)
  have indexBound := List.idxOf_lt_length_of_mem kept
  have atIndex : out.impl.constraints[out.impl.constraints.idxOf q]? = some q :=
    List.getElem?_eq_some_iff.mpr ⟨indexBound,List.getElem_idxOf indexBound⟩
  refine ⟨roots, q, hg, atIndex, by simp [slot, inRoots], ?_⟩
  rw [fields, location, definitions_append]
  simp only [Nat.zero_add, definitions]
  exact List.mem_append_right _ (.head _)

/-- Every member use, including an unprojected one, maps to the shared
dictionary argument of precisely its interpreted child goal. -/
theorem member_slot (ok : build δ binders whereBinders h written members = some out)
    {before after : Members Atom} {label : Nat} {t : Client Atom}
    (location : members = before ++ (label,t) :: after)
    {path : List Step} {i depth : Nat} {u : Use} (hit : occurrence t path = some (i,depth,u)) :
    ∃ q index term, goal δ (binders label) u = some q ∧
      out.impl.constraints[index]? = some q ∧ (label,term) ∈ out.members ∧
      atPath term path = some (select u.member (depth + index)) := by
  obtain ⟨roots,q,hg,found,index,member⟩ := member_index ok location hit
  refine ⟨q, _, _, hg, found, member, ?_⟩
  simpa only [Nat.zero_add, index] using
    (occurrence_emitUsing (n := n) (Key := Key) (slot roots out.impl.constraints) hit
      out.impl.constraints.length (uses before).length 0)


open ProductPackets (Data Signature)
open Inference (Base)
open OperationalTyping (Env)
open FieldInference (Local localAt shapes)
open InfiniteOperationalCorrespondence (CoreComp)
open PartialEvaluation (Result)

variable {Leaf α : Type} [DecidableEq Key]

/-- For the installed and selected impl, every member occurrence's
generated slot is supplied by that child of the actual dictionary.
Depth in a method term counts its own lexical binders; runtime supply
here checks the corresponding position of the outer argument frame. -/
theorem linked_member
    (sig : Signature Key α) (keys : List Key) (tag : Leaf → Base)
    (δ : Decls n Key (Data Leaf)) (Γ : List Layout)
    (ctx : RecursiveExecution.Ctx n Key (Nat ⊕ α)) (src : Source n Key (Data Leaf))
    (out : Artifact δ (ProductPackets.layouts sig keys Γ) α) (σ : Assignment n Key α)
    (c : CoreComp n Key) (env : Env (Result n Key (Data Leaf)) (shapes Γ))
    (valid : ValidDecls δ) (compiled : ProductPackets.compile sig keys tag δ Γ ctx src = some out)
    (typed : Instance δ (scheme δ (ProductPackets.layouts sig keys Γ) out) σ c)
    (inputs : EnvRel δ (ProductPackets.protocol tag sig) Γ ctx σ env)
    (parent : Goal) (reachable : Reachable δ σ src.requires parent)
    {binders : Tables} {whereBinders : Binders} {head : Header} {written : List Demand}
    {members : Members (Data Leaf)} {provider : Built n Key (Data Leaf)}
    (built : build δ binders whereBinders head written members = some provider)
    (registry : δ.members provider.impl = provider.members)
    (selected : Roles.candidates (scope δ σ).cores parent = [provider.impl])
    {before after : Members (Data Leaf)} {label : Nat} {t : Client (Data Leaf)}
    (location : members = before ++ (label,t) :: after)
    {path : List Step} {i depth : Nat} {u : Use} (hit : occurrence t path = some (i,depth,u)) :
    bodyOf δ provider.impl = some provider.body ∧
    ∃ q index term, goal δ (binders label) u = some q ∧
      provider.impl.constraints[index]? = some q ∧ (label,term) ∈ provider.members ∧
      (∃ code, ProductPackets.lower sig keys
          (ProductPackets.initial provider.impl.constraints.length (ProductPackets.slots sig keys).length)
          term = some code ∧ atPath code path = some (select u.member (depth + index))) ∧
      Reachable δ σ src.requires (q.subst (premises provider.impl parent)) ∧
      ∀ fuel,
        let cache := instantiate δ σ out.requires out.methods fuel
        ∃ (body : RecursiveExecution.Artifact n Key (Data Leaf)
             (extend δ provider.impl.constraints (ProductPackets.layouts sig keys [])) (Slots α)),
          out.methods provider.impl =
            some ⟨ProductPackets.layouts sig keys [],
              ProductPackets.install Env.nil (ProductPackets.slots sig keys), body⟩ ∧
          ∃ args, supply δ cache (premises provider.impl parent)
              (ProductPackets.install (Γ := []) Env.nil (ProductPackets.slots sig keys))
              provider.impl.constraints = some args ∧
            ∃ (read : Local (extend δ provider.impl.constraints (ProductPackets.layouts sig keys []))
                index (layoutOf δ q.role))
              (value : Result n Key (Data Leaf) (layoutOf δ q.role).shape),
              localAt (extend δ provider.impl.constraints (ProductPackets.layouts sig keys [])) index =
                some ⟨_,read⟩ ∧
              args read.index = value ∧ cache (q.subst (premises provider.impl parent)) = some value := by
  refine ⟨installed built registry, ?_⟩
  obtain ⟨roots, q, demand, slotHit, index, member⟩ := member_index built location hit
  have mem : q ∈ provider.impl.constraints := List.mem_of_getElem? slotHit
  have converts := converted_siteUsing (n := n) sig keys (slot roots provider.impl.constraints)
    (ProductPackets.initial provider.impl.constraints.length (ProductPackets.slots sig keys).length)
    provider.impl.constraints.length (uses before).length 0 hit
    (by rw [index]; exact List.idxOf_lt_length_of_mem mem)
    (by intro j bound; simp [ProductPackets.initial, show j < provider.impl.constraints.length by omega])
  simp only [Nat.zero_add, index] at converts
  have childReaches : Reachable δ σ src.requires (q.subst (premises provider.impl parent)) := by
    apply Reachable.child reachable
    simp only [children, selected, List.mem_map]
    exact ⟨q, mem, rfl⟩
  refine ⟨q, _, _, demand, slotHit, member, converts, childReaches, ?_⟩
  intro fuel
  obtain ⟨i, unique, body, method, args, supplied, _⟩ :=
    ProductPackets.linked_ports sig keys tag δ Γ ctx src out σ c env valid compiled typed inputs
      fuel parent reachable
  have same : i = provider.impl := (List.cons.inj (unique.symm.trans selected)).1
  subst i
  exact ⟨body, method, args, supplied, supplied_at δ _ _ _ _ args supplied slotHit⟩



section AssemblyChecks

open Roles.Examples (display)

private def demandFor (owner : Nat) : Demand :=
  ⟨(display (.var 0)).role, owner + 70, .unary⟩

private def localBinders (owner name : Nat) : Option Nat :=
  if name = owner + 70 then some 0 else none

private def sampleHeader : Header :=
  ⟨(display (.var 0)).role, [.app 89 [.var 0]], 137⟩

private def memberBody (owner selected : Nat) : Client Nat :=
  .lam .atom (.app (.method ⟨demandFor owner, some selected⟩) (.var 0))

private def sampled (selected : Nat) : Members Nat :=
  [(8,memberBody 8 selected), (3,memberBody 3 3)]

-- Distinct local names in separately declared methods, and one explicit
-- declaration, resolve to exactly one shared child.
#guard decide ((build MemberCalls.db localBinders (localBinders 3) sampleHeader
  [demandFor 3] (sampled 3)).map (·.impl.constraints) = some [display (.var 0)])

-- A member cannot be omitted or give a foreign method use in its body.
#guard (build MemberCalls.db localBinders (localBinders 3) sampleHeader
  [] [(3,memberBody 3 3)]).isNone
#guard (build MemberCalls.db localBinders (localBinders 3) sampleHeader
  [] (sampled 7)).isNone

-- Valid field names alone do not make the generated provider descend.
#guard (build MemberCalls.db localBinders (localBinders 3)
  { sampleHeader with head := [.var 0] } [] (sampled 3)).isNone

end AssemblyChecks

end Yulang.UnifiedInference.QualifiedExecution.ResolvedMethodUses.ResolvedMemberRequirements
