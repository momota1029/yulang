import Yulang.StructuralSourceLimits

/-!
# Full solution families for replayed strict definitions

`public_iff` tests completeness for arbitrary structural input types,
any result closed under the language's numeric inclusion, and arbitrary
signed rows. `raw_iff` covers even queries that separate individual
representation tags. The latter require an additional test on literals.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay

open Call (Op)
open Region (Lower)
open StructuralBase (Subtype)
open InfiniteRowHygiene (Included)
open ArrowPackets (Machine)
open ArrowPackets.Assurance (compile Admits)
open DictionaryParameters (Decls ValidDecls)

variable {n : Nat} {Atom : Type}

/-- A query accepting a numeric representation must also accept its
lower alternatives. No restriction on the signed row or other shapes. -/
def Public (v : Value n) :=
  ∀ a, Subtype Included (.base a) v →
    ∀ b, (mask a).Has (tag b) → Subtype Included (.base b) v

private theorem numeric : ∀ x : BitVec 8,
    ((Lower.downward x).getLsbD 4 → (Lower.downward x).getLsbD 3) ∧
    ((Lower.downward x).getLsbD 4 → (Lower.downward x).getLsbD 0) ∧
    ((Lower.downward x).getLsbD 3 → (Lower.downward x).getLsbD 0) := by decide +kernel

theorem public_scalar (l : Lower) : Public (n := n) (scalar l) := by
  intro a ha b hb
  rw [scalar,base_le_output] at ha ⊢
  obtain ⟨rat,int,small⟩ := numeric l.scalars
  cases a <;> cases b <;> first
    | exact ha
    | exact rat ha
    | exact int ha
    | exact small ha
    | exact False.elim (Bool.false_ne_true hb)

variable {d : Trial} {g : Net} {i : Nat}

private theorem public_result (ok : Closed g) (lt : i < g.size)
    (api : OperationPackets.Interface n Op Atom) (Γ : List (Computation n))
    (c : Computation n) (pub : Public c.1) :
    Below (least api Γ g i) c ↔ Below (projected api Γ g i) c := by
  have earlier := widened api Γ ok lt
  constructor
  · intro leastLe
    have values := (exactValue_le api Γ ok lt _).mp leastLe.1
    refine ⟨(output_le _ _ _ _).mpr ⟨?_,?_⟩,leastLe.2⟩
    · intro j mem
      rw [result_names,mem_ids ok.values lt Node.named
        (by intro x h; cases x <;> simp_all [Node.kept,Node.named])] at mem
      exact values j mem.1
    · intro b hit
      obtain ⟨j,path,mem⟩ := (result_mask ok lt _).mp hit
      have sub := values j path
      simp only [Region.lower,Array.getElem?_map] at mem
      cases cell : g[j]? with
      | none => simp [cell,Lower.has_empty] at mem
      | some x =>
        cases x with
        | lit a =>
          dsimp only at sub
          rw [cell] at sub mem
          exact pub a sub b mem
        | _ => simp [cell,Node.lower,Lower.has_empty] at mem
  · exact fun h => ⟨.trans earlier.1 h.1,fun o hit => h.2 o (earlier.2 o hit)⟩

variable (M : Machine n Op Atom) (e : Expr Atom)
    (δ : Decls n Op Atom) (cut : Nat) (left right : List (ArrowPackets.Session.Client n Op Atom Symbols))

def claims (d : Trial) (τ : Parameters n) (c : Computation n) :=
  (∀ p ∈ d.formals, Subtype Included (τ p.1).1 (input τ p.1 p.2)) ∧
    Below (d.publicResult.meaning (bare d.scope) τ) c

def query (d : Trial) (units : List Nat) (τ : Parameters n) (c : Computation n) :=
  Satisfies (unitInputs units) τ ∧
    Admits δ (assignment (bare d.scope) τ)
      (compile δ M (protocol M) (client (frame d.scope n Atom) e) cut left right) c

theorem public_header (ok : check d) : d.formals = d.scope.inputs := by
  obtain ⟨_,_,_,h,_⟩ := checked ok
  simp only [conforms,Bool.and_eq_true,decide_eq_true_eq] at h
  grind only

theorem claims_iff (ok : check d) (τ : Parameters n) (c : Computation n) :
    claims d τ c ↔ Satisfies (displayed d.scope) τ ∧
      Below (d.publicResult.meaning (bare d.scope) τ) c := by
  rw [claims,public_header ok,displayed_iff]

private theorem raw_projected (ok : check d) (source : Realizes M e d) (τ : Parameters n)
    (c : Computation n) :
    let (net,root) := generate M.tag e
    Below (projected (api M d.scope τ) (args (bare d.scope) τ) net root) c ↔
      Below (d.publicResult.meaning (bare d.scope) τ) c := by
  obtain ⟨g,i,built,_,_,_,measured⟩ := checked ok
  unfold Realizes at source
  rw [inspect,source,extracted,Option.map_some,generate,generated_tags,Option.some.injEq] at built
  have eq : generate M.tag e = (g,i) := built
  obtain ⟨closed,node⟩ := generate_ok M.tag e
  rw [eq] at closed node ⊢
  have read : derived (bare d.scope) g i = derived d.scope g i := by
    have same : variableAt (bare d.scope) = variableAt d.scope := by
      funext x
      cases x with
      | none => rfl
      | some y => cases y <;> first | rfl | exact bare_formal ..
    simp only [derived,same]
    rfl
  apply equivalent M (bare d.scope) τ closed node.lt
  rw [read]
  exact measured

variable (units : List Nat) (ok : check d) (source : Realizes M e d)
  (decls : ValidDecls δ) (empty : δ.library.cores = [])

include ok source decls empty

/-- Raw query semantics for every argument assignment, including
inadmissible assignments. No input narrowing has been applied. -/
theorem query_iff (τ : Parameters n) (c : Computation n) :
    let (net,root) := generate M.tag e
    query M e δ cut left right d units τ c ↔
      Satisfies (constraints d.scope units (tagged M.tag e)) τ ∧
      Below (least (api M d.scope τ) (args (bare d.scope) τ) net root) c := by
  let ctx := frame d.scope n Atom
  let σ := assignment (bare d.scope) τ
  have lib : Library δ σ M (protocol M) ctx :=
    (no_methods δ σ M _ ctx rfl rfl rfl).mpr (by simp [empty])
  have slots : contextTypes δ σ ctx = args (bare d.scope) τ := by
    simp [ctx,σ,contextTypes,frame,lexical,args,instantiate,assignment,Function.comp_def,bare]
  have original := instances δ σ M (protocol M) ctx e cut left right decls c
  dsimp only at original ⊢
  have ready := (inspected_graph M τ e ok source).1
  rw [query,original,and_iff_right lib,slots,constraints,append,and_assoc,
    ← uses_iff M d.scope τ e ready]
  rfl

theorem public_query (τ : Parameters n) (c : Computation n) (pub : Public c.1) :
    query M e δ cut left right d units τ c ↔
      Satisfies (constraints d.scope units (tagged M.tag e)) τ ∧
      Below (d.publicResult.meaning (bare d.scope) τ) c := by
  obtain ⟨closed,node⟩ := generate_ok M.tag e
  have q := query_iff M e δ cut left right units ok source decls empty τ c
  have p := raw_projected M e ok source τ c
  dsimp only at q p
  rw [q,public_result closed node.lt _ _ _ pub,p]

/-- For public queries, a maximal header is necessary as well as
sufficient. Querying top with the universal row observes just the
domain, even when no runtime inhabitant of the arguments is available. -/
theorem public_iff :
    maximal d units ↔
    ∀ (τ : Parameters n) (c : Computation n), Public c.1 →
      (query M e δ cut left right d units τ c ↔ claims d τ c) := by
  rw [maximal_iff M e units source]
  constructor
  · intro equal τ c pub
    rw [public_query M e δ cut left right units ok source decls empty τ c pub,
      equal,claims_iff ok]
  · intro all τ
    let top : Computation n := (.top, fun _ => True)
    have pub : Public top.1 := fun _ _ _ _ => .top _
    have trivialResult : Below (d.publicResult.meaning (bare d.scope) τ) top :=
      ⟨.top _,fun _ _ => trivial⟩
    have h := all τ top pub
    rw [public_query M e δ cut left right units ok source decls empty τ top pub,
      claims_iff ok,and_iff_left trivialResult,and_iff_left trivialResult] at h
    exact h

omit ok source decls empty

/- Literal widening matters only for unclosed queries. A representation
provided by another result branch or protocol reply is already present.
A variable cannot discharge a requirement for *all* assignments, since
its type may be bottom. -/
def needed (b : Inference.Base) : Expr Inference.Base → Bool
  | .lit a => containsTag (mask a) b
  | .branch _ x y => needed b x || needed b y
  | _ => false

def provides (s : Scope) (b : Inference.Base) : Expr Inference.Base → Bool
  | .lit a => a == b
  | .ask k _ => containsTag (s.signature k).2 b
  | .branch _ x y => provides s b x || provides s b y
  | .var _ => false

private def fixed (s : Scope) : Expr Inference.Base → Value n
  | .lit a => .base a
  | .var _ => .bottom
  | .ask k _ => scalar (s.signature k).2
  | .branch _ x y => .union (fixed s x) (fixed s y)

private theorem observes (s : Scope) (b : Inference.Base) (ex : Expr Inference.Base) :
    StructuralBase.Scalar (RowType := Row n) b (fixed s ex) ↔ provides s b ex := by
  induction ex with
  | lit a => simp [provides,fixed,StructuralBase.Scalar]
  | var _ => simp [provides,fixed,StructuralBase.Scalar]
  | ask => simp [provides,fixed,scalar,scalar_output,contains_iff]
  | branch _ _ _ _ x y => simp [fixed,provides,StructuralBase.Scalar,x,y]

private theorem offered (s : Scope) (b : Inference.Base) (ex : Expr Inference.Base)
    (hit : provides s b ex) : Subtype Included (.base b) (fixed (n := n) s ex) := by
  induction ex with
  | lit a => simp [provides] at hit; subst a; exact .refl _
  | var => contradiction
  | ask k => exact (base_le_output (zero n) _ _).mpr ((contains_iff _ _).mp hit)
  | branch _ _ _ _ x y =>
    rcases Bool.or_eq_true_iff.mp hit with left | right
    · exact .trans (x left) (.unionLeft ..)
    · exact .trans (y right) (.unionRight ..)

private theorem minimum (s : Scope) {ex : Expr Atom} (atNode : At M.tag g i ex)
    (τ : Parameters n) :
    let fixedPart := fixed s (tagged M.tag ex)
    Values (api M s (zero n)) (args (bare s) (zero n)) g i fixedPart ∧
      ∀ v, Values (api M s τ) (args (bare s) τ) g i v → Subtype Included fixedPart v := by
  induction atNode with
  | lit eq =>
    simp [Values,every_iff eq,Node.values,eq,sourceAt,tagged,fixed,Subtype.refl]
  | var eq =>
    simp [Values,every_iff eq,Node.values,eq,sourceAt,tagged,fixed,at_variable,Subtype.bottom]
    cases (bare s).formal _ <;> simp [argument,bare_cap,input,zero,RecursiveExecution.pureType,Subtype.refl]
  | ask eq _ _ =>
    simp [Values,every_iff eq,Node.values,eq,sourceAt,tagged,fixed]
    exact ⟨.refl _,fun _ h => h⟩
  | branch eq _ _ _ _ x y =>
    simp [Values,every_iff eq,Node.values,eq,sourceAt,tagged,fixed,Subtype.bottom]
    exact ⟨⟨x.1.mono (.unionLeft ..), y.1.mono (.unionRight ..)⟩,
      fun v l r => .unionElim (x.2 v l) (y.2 v r)⟩

private theorem need_path {ex : Expr Atom} (atNode : At M.tag g i ex)
    (b : Inference.Base) :
    Every (g.map Node.values) i (fun j => ¬ (Region.lower (g.map Node.lower) j).Has (tag b)) ↔
      ¬ needed b (tagged M.tag ex) := by
  induction atNode with
  | lit eq | var eq | ask eq _ _ =>
    simp [every_iff eq,Node.values,tagged,needed,Region.lower,eq,Node.lower,Lower.has_empty,
      contains_iff]
  | branch eq _ _ _ _ x y =>
    simp only [Region.lower,Array.getElem?_map] at x y
    simp [every_iff eq,Node.values,tagged,needed,Region.lower,eq,Node.lower,Lower.has_empty,
      x,y]

private theorem needs (b : Inference.Base) :
    let (net,root) := generate M.tag e
    (result net root).2.Has (tag b) ↔ needed b (tagged M.tag e) := by
  obtain ⟨closed,node⟩ := generate_ok M.tag e
  dsimp only
  rw [result_mask closed node.lt]
  suffices nn : ¬ (∃ j, Path ((generate M.tag e).1.map Node.values) (generate M.tag e).2 j ∧
      (Region.lower ((generate M.tag e).1.map Node.lower) j).Has (tag b)) ↔
      ¬ needed b (tagged M.tag e) by grind only
  simpa only [not_exists,not_and,Every] using need_path M node b

def exactTags (d : Trial) :=
  match extract d.term with
  | none => false
  | some ex => ([.int,.bool,.str,.unit,.rat,.float] : List Inference.Base).all
      fun b => !needed b ex || provides d.scope b ex

theorem exactTags_iff (source : Realizes M e d) :
    exactTags d ↔ ∀ b, needed b (tagged M.tag e) → provides d.scope b (tagged M.tag e) := by
  unfold Realizes at source
  rw [exactTags,source,extracted]
  simp only [List.all_eq_true]
  have guard (a b : Bool) : (!a || b) = true ↔ (a = true → b = true) := by
    cases a <;> simp
  simp only [guard]
  exact ⟨fun h b => h b (by cases b <;> simp),fun h b _ => h b⟩

include ok source decls empty

/-- Even an open raw query has an exact decision criterion for
uniform agreement. The necessity of the representation test is witnessed
by querying at bottom arguments, independently of all measured caps. -/
theorem raw_iff :
    (maximal d units && exactTags d) ↔
      ∀ (τ : Parameters n) (c : Computation n),
        query M e δ cut left right d units τ c ↔ claims d τ c := by
  rw [Bool.and_eq_true,exactTags_iff M e source]
  obtain ⟨closed,node⟩ := generate_ok M.tag e
  have exactAt (τ : Parameters n) :=
    widening_exact (api M d.scope τ) (args (bare d.scope) τ) closed node.lt
  have queryAt := query_iff M e δ cut left right units ok source decls empty
  have readAt := raw_projected M e ok source
  have needAt := needs M e
  dsimp only at queryAt readAt needAt
  constructor
  · rintro ⟨caps,tags⟩ τ c
    have domains := (maximal_iff M e units source).mp caps τ
    rw [queryAt,claims_iff ok,domains,← readAt]
    apply and_congr Iff.rfl
    apply Iff.symm
    suffices all : ∀ c, Below (projected (api M d.scope τ) (args (bare d.scope) τ)
          (generate M.tag e).1 (generate M.tag e).2) c ↔
        Below (least (api M d.scope τ) (args (bare d.scope) τ)
          (generate M.tag e).1 (generate M.tag e).2) c from all c
    apply (exactAt τ).mpr
    intro b h
    refine .trans (offered d.scope b _ (tags b ((needAt b).mp h))) ?_
    apply (minimum M d.scope node τ).2
    exact (exactValue_le _ _ closed node.lt _).mp (.refl _)
  · intro all
    have caps := (public_iff M e δ cut left right units ok source decls empty).mpr
      (fun τ c _ => all τ c)
    refine ⟨caps,?_⟩
    have bottom (xs : Limits) : Satisfies xs (zero n) := fun _ _ _ => .bottom _
    have agree := (exactAt (zero n)).mp (fun c => by
      have h := all (zero n) c
      rw [queryAt,claims_iff ok,← readAt,and_iff_right (bottom _),and_iff_right (bottom _)] at h
      exact h.symm)
    intro b h
    have le := agree b ((needAt b).mpr h)
    have fixedAt := (minimum M d.scope node (zero n)).1
    have included := (exactValue_le _ _ closed node.lt _).mpr fixedAt
    exact (observes (n := n) d.scope b _).mp
      (StructuralBase.scalar_preserved (.trans le included) b rfl)


/-- Individual requirement records give the same domain by pulling
back along actual Rust value paths, including branch joins. -/
theorem direct_query (events : Limits) (verified : direct d units events)
    (τ : Parameters n) (c : Computation n) (pub : Public c.1) :
    query M e δ cut left right d units τ c ↔
      Satisfies (demanded d events) τ ∧ Below (d.publicResult.meaning (bare d.scope) τ) c := by
  have usesAt := ((direct_iff M e units events source).mp verified).2
  rw [public_query M e δ cut left right units ok source decls empty τ c pub]
  simp only [Satisfies,usesAt,demanded_iff]

omit ok source decls empty

/-- Concrete strict inputs named in binder order. The scalar query
language also admits finite rows of raw requests. Other queries use
the relational theorems, including the infinite signed-row case. -/
structure Question where
  inputs : Limits
  result : Lower
  requests : List Op

namespace Question

def bound (q : Question) (x : Nat) := (q.inputs.lookup x).getD Lower.empty

def arguments (q : Question) : Parameters n :=
  fun x => (scalar (q.bound x), InfiniteRowHygiene.emptyRow)

def candidate (q : Question) : Computation n :=
  (scalar q.result,fun o => ∃ k ∈ q.requests, o = Directed.raw k)

def valid (q : Question) (d : Trial) :=
  decide (q.inputs.map Prod.fst = d.formals.map Prod.fst) &&
    q.inputs.all (fun p => supported p.2) && supported q.result

def answer (q : Question) (d : Trial) :=
  q.valid d &&
    d.formals.all (fun p => p.2.all (subset (q.bound p.1))) &&
    d.publicResult.names.all (fun x => subset (q.bound x) q.result) &&
    subset d.publicResult.lower q.result &&
    d.publicResult.requests.all (fun k => decide (k ∈ q.requests))

private theorem in_domain (q : Question) (p : Nat × Option Lower) :
    p.2.all (subset (q.bound p.1)) ↔ Subtype Included (q.arguments p.1).1
      (input (n := n) q.arguments p.1 p.2) := by
  obtain ⟨x,_ | b⟩ := p
  · exact ⟨fun _ => .refl _,fun _ => rfl⟩
  · rw [input_ge,and_iff_right (Subtype.refl _)]
    exact (subset_iff _ _).trans (output_inclusion (zero n) _ _).symm

private theorem at_result (q : Question) (x : Nat) :
    subset (q.bound x) q.result ↔
      Subtype Included (argument (bare d.scope) q.arguments x).1 (q.candidate (n := n)).1 := by
  rw [argument,bare_cap,input]
  exact (subset_iff _ _).trans (output_inclusion (zero n) _ _).symm

theorem answer_iff (q : Question) (d : Trial) :
    q.answer d ↔ q.valid d ∧ claims d (q.arguments (n := n)) q.candidate := by
  have key : Included (d.publicResult.meaning (bare d.scope) q.arguments).2
      (q.candidate (n := n)).2 ↔ ∀ k ∈ d.publicResult.requests, k ∈ q.requests := by
    constructor
    · intro h k mem
      obtain ⟨j,hit,eq⟩ := h _ ⟨k,mem,rfl⟩
      have same : k = j := congrArg Directed.Occurrence.key eq
      exact same.symm ▸ hit
    · rintro h o ⟨k,mem,rfl⟩
      exact ⟨k,h k mem,rfl⟩
  unfold claims Below
  rw [key,Output.meaning,output_le]
  simp only [answer,Bool.and_eq_true,List.all_eq_true,in_domain (n := n),at_result (d := d) (n := n),
    decide_eq_true_eq,and_assoc,subset_iff,candidate,scalar,base_le_output]

include ok source decls empty

/-- The executable answer consults just the public formal and result
types. It agrees with the independent query for every valid question. -/
theorem correct (caps : maximal d units) (q : Question) :
    q.answer d ↔ q.valid d ∧
      query M e δ cut left right d units (q.arguments (n := n)) q.candidate := by
  rw [answer_iff,(public_iff M e δ cut left right units ok source decls empty).mp caps
    _ _ (public_scalar q.result)]

end Question

include ok source decls empty

/-- The same publication and start state serve *all* public candidates
for the queried arguments. A typed environment is needed here only for
running the client, never for either direction of `public_iff`. -/
theorem execution (caps : maximal d units) (τ : Parameters n)
    (legal : ∀ p ∈ d.formals, Subtype Included (τ p.1).1 (input τ p.1 p.2))
    (before after : List (ArrowPackets.Session.Call n Op Atom Symbols))
    (env : ArrowPackets.Link.Jobs n Op Atom)
    (given : Given δ (assignment (bare d.scope) τ) M (protocol M) (frame d.scope n Atom) env) :
    let σ := assignment (bare d.scope) τ
    let user := client (frame d.scope n Atom) e
    let ty := d.publicResult.meaning (bare d.scope) τ
    ∃ published start,
      compile δ M (protocol M) user cut (before.map ArrowPackets.Session.Call.query)
        (after.map ArrowPackets.Session.Call.query) = some published ∧
      ArrowPackets.Assurance.run δ user σ env before after = some start ∧
      (∀ c : Computation n, Public c.1 →
        (QualifiedExecution.Instance δ published σ c ↔ Below ty c)) ∧
      ∀ last, ArrowPackets.Walk M ((protocol M).eval σ.outer) start last →
        ∀ c : Computation n, Public c.1 → Below ty c →
          ArrowPackets.Typed M ((protocol M).eval σ.outer) c last := by
  let ctx := frame d.scope n Atom
  let σ := assignment (bare d.scope) τ
  have lib : Library δ σ M (protocol M) ctx :=
    (no_methods δ σ M _ ctx rfl rfl rfl).mpr (by simp [empty])
  have slots : contextTypes δ σ ctx = args (bare d.scope) τ := by
    simp [ctx,σ,contextTypes,frame,lexical,args,instantiate,assignment,Function.comp_def,bare]
  have formal := legal
  rw [public_header ok,← displayed_iff,← (maximal_iff M e units source).mp caps τ,
    constraints,append] at formal
  have ready := (uses_iff M d.scope τ e (inspected_graph M τ e ok source).1).mpr formal.2
  obtain ⟨_,_,published,built,safe,_⟩ :=
    Source.execute δ σ M (protocol M) ctx e cut env before after decls lib given (slots.symm ▸ ready)
  obtain ⟨start,run,_,typed⟩ := safe.safe
  dsimp only [ctx] at built
  have family (c : Computation n) (pub : Public c.1) :
      QualifiedExecution.Instance δ published σ c ↔
      Below (d.publicResult.meaning (bare d.scope) τ) c := by
    have h := (public_iff M e δ cut (before.map ArrowPackets.Session.Call.query)
      (after.map ArrowPackets.Session.Call.query) units ok source decls empty).mp caps τ c pub
    simp only [query,claims,and_iff_right legal,and_iff_right formal.1] at h
    simpa [Admits,built] using h
  exact ⟨published,start,built,run,family,fun last path c pub bound =>
    (typed last path).2 c ((family c pub).mpr bound)⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay
