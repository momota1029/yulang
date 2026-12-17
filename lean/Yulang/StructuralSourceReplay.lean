import Yulang.StructuralSourceScheme

/-!
Replay the strict, scalar-signature fragment of script row inference.
The three inputs are a resolved client and catalog, solved
Rust value and row graphs, and the public arrow spine. The generated
graphs have different vertices from the Rust graphs. Compare their
observable inputs, lower bounds and requests by reachability.

Input caps come from the measured ports. Check their agreement with
the public domains and sufficiency at every use. Maximality of the
domains, extraction from Rust syntax and runtime casts are outside
this check. Request membership concerns the row, not send counts.
-/
namespace Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay

open Call (Op)
open Region (Lower)
open InfiniteRowHygiene (Included emptyRow)
open StructuralBase (Subtype)
open ArrowPackets (Machine Program)
open PortProjection (visit visit_exact)

private def number : List (List Nat) → Nat → BoundaryCut.Rows
  | [], _ => []
  | xs :: rest, k => (k,xs) :: number rest (k+1)

private theorem numbered (xss : List (List Nat)) (i k : Nat) :
    BoundaryCut.row (number xss k) (k+i) = xss[i]?.getD [] := by
  induction xss generalizing i k with
  | nil => simp [number,BoundaryCut.row]
  | cons xs rest ih =>
    cases i with
    | zero => simp [BoundaryCut.row,number]
    | succ i =>
      have ne : k+i.succ ≠ k := by omega
      have eq : k+i.succ = k+1+i := by omega
      simp [BoundaryCut.row,number,List.lookup,beq_eq_false_iff_ne.mpr ne]
      rw [eq]
      exact ih i (k+1)

def scan (xs : List (List Nat)) (i : Nat) := visit (number xs 0) i

theorem scan_iff (xs : List (List Nat)) (i j : Nat) :
    j ∈ scan xs i ↔ Path xs.toArray i j := by
  have same : BoundaryCut.row (number xs 0) = SccProjection.next xs.toArray := by
    funext k
    simpa [SccProjection.next] using numbered xs k 0
  rw [scan,visit_exact,same]
  constructor
  · intro h
    induction h with
    | seed mem => cases List.mem_singleton.mp mem; exact .start
    | step _ edge ih => exact .step ih edge
  · intro path
    induction path with
    | start => exact .seed (.head _)
    | step _ edge ih => exact .step ih edge

def seen (g : Net) (edges : Node → List Nat) (i : Nat) :=
  scan (g.toList.map edges) i

private theorem seen_iff (g : Net) (edges : Node → List Nat) (i j : Nat) :
    j ∈ seen g edges i ↔ Path (g.map edges) i j := by
  rw [seen,scan_iff,← Array.toList_map,Array.toArray_toList]

structure Scope where
  inputs : List (Nat × Option Lower)
  signatures : List (Op × Lower × Lower)

def Scope.formal (s : Scope) (i : Nat) := s.inputs[i]?.map Prod.fst
def Scope.cap (s : Scope) (i : Nat) := (s.inputs.lookup i).join
def Scope.signature (s : Scope) (k : Op) :=
  (s.signatures.lookup k).getD (Lower.empty,Lower.empty)

/-- A signature reply contributes a concrete lower bound. A variable
contributes its original public name, independent of the graph index. -/
def variableAt (s : Scope) : Option Node → Option Nat
  | some (.var x) => s.formal x
  | _ => none

def lowerAt (s : Scope) : Option Node → Lower
  | some (.lit b) => mask b
  | some (.ask k _) => (s.signature k).2
  | _ => Lower.empty

def keyAt : Option Node → Option Op
  | some (.ask k _) => some k
  | _ => none

def merge (f : Nat → Lower) (ids : List Nat) :=
  ids.foldr (fun i b => (f i).join b) Lower.empty

private theorem merged (f : Nat → Lower) (ids : List Nat) (t : Lower.Tag) :
    (merge f ids).Has t ↔ ∃ j ∈ ids, (f j).Has t := by
  induction ids with
  | nil => simp [merge,Lower.has_empty]
  | cons x xs ih => rw [merge,List.foldr_cons,← merge,Lower.has_join,ih]; simp

structure Output where
  names : List Nat
  lower : Lower
  requests : List Op

def derived (s : Scope) (g : Net) (i : Nat) : Output :=
  let vs := seen g Node.values i
  let rs := seen g Node.rows i
  ⟨vs.filterMap (fun j => variableAt s g.toList[j]?),
    merge (fun j => lowerAt s g.toList[j]?) vs,
    rs.filterMap (fun j => keyAt g.toList[j]?)⟩

private def sameSet {α : Type} [DecidableEq α] (xs ys : List α) :=
  xs.all (fun x => decide (x ∈ ys)) && ys.all (fun y => decide (y ∈ xs))

private theorem same_iff {α : Type} [DecidableEq α] (xs ys : List α) :
    sameSet xs ys ↔ ∀ x, x ∈ xs ↔ x ∈ ys := by
  simp only [sameSet,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq]
  exact ⟨fun h x => ⟨h.1 x,h.2 x⟩,fun h => ⟨fun x => (h x).mp,fun x => (h x).mpr⟩⟩

def same (a b : Output) :=
  sameSet a.names b.names && decide (a.lower = b.lower) && sameSet a.requests b.requests

/-- Independent measurements of the ports and row edges before the
public signature is assembled. Extra vertices are allowed. -/
structure Graphs where
  before : List (List Nat)
  bounds : List Lower
  value : Nat
  rows : List (List Nat)
  ops : List (Nat × Op)
  row : Nat
  masked : List Op

def measured (s : Scope) (m : Graphs) : Output :=
  let vs := scan m.before m.value
  let rs := scan m.rows m.row
  ⟨(s.inputs.map Prod.fst).filter vs.contains,
    merge (fun i => m.bounds[i]?.getD Lower.empty) vs,
    (m.ops.filter fun p => rs.contains p.1).map Prod.snd⟩

private def containsTag (x : Lower) : Inference.Base → Bool
  | .int => (Lower.downward x.scalars).getLsbD 0
  | .bool => (Lower.downward x.scalars).getLsbD 1
  | .str => (Lower.downward x.scalars).getLsbD 2
  | .rat => (Lower.downward x.scalars).getLsbD 3
  | .float => (Lower.downward x.scalars).getLsbD 4
  | .unit => x.unit

private theorem contains_iff (x : Lower) (b : Inference.Base) :
    containsTag x b ↔ x.Has (tag b) := by cases b <;> rfl

def subset (x y : Lower) :=
  ([.int,.bool,.str,.unit,.rat,.float] : List Inference.Base).all fun b =>
    !containsTag x b || containsTag y b

private theorem subset_iff (x y : Lower) : subset x y ↔ ∀ b, x.Has (tag b) → y.Has (tag b) := by
  unfold subset
  rw [List.all_eq_true]
  have atBase b : (!containsTag x b || containsTag y b) = true ↔
      (x.Has (tag b) → y.Has (tag b)) := by
    rw [← contains_iff,← contains_iff]; cases containsTag x b <;> simp
  exact ⟨fun all b => (atBase b).mp (all b (by cases b <;> simp)),
    fun bnd b _ => (atBase b).mpr (bnd b)⟩

def fits (s : Scope) (g : Net) (j : Nat) (upper : Lower) :=
  (seen g Node.values j).all fun i =>
    match g.toList[i]? with
    | some (.var x) => ((s.formal x).bind s.cap).any (fun lo => subset lo upper)
    | node => subset (lowerAt s node) upper

def accepts (s : Scope) (g : Net) : Node → Bool
  | .var x => (s.formal x).isSome
  | .ask k j => (s.signatures.lookup k).isSome && fits s g j (s.signature k).1
  | .branch j _ _ => fits s g j (mask .bool)
  | .lit _ => true

structure Trial where
  scope : Scope
  term : ArrowPackets.Term 0 Op Inference.Base
  graph : Graphs
  formals : List (Nat × Option Lower)
  publicResult : Output

def conforms (d : Trial) : Bool :=
  let s := d.scope
  let m := d.graph
  let a := d.publicResult
  decide (d.formals = s.inputs) && decide ((s.inputs.map Prod.fst).Nodup) &&
    decide ((s.signatures.map Prod.fst).Nodup) &&
    s.signatures.all (fun e => supported e.2.1 && supported e.2.2) &&
    s.inputs.all (fun e => decide (e.1 < m.before.length) && e.2.all supported) &&
    decide (a.names.Pairwise (· < ·)) && decide a.requests.Nodup && supported a.lower &&
    decide (m.bounds.length = m.before.length) && decide (m.value < m.before.length) &&
    decide (m.row < m.rows.length) &&
    (m.before.flatten.all fun j => decide (j < m.before.length)) &&
    (m.rows.flatten.all fun j => decide (j < m.rows.length)) &&
    (m.ops.all fun e => decide (e.1 < m.rows.length) && decide (e.2 ∉ m.masked))

def check (d : Trial) : Bool :=
  match inspect id (.finish d.term) with
  | none => false
  | some (g,i) =>
    conforms d && same (measured d.scope d.graph) d.publicResult &&
      g.toList.all (accepts d.scope g) && same (derived d.scope g i) d.publicResult

variable {d : Trial}

theorem checked (ok : check d) :
    ∃ g i, inspect id (.finish d.term) = some (g,i) ∧ conforms d ∧
      same (measured d.scope d.graph) d.publicResult ∧
      g.toList.all (accepts d.scope g) ∧ same (derived d.scope g i) d.publicResult := by
  unfold check at ok
  split at ok
  · contradiction
  · simp only [Bool.and_eq_true] at ok
    exact ⟨_,_,‹_›,ok.1.1.1,ok.1.1.2,ok.1.2,ok.2⟩

/-- Accepted evidence always determines a client, even before choosing
runtime literals with the recorded tags. -/
theorem resolved (ok : check d) :
    ∃ e : Expr Inference.Base, d.term = e.term ∧
      inspect id (.finish d.term) = some (generate id e) := by
  obtain ⟨_,_,built,_⟩ := checked ok
  rw [inspect] at built
  obtain ⟨e,found,_⟩ := Option.map_eq_some_iff.mp built
  exact ⟨e,(extract_iff _ _).mp found,by rw [inspect,found]; rfl⟩

theorem rust_paths (ok : check d) :
    let m := d.graph
    let a := d.publicResult
    (∀ x, x ∈ a.names ↔ x ∈ d.scope.inputs.map Prod.fst ∧ Path m.before.toArray m.value x) ∧
    (∀ t, a.lower.Has t ↔ ∃ j, Path m.before.toArray m.value j ∧
      (m.bounds[j]?.getD Lower.empty).Has t) ∧
    (∀ k, k ∈ a.requests ↔ ∃ j, (j,k) ∈ m.ops ∧ Path m.rows.toArray m.row j) := by
  obtain ⟨_,_,_,_,same,_,_⟩ := checked ok
  simp only [Replay.same,Bool.and_eq_true,same_iff,decide_eq_true_eq] at same
  dsimp only
  refine ⟨fun x => (same.1.1 x).symm.trans ?_,fun t => ?_,fun k => (same.2 k).symm.trans ?_⟩
  · simp [measured,scan_iff]
  · rw [← same.1.2]
    simp [measured,merged,scan_iff]
  · simp [measured,scan_iff]

theorem unmasked (ok : check d) {k : Op} (mem : k ∈ d.publicResult.requests) :
    k ∉ d.graph.masked := by
  obtain ⟨_,_,_,h,_⟩ := checked ok
  obtain ⟨j,present,_⟩ := ((rust_paths ok).2.2 k).mp mem
  simp only [conforms,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  exact (h.2 (j,k) present).2

open RecursiveExecution (pureType)
open OperationPackets (Interface Protocol)
open DictionaryParameters (Assignment Decls ValidDecls)
open ArrowPackets
open ArrowPackets.Assurance (compile Admits)

abbrev Symbols := Nat ⊕ (Op × Bool)

variable {n : Nat} {Atom : Type} (M : Machine n Op Atom)

def protocol : Protocol Op Atom Symbols where
  describe a := .scalar (M.tag a)
  input k := .var (.inr (k,false))
  output k := .var (.inr (k,true))

variable (s : Scope) (ρ : Parameters n)

def argument (x : Nat) : Computation n := pureType (input ρ x (s.cap x))

def assignment : Assignment n Op Symbols where
  outer
    | .inl i => argument s ρ i
    | .inr (k,isResult) =>
      pureType (output ρ [] (if isResult then (s.signature k).2 else (s.signature k).1))
  nominal := .var
  visible := fun _ => false
  output := fun _ => .var 0
  row := fun _ => emptyRow

def frame (n : Nat) (A : Type) : Context n A Symbols :=
  ⟨s.inputs.map (fun p => .inl (.inl p.1)),[],[],fun _ => none,[]⟩

def args := s.inputs.map fun p => argument s ρ p.1

def api := (protocol M).eval (assignment s ρ).outer

def Output.meaning (a : Output) : Computation n :=
  (output (argument s ρ) a.names a.lower, fun o => ∃ k ∈ a.requests, o = Directed.raw k)

variable {g : Net} {i j : Nat}

private theorem at_variable (x : Nat) :
    (args s ρ)[x]? = (s.formal x).map (argument s ρ) := by
  simp [args,Scope.formal,Function.comp_def]

private theorem valueAt (j : Nat) (g : Net) (v : Value n) :
    ((g[j]?.any Node.named → Subtype Included (params (api M s ρ) (args s ρ) g j).1 v) ∧
      (∀ b, (Region.lower (g.map Node.lower) j).Has (tag b) →
        Subtype Included (.base b) v)) ↔
    ((∀ x, variableAt s g[j]? = some x → Subtype Included (argument s ρ x).1 v) ∧
      (∀ b, (lowerAt s g[j]?).Has (tag b) → Subtype Included (.base b) v)) := by
  simp only [params,Region.lower,Array.getElem?_map]
  cases g[j]? with
  | none => simp [variableAt,lowerAt]
  | some x =>
    cases x with
    | lit | branch => simp [variableAt,lowerAt,Node.named,Node.lower]
    | ask k _ =>
      have reply : (api M s ρ).output k = output ρ [] (s.signature k).2 := rfl
      simp [sourceAt,variableAt,lowerAt,Node.named,Node.lower,reply,output_le,Lower.has_empty]
    | var x =>
      rw [sourceAt,at_variable]
      cases eq : s.formal x <;> simp [eq,variableAt,lowerAt,Node.named,Node.lower,
        Lower.has_empty,StructuralBase.Subtype.bottom]

private theorem expanded (closed : Closed g) (lt : i < g.size) (v : Value n) :
    Subtype Included (projected (api M s ρ) (args s ρ) g i).1 v ↔
    Subtype Included ((derived s g i).meaning s ρ).1 v := by
  simp only [projected,Output.meaning,output_le,result_names,mem_ids closed.values lt
    Node.named (by intro x h; cases x <;> simp_all [Node.kept,Node.named]),
    result_mask closed lt,derived,List.mem_filterMap,merged,seen_iff,Array.getElem?_toList]
  constructor
  · rintro ⟨hvar,hlo⟩
    have localFacts (j) (path : Path (g.map Node.values) i j) :=
      (valueAt M s ρ j g v).mp ⟨fun name => hvar j ⟨path,name⟩,fun b h => hlo b ⟨j,path,h⟩⟩
    constructor
    · rintro x ⟨j,path,eq⟩
      exact (localFacts j path).1 x eq
    · rintro b ⟨j,path,h⟩
      exact (localFacts j path).2 b h
  · rintro ⟨hvar,hlo⟩
    have localFacts (j) (path : Path (g.map Node.values) i j) :=
      (valueAt M s ρ j g v).mpr ⟨fun x h => hvar x ⟨j,path,h⟩,fun b h => hlo b ⟨j,path,h⟩⟩
    constructor
    · rintro j ⟨path,hit⟩
      exact (localFacts j path).1 hit
    · rintro b ⟨j,path,h⟩
      exact (localFacts j path).2 b h

private theorem effectsAt (j : Nat) (g : Net) (r : Row n) :
    Included (sourceAt (api M s ρ) (args s ρ) g[j]?).2 r ↔
      ∀ k, keyAt g[j]? = some k → r (Directed.raw k) := by
  cases g[j]? with
  | none => exact ⟨by simp [keyAt],fun _ _ h => False.elim h⟩
  | some x =>
    cases x with
    | lit | branch => exact ⟨by simp [keyAt],fun _ _ h => False.elim h⟩
    | var x =>
      rw [sourceAt,at_variable]
      cases s.formal x <;> exact ⟨by simp [keyAt],fun _ _ h => False.elim h⟩
    | ask k _ =>
      constructor
      · rintro h _ eq
        cases Option.some.inj (show some k = _ from eq)
        exact h _ rfl
      · rintro h o eq
        exact (show o = Directed.raw k from eq).symm ▸ h _ rfl

private theorem expanded_row (closed : Closed g) (lt : i < g.size) (r : Row n) :
    Included (projected (api M s ρ) (args s ρ) g i).2 r ↔
      Included ((derived s g i).meaning s ρ).2 r := by
  rw [projected,effects_le _ _ closed lt]
  constructor
  · rintro h o ⟨k,mem,rfl⟩
    simp only [derived,List.mem_filterMap,seen_iff,Array.getElem?_toList] at mem
    obtain ⟨j,path,eq⟩ := mem
    exact (effectsAt M s ρ j g r).mp (h j path) k eq
  · intro h j path
    apply (effectsAt M s ρ j g r).mpr
    intro k eq
    apply h
    exact ⟨k,List.mem_filterMap.mpr ⟨j,(seen_iff _ _ _ _).mpr path,
      by simpa using eq⟩,rfl⟩

theorem equivalent {a : Output} (closed : Closed g) (lt : i < g.size)
    (matchesResult : same (derived s g i) a) (c : Computation n) :
    Below (projected (api M s ρ) (args s ρ) g i) c ↔ Below (a.meaning s ρ) c := by
  simp only [same,Bool.and_eq_true,same_iff,decide_eq_true_eq] at matchesResult
  rw [Below,Below,expanded M s ρ closed lt,expanded_row M s ρ closed lt]
  simp only [Output.meaning,output_le,matchesResult.1.1,matchesResult.1.2,matchesResult.2]

private theorem var_limit {x : Nat} {bound : Lower}
    (h : ((s.formal x).bind s.cap).any fun lo => subset lo bound) :
    Subtype Included (sourceAt (api M s ρ) (args s ρ) (some (.var x))).1 (output ρ [] bound) := by
  rw [sourceAt,at_variable]
  cases found : s.formal x with
  | none => simp [found] at h
  | some name =>
    simp only [found,Option.bind_some] at h
    change Subtype Included (input ρ name (s.cap name)) _
    cases eq : s.cap name with
    | none => simp [eq] at h
    | some lo =>
      rw [eq] at h
      exact .trans (.interRight _ _) ((output_inclusion ρ lo bound).mpr ((subset_iff _ _).mp h))

private theorem fits_values {bound : Lower} (ok : fits s g i bound) :
    Values (api M s ρ) (args s ρ) g i (output ρ [] bound) := by
  intro j path
  have h := List.all_eq_true.mp ok j ((seen_iff _ _ _ _).mpr path)
  simp only [Array.getElem?_toList] at h
  cases eq : g[j]? with
  | none => exact .bottom _
  | some node =>
    rw [eq] at h
    cases node with
    | branch => exact .bottom _
    | var x => exact var_limit M s ρ h
    | ask k _ => exact (output_inclusion ρ (s.signature k).2 bound).mpr ((subset_iff _ _).mp h)
    | lit b =>
      have present : (mask b).Has (tag b) := by cases b <;> rfl
      exact (base_le_output ρ bound b).mpr ((subset_iff (mask b) bound).mp h b present)

theorem ready (closed : Closed g) (ok : g.toList.all (accepts s g)) :
    Ready (api M s ρ) (args s ρ) g := by
  intro r mem
  obtain ⟨x,present,eq⟩ := List.mem_filterMap.mp mem
  have h := List.all_eq_true.mp ok x present
  obtain ⟨i,lt,rfl⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp present)
  have child := closed (Array.getElem?_eq_getElem lt)
  cases cell : g[i] with
  | lit => simp [cell,requirement] at eq
  | var j =>
    rw [cell] at eq h
    cases eq
    simpa [accepts,Scope.formal,Holds,args] using h
  | branch j _ _ =>
    rw [cell] at eq h child
    cases eq
    exact (exactValue_le _ _ closed (child j (.head _)) _).mpr
      (fits_values M s ρ (bound := mask .bool) h)
  | ask k j =>
    rw [cell] at eq h child
    cases eq
    exact (exactValue_le _ _ closed (child j (.head _)) _).mpr
      (fits_values M s ρ (bound := (s.signature k).1) (Bool.and_eq_true_iff.mp h).2)

/-- Replacing literal payloads by their representation tags commutes
with graph generation. The machine need not identify equal-tag values. -/
def tagged (label : Atom → Inference.Base) : Expr Atom → Expr Inference.Base
  | .lit x => .lit (label x)
  | .var i => .var i
  | .ask k e => .ask k (tagged label e)
  | .branch c x y => .branch (tagged label c) (tagged label x) (tagged label y)

theorem generated_tags (label : Atom → Inference.Base) (e : Expr Atom) (net : Net) :
    emit id (tagged label e) net = emit label e net := by
  induction e generalizing net <;> simp only [tagged,emit,id_eq, *]

variable (e : Expr Atom)

def Realizes (d : Trial) := d.term = (tagged M.tag e).term

theorem inspected_graph (ok : check d) (source : Realizes M e d) :
    let (net,root) := generate M.tag e
    Ready (api M d.scope ρ) (args d.scope ρ) net ∧
    ∀ c, Below (projected (api M d.scope ρ) (args d.scope ρ) net root) c ↔
      Below (d.publicResult.meaning d.scope ρ) c := by
  obtain ⟨g,i,built,_,_,inputs,read⟩ := checked ok
  unfold Realizes at source
  rw [inspect,source,extracted,Option.map_some,generate,generated_tags,Option.some.injEq] at built
  have equal : generate M.tag e = (g,i) := built
  obtain ⟨closed,atRoot⟩ := generate_ok M.tag e
  rw [equal] at closed atRoot ⊢
  exact ⟨ready M d.scope ρ closed inputs,equivalent M d.scope ρ closed atRoot.lt read⟩

private theorem context_eq (δ : Decls n Op Atom) :
    contextTypes δ (assignment s ρ) (frame s n Atom) = args s ρ := by
  simp [contextTypes,frame,lexical,args,instantiate,assignment,Function.comp_def]

variable (δ : Decls n Op Atom) (cut : Nat) (left right : List (Session.Client n Op Atom Symbols))

theorem scheme (ok : check d) (source : Realizes M e d) (decls : ValidDecls δ)
    (empty : δ.library.cores = []) :
    let (net,root) := generate M.tag e
    let publicType := d.publicResult.meaning d.scope ρ
    let published := compile δ M (protocol M) (client (frame d.scope n Atom) e) cut left right
    let instanceAt := Admits δ (assignment d.scope ρ) published
    instanceAt publicType ∧
    ((∀ c, instanceAt c ↔ Below publicType c) ↔
      ∀ b, (result net root).2.Has (tag b) →
        Subtype Included (.base b)
          (exactValue (api M d.scope ρ) (args d.scope ρ) net root)) := by
  dsimp only
  obtain ⟨inputChecks,eq⟩ := inspected_graph M ρ e ok source
  let ctx := frame d.scope n Atom
  let σ := assignment d.scope ρ
  let p := protocol M
  have lib : Library δ σ M p ctx :=
    (no_methods δ σ M p ctx rfl rfl rfl).mpr (by simp [empty])
  have context : contextTypes δ σ ctx = args d.scope ρ := context_eq _ _ _
  have inputs : Ready (p.eval σ.outer) (contextTypes δ σ ctx) (generate M.tag e).1 :=
    context.symm ▸ inputChecks
  constructor
  · have answer := instances δ σ M p ctx e cut left right decls
      (d.publicResult.meaning d.scope ρ)
    obtain ⟨closed,atRoot⟩ := generate_ok M.tag e
    have upper := (eq _).mpr (show Below (d.publicResult.meaning d.scope ρ) _ from
      ⟨.refl _,fun _ h => h⟩)
    have lower := widened (api M d.scope ρ) (args d.scope ρ) closed atRoot.lt
    apply answer.mpr
    refine ⟨lib,inputs,?_⟩
    rw [context]
    exact ⟨.trans lower.1 upper.1,fun o h => upper.2 o (lower.2 o h)⟩
  · have exactCases := all_instances δ σ M p ctx e cut left right decls lib inputs
    dsimp only at exactCases
    rw [context] at exactCases
    refine Iff.trans ?_ exactCases
    apply forall_congr'
    intro c
    exact iff_congr Iff.rfl (eq c).symm

/-- The measured public result is a simultaneous instance along every
response path. The source equality concerns just the syntax and literal
tags. No assumption about the answer, graph or proof of typing is used. -/
theorem execute (ok : check d) (source : Realizes M e d) (decls : ValidDecls δ)
    (empty : δ.library.cores = []) (before after : List (Session.Call n Op Atom Symbols))
    (env : Link.Jobs n Op Atom)
    (given : Given δ (assignment d.scope ρ) M (protocol M) (frame d.scope n Atom) env) :
    let σ := assignment d.scope ρ
    let clientSource := client (frame d.scope n Atom) e
    let measuredType := d.publicResult.meaning d.scope ρ
    ∃ published start,
      compile δ M (protocol M) clientSource cut (before.map Session.Call.query)
        (after.map Session.Call.query) = some published ∧
      QualifiedExecution.Instance δ published σ measuredType ∧
      ArrowPackets.Assurance.run δ clientSource σ env before after = some start ∧
      ∀ last, Walk M ((protocol M).eval σ.outer) start last →
        Typed M ((protocol M).eval σ.outer) measuredType last ∧
        ∀ c, QualifiedExecution.Instance δ published σ c →
          Typed M ((protocol M).eval σ.outer) c last := by
  let ctx := frame d.scope n Atom
  let σ := assignment d.scope ρ
  let p := protocol M
  have lib : Library δ σ M p ctx :=
    (no_methods δ σ M p ctx rfl rfl rfl).mpr (by simp [empty])
  have checks := (inspected_graph M ρ e ok source).1
  have context : contextTypes δ σ ctx = args d.scope ρ := context_eq _ _ _
  obtain ⟨_,_,pub,built,guarantee,_⟩ :=
    Source.execute δ σ M p ctx e cut env before after decls lib given (context.symm ▸ checks)
  obtain ⟨s,actual,isInstance⟩ :=
    (scheme M ρ e δ cut (before.map Session.Call.query) (after.map Session.Call.query)
      ok source decls empty).1
  cases Option.some.inj (actual.symm.trans built)
  obtain ⟨start,run,_,path⟩ := guarantee.safe
  exact ⟨_,start,built,isInstance,run,fun last walk =>
    ⟨(path last walk).2 _ isInstance,(path last walk).2⟩⟩

end Yulang.UnifiedInference.SccProjection.Structural.Core.Source.Replay
