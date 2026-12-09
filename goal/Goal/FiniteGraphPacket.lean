import Goal.Lexical
import Goal.MonomorphicCtor
import Goal.RecordOrder
import Goal.CloseWrittenType
import Goal.FiniteLowerGraph
import Goal.PolarView
import Goal.SubtypeWitness
import Goal.ProjectionGraph

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteGraphPacket

open CloseWrittenType FiniteLowerGraph

inductive Clause (n : Nat) where
  | link (sourceNamed targetNamed : Fin n)
  | seed (slot : Fin n) (type : MonoTy)
  | ceiling (slot : Fin n) (type : MonoTy)
  | demand (slot : Fin n) (type : Demand)

def Clause.holds {n : Nat} (a : Fin n → MonoTy) : Clause n → Prop
  | .link i j => Subtype (a i) (a j)
  | .seed i t => Subtype t (a i)
  | .ceiling i t => Subtype (a i) t
  | .demand i t => Accepts CastTable.empty (a i) t

def decode {n : Nat} : Bound (Fin n) → Option (Clause n)
  | .subtype p q =>
    match paramName p,paramName q with
    | some i,some j => some (.link i j)
    | some i,none => (close q).map (.ceiling i)
    | none,some j => (close p).map (.seed j)
    | none,none => none
  | .accepts p d =>
    (paramName p).bind (fun i => (close d).map (.demand i))

theorem decoded_iff {n : Nat} (b : Bound (Fin n)) (c : Clause n)
    (seen : decode b = some c) (a : (p : Polarity) → Fin n → Ty Empty p) :
    Apply.Holds a b ↔ c.holds (a .producer) := by
  cases b with
  | subtype p q =>
    cases sourceNamed : paramName p <;> cases targetNamed : paramName q
    · simp [decode,sourceNamed,targetNamed] at seen
    · rename_i j
      have dst := referenced_parameter q j targetNamed
      cases ground : close p with
      | none => simp [decode,sourceNamed,targetNamed,ground] at seen
      | some u =>
        have eq : Clause.seed j u = c := by simpa [decode,sourceNamed,targetNamed,ground] using seen
        subst c
        simp [Apply.Holds,Clause.holds,dst,closed_subst p u ground a,Ty.subst]
    · rename_i i
      have src := referenced_parameter p i sourceNamed
      cases ground : close q with
      | none => simp [decode,sourceNamed,targetNamed,ground] at seen
      | some u =>
        have eq : Clause.ceiling i u = c := by simpa [decode,sourceNamed,targetNamed,ground] using seen
        subst c
        simp [Apply.Holds,Clause.holds,src,closed_subst q u ground a,Ty.subst]
    · rename_i i j
      have src := referenced_parameter p i sourceNamed
      have dst := referenced_parameter q j targetNamed
      have eq : Clause.link i j = c := by simpa [decode,sourceNamed,targetNamed] using seen
      subst c
      simp [Apply.Holds,Clause.holds,src,dst,Ty.subst]
  | accepts p d =>
    cases sourceNamed : paramName p
    · simp [decode,sourceNamed] at seen
    · rename_i i
      have src := referenced_parameter p i sourceNamed
      cases ground : close d with
      | none => simp [decode,sourceNamed,ground] at seen
      | some u =>
        have eq : Clause.demand i u = c := by simpa [decode,sourceNamed,ground] using seen
        subst c
        simp [Apply.Holds,Clause.holds,src,closed_subst d u ground a,Ty.subst]

def compile {n : Nat} : List (Clause n) → Problem n
  | [] => ⟨[],[],[],[]⟩
  | c::cs =>
    let p := compile cs
    match c with
    | .link i j => {p with links := (i,j)::p.links}
    | .seed i t => {p with lower := (i,t)::p.lower}
    | .ceiling i t => {p with upper := (i,t)::p.upper}
    | .demand i t => {p with demands := (i,t)::p.demands}

private theorem model_parts {n : Nat} (p : Problem n) (a : Fin n → MonoTy) :
    Model p a ↔
      (∀ e ∈ p.links, Subtype (a e.1) (a e.2)) ∧
      (∀ e ∈ p.lower, Subtype e.2 (a e.1)) ∧
      (∀ e ∈ p.upper, Subtype (a e.1) e.2) ∧
      (∀ e ∈ p.demands, Accepts CastTable.empty (a e.1) e.2) :=
  ⟨fun z => ⟨z.link,z.seed,z.ceiling,z.need⟩,fun ⟨l,s,c,d⟩ => ⟨l,s,c,d⟩⟩

private theorem all_cons {α : Type} (R : α → Prop) (x : α) (xs : List α) :
    (∀ t ∈ x::xs, R t) ↔ R x ∧ ∀ t ∈ xs, R t := by
  constructor
  · intro all
    exact ⟨all _ List.mem_cons_self,fun _ mem => all _ (List.mem_cons_of_mem _ mem)⟩
  · rintro ⟨head,tail⟩ t used
    exact (List.mem_cons.mp used).elim (fun same => same ▸ head) (tail t)

theorem compiled_iff {n : Nat} (clauses : List (Clause n)) (a : Fin n → MonoTy) :
    Model (compile clauses) a ↔ ∀ c ∈ clauses, c.holds a := by
  induction clauses with
  | nil => simp [model_parts,compile]
  | cons h tail ih =>
    rw [all_cons,← ih,model_parts (compile tail)]
    cases h <;> simp only [compile,model_parts,all_cons,Clause.holds]
    · exact ⟨fun ⟨⟨first,l⟩,s,c,d⟩ => ⟨first,l,s,c,d⟩,
        fun ⟨first,l,s,c,d⟩ => ⟨⟨first,l⟩,s,c,d⟩⟩
    · exact ⟨fun ⟨l,⟨first,s⟩,c,d⟩ => ⟨first,l,s,c,d⟩,
        fun ⟨first,l,s,c,d⟩ => ⟨l,⟨first,s⟩,c,d⟩⟩
    · exact ⟨fun ⟨l,s,⟨first,c⟩,d⟩ => ⟨first,l,s,c,d⟩,
        fun ⟨first,l,s,c,d⟩ => ⟨l,s,⟨first,c⟩,d⟩⟩
    · exact ⟨fun ⟨l,s,c,first,d⟩ => ⟨first,l,s,c,d⟩,
        fun ⟨first,l,s,c,d⟩ => ⟨l,s,c,first,d⟩⟩

def decodeList {n : Nat} : List (Bound (Fin n)) → Option (List (Clause n))
  | [] => some []
  | b::bs => do
    let c ← decode b
    let cs ← decodeList bs
    some (c::cs)

theorem decoded_list_iff {n : Nat} (bounds : List (Bound (Fin n))) (clauses : List (Clause n))
    (seen : decodeList bounds = some clauses)
    (a : (p : Polarity) → Fin n → Ty Empty p) :
    (∀ b ∈ bounds, Apply.Holds a b) ↔ ∀ c ∈ clauses, c.holds (a .producer) := by
  induction bounds generalizing clauses with
  | nil =>
    have eq : [] = clauses := by simpa [decodeList] using seen
    subst clauses
    simp
  | cons b bs ih =>
    cases read : decode b with
    | none => simp [decodeList,read] at seen
    | some c =>
      cases rest : decodeList bs with
      | none => simp [decodeList,read,rest] at seen
      | some cs =>
        have equal : c::cs = clauses := by simpa [decodeList,read,rest] using seen
        subst clauses
        have tail := ih cs rest
        constructor
        · intro expected c' mem
          rcases List.mem_cons.mp mem with rfl | tailMem
          · exact (decoded_iff b c' read a).mp (expected b List.mem_cons_self)
          · exact tail.mp (fun q h => expected q (List.mem_cons_of_mem _ h)) _ tailMem
        · intro expected q mem
          rcases List.mem_cons.mp mem with rfl | tailMem
          · exact (decoded_iff q c read a).mpr (expected c List.mem_cons_self)
          · exact tail.mpr (fun c h => expected c (List.mem_cons_of_mem _ h)) _ tailMem

def check (scheme : Scheme) : Option Bool := do
  let clauses ← decodeList scheme.bounds
  FiniteLowerGraph.finish (compile clauses)

theorem positive_model (s : Scheme) (ok : check s = some true) : ∃ t, s.Instance t := by
  cases chosen : decodeList s.bounds with
  | none => simp [check,chosen] at ok
  | some clauses =>
    have decision : FiniteLowerGraph.decide (compile clauses) s.parameters = some true := by
      simpa [check,chosen,finish_eq] using ok
    unfold FiniteLowerGraph.decide at decision
    split at decision
    · rename_i verified
      obtain ⟨closedEnough,upper⟩ := Bool.and_eq_true_iff.mp verified
      have yes : FiniteLowerGraph.checks (compile clauses) s.parameters = true := Option.some.inj decision
      let a : (p : Polarity) → Fin s.parameters → Ty Empty p := fun mode i =>
        match mode with
        | .producer => least (compile clauses) s.parameters i
        | .demand => .never
      have model := accepted_model (compile clauses) s.parameters closedEnough yes
      have satisfies := (compiled_iff clauses _).mp model
      have written := (decoded_list_iff s.bounds clauses chosen a).mpr satisfies
      refine ⟨s.body.subst a,a,fun _ c k q _ => FunctionOrder.neverProbe c k q,?_,rfl⟩
      intro b mem
      cases b <;> exact written _ mem
    · contradiction

theorem negative_impossibility (s : Scheme) (no : check s = some false) : ¬ ∃ t, s.Instance t := by
  cases chosen : decodeList s.bounds with
  | none => simp [check,chosen] at no
  | some clauses =>
    have decision : FiniteLowerGraph.decide (compile clauses) s.parameters = some false := by
      simpa [check,chosen,finish_eq] using no
    rintro ⟨_,a,_,written,_⟩
    apply rejection_is_semantic _ _ decision
    refine ⟨a .producer,(compiled_iff clauses _).mpr ?_⟩
    apply (decoded_list_iff s.bounds clauses chosen a).mp
    intro b mem
    cases b <;> exact written _ mem

/-- Only syntax and a checker's stated fragment are tested here. In
particular this does not assume that an emitted packet has a model. -/
def supported (s : Scheme) : Bool :=
  (decodeList s.bounds).any (fun clauses => upperDecidable (compile clauses))

theorem supported_is_decision (s : Scheme) : (check s).isSome = supported s := by
  cases shape : decodeList s.bounds with
  | none => simp [check,supported,shape]
  | some clauses =>
    by_cases ready : upperDecidable (compile clauses) = true
    · simp [check,supported,shape,finish,ready]
    · simp [check,supported,shape,finish,ready]

theorem supported_check_complete (s : Scheme) (shape : supported s = true)
    (real : ∃ t, s.Instance t) : check s = some true := by
  cases answer : check s with
  | none =>
    have yes := supported_is_decision s
    simp [answer,shape] at yes
  | some result =>
    cases result
    · exact False.elim (negative_impossibility s answer real)
    · rfl

theorem supported_check_exact (s : Scheme) (shape : supported s = true) :
    check s = some true ↔ ∃ t, s.Instance t :=
  ⟨positive_model s,supported_check_complete s shape⟩

#print axioms decoded_iff
#print axioms positive_model
#print axioms negative_impossibility

end Yulang.Goal.FiniteGraphPacket

namespace Yulang.Goal.FiniteRecordNetwork

open CastExtension

abbrev Network (n : Nat) := Fin n → List (Nat × Fin n)

def HoldsEdges {n : Nat} (next : Network n) (a : Fin n → MonoTy) : Prop :=
  ∀ i label j, (label,j) ∈ next i → Subtype (a i) (.record (.cons label (a j) .nil))

local instance {n : Nat} : BEq (Fin n) :=
  ⟨fun a b => a.val == b.val⟩

local instance {n : Nat} : LawfulBEq (Fin n) where
  eq_of_beq h := Fin.ext (beq_iff_eq.mp h)
  rfl := by intro a; exact beq_self_eq_true a.val

abbrev Scope (n : Nat) := List (Fin n)

def Expanded {n : Nat} (next : Network n) (s : Scope n) : List (Nat × Fin n) :=
  s.flatMap next

def keys {n : Nat} (next : Network n) (s : Scope n) : List Nat :=
  ((Expanded next s).map Prod.fst).eraseDups

def targets {n : Nat} (next : Network n) (s : Scope n) (label : Nat) : Scope n :=
  ((Expanded next s).filterMap (fun e => if e.1 = label then some e.2 else none)).eraseDups

private theorem key_iff {n : Nat} (next : Network n) (s : Scope n) (l : Nat) :
    l ∈ keys next s ↔ ∃ j, (l,j) ∈ Expanded next s := by
  simp only [keys,List.mem_eraseDups,List.mem_map]
  constructor
  · rintro ⟨⟨f,j⟩,used,rfl⟩
    exact ⟨j,used⟩
  · rintro ⟨j,h⟩
    exact ⟨(l,j),h,rfl⟩

private theorem target_iff {n : Nat} (next : Network n) (s : Scope n) (l : Nat) (j : Fin n) :
    j ∈ targets next s l ↔ (l,j) ∈ Expanded next s := by
  simp only [targets,List.mem_eraseDups,List.mem_filterMap]
  constructor
  · rintro ⟨⟨f,i⟩,used,read⟩
    by_cases eq : f = l
    · subst f
      have same : i = j := by simpa using read
      subst i
      exact used
    · simp [eq] at read
  · intro h
    exact ⟨(l,j),h,by simp⟩

private def fields {p : Polarity} (pick : Nat → Ty Empty p) : List Nat → RecordTy Empty p
  | [] => .nil
  | l::ls => .cons l (pick l) (fields pick ls)

private theorem fields_read {p : Polarity} (pick : Nat → Ty Empty p) (ks : List Nat) (f : Nat) :
    fieldAt (fields pick ks) f = if f ∈ ks then some (pick f) else none := by
  induction ks with
  | nil => simp [fields,fieldAt]
  | cons l ls ih =>
    by_cases eq : l = f
    · subst l; simp [fields,fieldAt]
    · simp [fields,fieldAt,eq,Ne.symm eq,ih]

def build {n : Nat} (next : Network n) {p : Polarity} (cut : Ty Empty p) :
    Nat → Scope n → Ty Empty p
  | 0,_ => cut
  | k+1,s =>
    match keys next s with
    | [] => .any
    | ks@(_::_) => .record (fields (fun l => build next cut k (targets next s l)) ks)

abbrev required {n : Nat} (next : Network n) := build next (.any : Demand)
abbrev value {n : Nat} (next : Network n) := build next (.never : MonoTy)
abbrev demand {n : Nat} (next : Network n) := build next (.never : Demand)

private theorem value_same {n : Nat} (next : Network n) (fuel : Nat) (s : Scope n)
    (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (value next fuel s) ↔ q.holdsAt c k (demand next fuel s) := by
  induction fuel generalizing s q with
  | zero => cases k <;> cases q <;> rfl
  | succ fuel ih =>
    cases names : keys next s with
    | nil => cases k <;> cases q <;> simp [build,names,Probe.holdsAt,Probe.step]
    | cons f fs =>
      simp only [build,names]
      cases q <;> try (cases k <;> rfl)
      case field label q =>
        rw [holds_field,holds_field,fields_read,fields_read]
        by_cases there : label ∈ f::fs
        · simp [there,ih]
        · simp [there]

private theorem any_top (source : MonoTy) : Subtype source .any := by
  intro c d accepted k q seen
  have fromAny := accepted k q seen
  cases k <;> cases q <;> first | contradiction | exact triv _ _ _

private theorem value_sufficient {n : Nat} (next : Network n) (fuel : Nat) (s t : Scope n)
    (included : ∀ e ∈ Expanded next t, e ∈ Expanded next s) :
    Subtype (value next fuel s) (value next fuel t) ∧
    Subtype (value next fuel s) (value next (fuel+1) t) := by
  induction fuel generalizing s t with
  | zero => exact ⟨Order.subtype_refl _,Order.never_is_bottom _⟩
  | succ fuel ih =>
    cases there : keys next t with
    | nil =>
      have same : value next (fuel+1) t = .any := by simp [build,there]
      have further : value next (fuel+1+1) t = .any := by simp [build,there]
      rw [same,further]
      exact ⟨any_top _,any_top _⟩
    | cons f fs =>
      have hasLabel : f ∈ keys next t := by simp [there]
      obtain ⟨j,used⟩ := (key_iff next t f).mp hasLabel
      have here : f ∈ keys next s := (key_iff next s f).mpr ⟨j,included _ used⟩
      cases written : keys next s with
      | nil => simp [written] at here
      | cons l ls =>
        have fromS : value next (fuel+1) s = .record
            (fields (fun label => value next fuel (targets next s label)) (l::ls)) := by simp [build,written]
        have fromT : value next (fuel+1) t = .record
            (fields (fun label => value next fuel (targets next t label)) (f::fs)) := by simp [build,there]
        have moreT : value next (fuel+1+1) t = .record
            (fields (fun label => value next (fuel+1) (targets next t label)) (f::fs)) := by simp [build,there]
        rw [fromS,fromT,moreT]
        have comparable (label : Nat) (used : label ∈ f::fs) :
            label ∈ l::ls ∧
            Subtype (value next fuel (targets next s label)) (value next fuel (targets next t label)) ∧
            Subtype (value next fuel (targets next s label)) (value next (fuel+1) (targets next t label)) := by
          obtain ⟨dest,edge⟩ := (key_iff next t label).mp (there.symm ▸ used)
          have present := (key_iff next s label).mpr ⟨dest,included _ edge⟩
          refine ⟨written ▸ present,ih _ _ ?_⟩
          intro e observed
          obtain ⟨origin,accessible,prop⟩ := List.mem_flatMap.mp observed
          exact List.mem_flatMap.mpr
            ⟨origin,(target_iff next s label origin).mpr
              (included _ ((target_iff next t label origin).mp accessible)),prop⟩
        refine ⟨RecordOrder.covariant ?_,RecordOrder.covariant ?_⟩
        · intro label wanted found
          rw [fields_read] at found
          by_cases used : label ∈ f::fs
          · have eq : value next fuel (targets next t label) = wanted := by simpa [used] using found
            subst wanted
            have ⟨own,sub,_⟩ := comparable label used
            exact ⟨_,by simp [fields_read,own],sub⟩
          · simp [used] at found
        · intro label wanted found
          rw [fields_read] at found
          by_cases used : label ∈ f::fs
          · have eq : value next (fuel+1) (targets next t label) = wanted := by
              simpa only [used,ite_true,Option.some.injEq] using found
            subst wanted
            have ⟨own,_,sub⟩ := comparable label used
            exact ⟨_,by simp [fields_read,own],sub⟩
          · simp [used] at found


private theorem single_edge_at_value {n : Nat} (next : Network n) (fuel : Nat)
    (i j : Fin n) (l : Nat) (edge : (l,j) ∈ next i) :
    Subtype (value next fuel [i]) (.record (.cons l (value next fuel [j]) .nil)) := by
  cases fuel with
  | zero => exact Order.never_is_bottom _
  | succ depth =>
    have expanded : (l,j) ∈ Expanded next [i] := List.mem_flatMap.mpr ⟨i,List.mem_cons_self,edge⟩
    have key := (key_iff next [i] l).mpr ⟨j,expanded⟩
    have belongs := (target_iff next [i] l j).mpr expanded
    cases written : keys next [i] with
    | nil => simp [written] at key
    | cons a as =>
      rw [show value next (depth+1) [i] = .record
        (fields (fun label => value next depth (targets next [i] label)) (a::as)) by simp [build,written]]
      apply RecordOrder.covariant
      intro f wanted found
      by_cases eq : l = f
      · subst f
        have same : value next (depth+1) [j] = wanted := by
          simpa only [fieldAt,ite_true,Option.some.injEq] using found
        subst wanted
        refine ⟨value next depth (targets next [i] l),?_ ,?_⟩
        · rw [fields_read]
          have there : l ∈ a::as := written ▸ key
          simp [there]
        · apply (value_sufficient next depth (targets next [i] l) [j] ?_).2
          intro pair used
          obtain ⟨origin,same,original⟩ := List.mem_flatMap.mp used
          have matching : origin = j := List.mem_singleton.mp same
          subst origin
          exact List.mem_flatMap.mpr ⟨j,belongs,original⟩
      · simp [fieldAt,eq] at found

private theorem long_source_below_value {n : Nat} (next : Network n) (fuel : Nat)
    (s : Scope n) (source : MonoTy) (small : GroundCheck.nodeCount source < fuel)
    (fits : Accepts CastTable.empty source (required next fuel s)) :
    Subtype source (value next fuel s) := by
  induction fuel generalizing s source with
  | zero => omega
  | succ fuel ih =>
    generalize capEq : GroundCheck.nodeCount source = cap
    induction cap using Nat.strongRecOn generalizing source with
    | ind cap onSmaller =>
      cases names : keys next s with
      | nil =>
        simp only [build,names]
        exact any_top _
      | cons a rest =>
        have seenRecord : Probe.holdsAt CastTable.empty 0 source .records :=
          fits 0 .records (by simp [build,names,Probe.holdsAt,Probe.step])
        cases source with
        | never => exact Order.never_is_bottom _
        | param id => exact nomatch id
        | union left right =>
          have size : 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right = cap := capEq
          have old : GroundCheck.nodeCount (Ty.union left right) < fuel+1 := small
          change 1 + GroundCheck.nodeCount left + GroundCheck.nodeCount right < fuel+1 at old
          obtain ⟨l,r⟩ := (Order.accepts_union_iff _ _ _ _).mp fits
          exact (Order.union_is_join _ _ _).mpr
            ⟨onSmaller _ (by omega) left (by omega) l rfl,
             onSmaller _ (by omega) right (by omega) r rfl⟩
        | record fs =>
          simp only [build,names]
          apply RecordOrder.covariant
          intro f expected found
          rw [fields_read] at found
          by_cases named : f ∈ a::rest
          · have eq : value next fuel (targets next s f) = expected := by simpa [named] using found
            subst expected
            have fromField : fieldAt (fields (fun l => required next fuel (targets next s l)) (a::rest)) f =
                some (required next fuel (targets next s f)) := by simp [fields_read,named]
            have pFits : Accepts CastTable.empty (.record fs)
                (.record (fields (fun l => required next fuel (targets next s l)) (a::rest))) := by
              simpa [build,names] using fits
            obtain ⟨child,actual,childFits⟩ := (RecordOrder.record_acceptance _ _ _).mp pFits _ _ fromField
            have descent := GroundCheck.fieldNodeCount fs f child actual
            have inputSize : 1 + GroundCheck.fieldCount fs < fuel+1 := small
            exact ⟨child,actual,ih _ child (by omega) childFits⟩
          · simp [named] at found
        | _ => simp [Probe.holdsAt,Probe.step] at seenRecord

private def WeakEdges {n : Nat} (next : Network n) (assign : Fin n → MonoTy) : Prop :=
  ∀ i l j, (l,j) ∈ next i → ∀ d,
    Accepts CastTable.empty (.record (.cons l (assign j) .nil)) d →
    Accepts CastTable.empty (assign i) d

private theorem wrap (label : Nat) (source : MonoTy) (d : Demand)
    (fits : Accepts CastTable.empty source d) :
    Accepts CastTable.empty (.record (.cons label source .nil)) (.record (.cons label d .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro f w seen
  by_cases eq : label = f
  · subst f
    have same : d = w := by simpa [fieldAt] using seen
    subst w
    exact ⟨source,by simp [fieldAt],fits⟩
  · simp [fieldAt,eq] at seen

private def addNeeds : List Demand → Demand → Demand
  | [], rest => rest
  | d::ds, rest => .inter d (addNeeds ds rest)

private theorem addNeeds_probe (ds : List Demand) (rest : Demand) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (addNeeds ds rest) ↔ q.holdsAt c k rest ∨ ∃ d ∈ ds, q.holdsAt c k d := by
  induction ds with
  | nil => simp [addNeeds]
  | cons d ds ih =>
    rw [addNeeds,Order.demand_inter_probes,ih]
    simp only [List.mem_cons]
    constructor
    · rintro (here | (last | ⟨e,whereIt,seen⟩))
      · exact .inr ⟨d,.inl rfl,here⟩
      · exact .inl last
      · exact .inr ⟨e,.inr whereIt,seen⟩
    · rintro (last | ⟨e,(rfl | there),seen⟩)
      · exact .inr (.inl last)
      · exact .inl seen
      · exact .inr (.inr ⟨e,there,seen⟩)

private theorem accepts_addNeeds (source : MonoTy) (ds : List Demand) (rest : Demand) :
    Accepts CastTable.empty source (addNeeds ds rest) ↔
      (∀ d ∈ ds, Accepts CastTable.empty source d) ∧ Accepts CastTable.empty source rest := by
  constructor
  · intro all
    exact ⟨fun d mem k q read => all k q
      ((addNeeds_probe _ _ _ _ _).mpr (.inr ⟨d,mem,read⟩)),
      fun k q read => all k q ((addNeeds_probe _ _ _ _ _).mpr (.inl read))⟩
  · rintro ⟨leaves,structureNeed⟩ k q seen
    rcases (addNeeds_probe _ _ _ _ _).mp seen with read | ⟨d,mem,read⟩
    · exact structureNeed k q read
    · exact leaves d mem k q read

def mixedNeed {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (cut : Demand) : Nat → Scope n → Demand
  | 0,_ => cut
  | fuel+1,s =>
    let structureNeed := match keys next s with
      | [] => (.any : Demand)
      | ks@(_::_) => .record (fields (fun l => mixedNeed next leaf cut fuel (targets next s l)) ks)
    addNeeds (s.flatMap leaf) structureNeed

private theorem mixed_provenance {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (a : Fin n → MonoTy) (edges : WeakEdges next a)
    (terminals : ∀ i d, d ∈ leaf i → Accepts CastTable.empty (a i) d)
    (fuel : Nat) (scope : Scope n) (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (mixedNeed next leaf .any fuel scope)) :
    q = .trivial ∨ ∃ i ∈ scope, ∃ d : Demand,
      q.holdsAt CastTable.empty k d ∧ Accepts CastTable.empty (a i) d := by
  induction fuel generalizing scope q with
  | zero =>
    left
    cases k <;> cases q <;> first | rfl | exact False.elim seen
  | succ fuel ih =>
    simp only [mixedNeed,addNeeds_probe] at seen
    rcases seen with structural | ⟨t,present,read⟩
    · cases names : keys next scope with
      | nil =>
        left
        rw [names] at structural
        cases k <;> cases q <;> first | rfl | exact False.elim structural
      | cons f fs =>
        rw [names] at structural
        cases q with
        | trivial => exact .inl rfl
        | records =>
          have present : f ∈ keys next scope := by simp [names]
          obtain ⟨dest,used⟩ := (key_iff next scope f).mp present
          obtain ⟨root,inside,edge⟩ := List.mem_flatMap.mp used
          refine .inr ⟨root,inside,.record .nil,by cases k <;> exact True.intro,?_⟩
          apply edges root f dest edge
          apply (RecordOrder.record_acceptance _ _ _).mpr
          intro l ty atEmpty
          simp [fieldAt] at atEmpty
        | field label q =>
          obtain ⟨child,found,nested⟩ := (holds_field _ _ _ _ _).mp structural
          rw [fields_read] at found
          by_cases present : label ∈ f::fs
          · have same : mixedNeed next leaf .any fuel (targets next scope label) = child := by
              simpa [present] using found
            subst child
            have witness : ∃ dest ∈ targets next scope label, ∃ d : Demand,
                q.holdsAt CastTable.empty k d ∧ Accepts CastTable.empty (a dest) d := by
              rcases ih _ _ nested with rfl | lifted
              · have member : label ∈ keys next scope := names.symm ▸ present
                obtain ⟨dest,found⟩ := (key_iff next scope label).mp member
                exact ⟨dest,(target_iff next scope label dest).mpr found,.any,
                  triv _ _ _,FunctionOrder.acceptsAny _ _⟩
              · exact lifted
            obtain ⟨dest,inTargets,need,qSeen,supplied⟩ := witness
            obtain ⟨root,inside,edge⟩ := List.mem_flatMap.mp ((target_iff next scope label dest).mp inTargets)
            exact .inr ⟨root,inside,.record (.cons label need .nil),
              (holds_field _ _ _ _ _).mpr ⟨need,by simp [fieldAt],qSeen⟩,
              edges root label dest edge _ (wrap label _ need supplied)⟩
          · simp [present] at found
        | _ => cases k <;> contradiction
    · obtain ⟨j,inside,written⟩ := List.mem_flatMap.mp present
      exact .inr ⟨j,inside,t,read,terminals j t written⟩

private theorem without_terminals {n : Nat} (next : Network n) (fuel : Nat) (s : Scope n) :
    mixedNeed next (fun _ => []) .any fuel s = required next fuel s := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    have leaves : s.flatMap (fun _ => ([] : List Demand)) = [] := by simp
    simp only [mixedNeed, leaves, addNeeds, build]
    cases keys next s with
    | nil => rfl
    | cons l ls => simp only [ih]

private theorem needs_for_model {n : Nat} (next : Network n) (assign : Fin n → MonoTy)
    (edges : WeakEdges next assign) (cap : Nat) (i : Fin n) :
    Accepts CastTable.empty (assign i) (required next cap [i]) := by
  intro k q seen
  rw [← without_terminals next cap [i]] at seen
  rcases mixed_provenance next (fun _ => []) assign edges
    (fun _ _ absent => False.elim (List.not_mem_nil absent)) cap [i] k q seen with rfl | prov
  · exact triv _ _ _
  · obtain ⟨j,inScope,d,tested,supplied⟩ := prov
    have eq : j = i := List.mem_singleton.mp inScope
    subst j
    exact supplied k q tested

theorem finite_seeded_model_iff {n : Nat}
    (next : Network n) (seeds : List (Fin n × MonoTy)) (cap : Nat)
    (small : ∀ s ∈ seeds, GroundCheck.nodeCount s.2 < cap) :
    (∃ a : Fin n → MonoTy, HoldsEdges next a ∧ ∀ s ∈ seeds, Subtype s.2 (a s.1)) ↔
      ∀ s ∈ seeds, Accepts CastTable.empty s.2 (required next cap [s.1]) := by
  constructor
  · rintro ⟨a,holds,lower⟩ s mem
    exact lower s mem CastTable.empty _ (needs_for_model next a
      (fun i l j authored => holds i l j authored CastTable.empty) cap s.1)
  · intro tested
    refine ⟨fun i => value next cap [i],fun i l j edge => single_edge_at_value next cap i j l edge,?_⟩
    intro s mem
    exact long_source_below_value next cap [s.1] s.2 (small s mem) (tested s mem)

#print axioms finite_seeded_model_iff
open Lexical

private inductive Clause (n : Nat) where
  | edge (source : Fin n) (label : Nat) (into : Fin n)
  | alias (source into : Fin n) (useDemand : Bool)
  | lower (into : Fin n) (source : MonoTy)
  | signed (into : Fin n) (source : MonoTy)

private def decode {n : Nat} : Bound (Fin n) → Option (Clause n)
  | .subtype (.param i) (.record (.cons l (.param j) .nil)) => some (.edge i l j)
  | .subtype (.param i) (.param j) => some (.alias i j false)
  | .accepts (.param i) (.param j) => some (.alias i j true)
  | .subtype src (.param i) => (CloseWrittenType.close src).map (.lower i)
  | .accepts src (.param i) => (CloseWrittenType.close src).map (.signed i)
  | _ => none

private def Clause.Holds {n : Nat} (a : Assignment n) : Clause n → Prop
  | .edge i l j => Subtype (a .producer i) (.record (.cons l (a .producer j) .nil))
  | .alias i j useDemand =>
    if useDemand then Accepts CastTable.empty (a .producer i) (a .demand j)
    else Subtype (a .producer i) (a .producer j)
  | .lower i p => Subtype p (a .producer i)
  | .signed i p => Accepts CastTable.empty p (a .demand i)

private theorem decode_exact {n : Nat} (bound : Bound (Fin n)) (row : Clause n)
    (read : decode bound = some row) (a : Assignment n) :
    Apply.Holds a bound ↔ row.Holds a := by
  unfold decode at read
  split at read
  · cases read; exact Iff.rfl
  · cases read; exact Iff.rfl
  · cases read; exact Iff.rfl
  · rename_i src dest notAlias
    cases closed : CloseWrittenType.close src with
    | none => simp [closed] at read
    | some t =>
      have eq : Clause.lower dest t = row := by simpa [closed] using read
      subst row
      simp only [Apply.Holds,Clause.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ closed]
  · rename_i src dest notAlias
    cases closed : CloseWrittenType.close src with
    | none => simp [closed] at read
    | some t =>
      have eq : Clause.signed dest t = row := by simpa [closed] using read
      subst row
      simp only [Apply.Holds,Clause.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ closed]
  · contradiction

private def readBounds {n : Nat} : List (Bound (Fin n)) → Option (List (Clause n))
  | [] => some []
  | b::bs => do
    let c ← decode b
    let cs ← readBounds bs
    some (c::cs)

private theorem read_bounds_exact {n : Nat} (bounds : List (Bound (Fin n))) (clauses : List (Clause n))
    (seen : readBounds bounds = some clauses) (a : Assignment n) :
    (∀ b ∈ bounds, Apply.Holds a b) ↔ ∀ c ∈ clauses, c.Holds a := by
  induction bounds generalizing clauses with
  | nil =>
    have eq : [] = clauses := Option.some.inj seen
    subst clauses
    simp
  | cons b bs ih =>
    cases read : decode b with
    | none => simp [readBounds,read] at seen
    | some c =>
      cases rest : readBounds bs with
      | none => simp [readBounds,read,rest] at seen
      | some cs =>
        have equal : c::cs = clauses := by simpa [readBounds,read,rest] using seen
        subst clauses
        exact (by simp only [List.forall_mem_cons,decode_exact b c read a,ih cs rest])

private def aliases {n : Nat} (clauses : List (Clause n)) : FiniteLowerGraph.Problem n :=
  ⟨clauses.filterMap (fun c => match c with | .alias i j _ => some (i,j) | _ => none),[],[],[]⟩

private theorem aliases_iff {n : Nat} (cs : List (Clause n)) (i j : Fin n) :
    (i,j) ∈ (aliases cs).links ↔ ∃ sign, Clause.alias i j sign ∈ cs := by
  simp only [aliases,List.mem_filterMap]
  constructor
  · rintro ⟨row,h,labelled⟩
    cases row <;> try contradiction
    rename_i l r sign
    have eq : (l,r) = (i,j) := Option.some.inj labelled
    cases eq
    exact ⟨sign,h⟩
  · rintro ⟨sign,found⟩
    exact ⟨_,found,rfl⟩

private def outgoing {n : Nat} (clauses : List (Clause n)) (i : Fin n) : List (Nat × Fin n) :=
  let reach := FiniteLowerGraph.sparseRow (aliases clauses) i
  clauses.filterMap (fun row =>
    match row with
    | .edge source label into =>
      if FiniteLowerGraph.slotContains reach source then some (label,into) else none
    | _ => none)

private theorem outgoing_iff {n : Nat} (clauses : List (Clause n)) (i j : Fin n) (l : Nat) :
    (l,j) ∈ outgoing clauses i ↔ ∃ owner,
      FiniteLowerGraph.reached (aliases clauses) n i owner = true ∧
      Clause.edge owner l j ∈ clauses := by
  rw [outgoing,List.mem_filterMap]
  constructor
  · rintro ⟨candidate,haveIt,written⟩
    cases candidate <;> try contradiction
    rename_i source label into
    by_cases h : FiniteLowerGraph.sparseReached (aliases clauses) i source = true
    · change (if FiniteLowerGraph.sparseReached (aliases clauses) i source then
          some (label,into) else none) = some (l,j) at written
      have read := Option.some.inj (by simpa [h] using written : some (label,into) = some (l,j))
      cases read
      exact ⟨source,FiniteLowerGraph.sparseReached_eq _ _ _ ▸ h,haveIt⟩
    · change (if FiniteLowerGraph.sparseReached (aliases clauses) i source then
          some (label,into) else none) = some (l,j) at written
      simp [h] at written
  · rintro ⟨owner,reachable,written⟩
    refine ⟨_,written,?_⟩
    change (if FiniteLowerGraph.sparseReached (aliases clauses) i owner then some (l,j) else none) = some (l,j)
    simp [FiniteLowerGraph.sparseReached_eq,reachable]

private theorem alias_contains_outgoing {n : Nat} (rows : List (Clause n)) (i j : Fin n)
    (sign : Bool) (written : Clause.alias i j sign ∈ rows) :
    ∀ e ∈ outgoing rows j, e ∈ outgoing rows i := by
  rintro ⟨l,k⟩ found
  obtain ⟨owner,reach,source⟩ := (outgoing_iff rows j k l).mp found
  have used := (aliases_iff rows i j).mpr ⟨sign,written⟩
  have before := FiniteLowerGraph.reaches_after_edge _ n (FiniteLowerGraph.closes_at_slots _)
    i (i,j) used (FiniteLowerGraph.reaches_self _ n i)
  exact (outgoing_iff rows i k l).mpr
    ⟨owner,FiniteLowerGraph.reached_contains_tail _ _ _ before n _ reach,source⟩

private theorem value_at_alias {n : Nat} (next : Network n) (cap : Nat) (i j : Fin n)
    (included : ∀ e ∈ next j, e ∈ next i) :
    Subtype (value next cap [i]) (value next cap [j]) := by
  apply (value_sufficient next cap [i] [j] ?_).1
  intro e found
  obtain ⟨owner,here,edge⟩ := List.mem_flatMap.mp found
  have same : owner = j := List.mem_singleton.mp here
  subst owner
  exact List.mem_flatMap.mpr ⟨i,List.mem_cons_self,included e edge⟩

private def ingress {n : Nat} (clauses : List (Clause n)) : List (Fin n × MonoTy) :=
  clauses.filterMap (fun c =>
    match c with
    | .lower i p | .signed i p => some (i,p)
    | _ => none)

private theorem ingress_iff {n : Nat} (rows : List (Clause n)) (i : Fin n) (p : MonoTy) :
    (i,p) ∈ ingress rows ↔ Clause.lower i p ∈ rows ∨ Clause.signed i p ∈ rows := by
  rw [ingress,List.mem_filterMap]
  constructor
  · rintro ⟨candidate,haveIt,selected⟩
    cases candidate with
    | edge | alias => contradiction
    | lower dest source =>
      have eq := Option.some.inj selected
      cases eq
      exact .inl haveIt
    | signed dest source =>
      have eq := Option.some.inj selected
      cases eq
      exact .inr haveIt
  · rintro (h | h) <;> exact ⟨_,h,rfl⟩

private def clearance {α : Type} (measure : α → Nat) (sources : List α) : Nat :=
  sources.foldl (fun depth t => max depth (measure t)) 0 + 1

private theorem below_clearance {α : Type} (measure : α → Nat) (sources : List α) (t : α)
    (used : t ∈ sources) : measure t < clearance measure sources := by
  have accumulate (xs : List α) (init : Nat) (found : t ∈ xs ∨ measure t ≤ init) :
      measure t ≤ xs.foldl (fun k x => max k (measure x)) init := by
    induction xs generalizing init with
    | nil => simpa using found
    | cons entry rest ih =>
      apply ih
      rcases found with member | prev
      · rcases List.mem_cons.mp member with rfl | later
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl later
      · exact .inr (Nat.le_trans prev (Nat.le_max_left _ _))
  exact Nat.lt_succ_of_le (accumulate sources 0 (.inl used))

private def cutoff {n : Nat} (seeds : List (Fin n × MonoTy)) : Nat :=
  clearance (fun s => GroundCheck.nodeCount s.2) seeds

private theorem ingress_below_cutoff {n : Nat} (seeds : List (Fin n × MonoTy)) (s : Fin n × MonoTy)
    (mem : s ∈ seeds) : GroundCheck.nodeCount s.2 < cutoff seeds :=
  below_clearance (fun x => GroundCheck.nodeCount x.2) seeds s mem

mutual
  /-- The number of record levels that the graph walk may consume.
  A producer union does not consume a level, and terminal functions
  are checked in full rather than traversed by graph edges. -/
  def recordHeight {p : Polarity} : Ty Empty p → Nat
    | .record fs => 1 + recordRowHeight fs
    | .union u v => max (recordHeight u) (recordHeight v)
    | _ => 1
  termination_by structural t => t

  private def recordRowHeight {p : Polarity} : RecordTy Empty p → Nat
    | .nil => 0
    | .cons _ value rest => max (recordHeight value) (recordRowHeight rest)
  termination_by structural fs => fs
end


private theorem record_height_le_nodes {p : Polarity} (t : Ty Empty p) :
    recordHeight t ≤ GroundCheck.nodeCount t := by
  apply Ty.rec (motive_1 := fun _ t => recordHeight t ≤ GroundCheck.nodeCount t)
    (motive_2 := fun _ f => recordRowHeight f ≤ GroundCheck.fieldCount f) (t := t)
  case param => intro _ x; exact nomatch x
  case record =>
    intro _ fields ih
    simp only [recordHeight,GroundCheck.nodeCount]
    omega
  case cons =>
    intro _ _ value tail left right
    simp only [recordRowHeight,GroundCheck.fieldCount]
    omega
  case union =>
    intro l r left right
    simp only [recordHeight,GroundCheck.nodeCount]
    omega
  case inter =>
    intro l r _ _
    simp only [recordHeight,GroundCheck.nodeCount]
    omega
  case arrow =>
    intro _ input output _ _
    simp only [recordHeight,GroundCheck.nodeCount]
    omega
  all_goals intros <;> simp [recordHeight,recordRowHeight,GroundCheck.nodeCount,GroundCheck.fieldCount]

private def terminalCutoff {n : Nat} (seeds : List (Fin n × MonoTy)) : Nat :=
  clearance (fun s => recordHeight s.2) seeds

private theorem alias_step {n : Nat} (rows : List (Clause n)) (a : Assignment n)
    (coherent : Intro.Compatible a) (all : ∀ c ∈ rows, c.Holds a) :
    ∀ i j, FiniteLowerGraph.reached (aliases rows) n i j = true →
      ∀ d, Accepts CastTable.empty (a .producer j) d → Accepts CastTable.empty (a .producer i) d := by
  apply FiniteLowerGraph.reach_relation _ n
    (fun i j => ∀ d, Accepts CastTable.empty (a .producer j) d →
      Accepts CastTable.empty (a .producer i) d)
  · exact fun _ _ h => h
  · exact fun left right d h => left d (right d h)
  · rintro ⟨i,j⟩ listed
    obtain ⟨sign,written⟩ := (aliases_iff rows i j).mp listed
    have valid := all (.alias i j sign) written
    cases sign with
    | false => exact valid CastTable.empty
    | true => exact fun d h k q test => valid k q (coherent j CastTable.empty k q (h k q test))

private theorem compiled_exact {n : Nat} (rows : List (Clause n)) :
    (∃ a : Assignment n, Intro.Compatible a ∧ ∀ c ∈ rows, c.Holds a) ↔
      ∀ s ∈ ingress rows,
        Accepts CastTable.empty s.2 (required (outgoing rows) (cutoff (ingress rows)) [s.1]) := by
  let next := outgoing rows
  let seeds := ingress rows
  let limit := cutoff seeds
  constructor
  · rintro ⟨a,agree,all⟩ ⟨i,p⟩ mem
    have jump := alias_step rows a agree all
    have edges : WeakEdges next (a .producer) := by
      intro x l y link
      obtain ⟨owner,seen,written⟩ := (outgoing_iff rows x y l).mp link
      exact fun d h => jump x owner seen d (all (.edge owner l y) written CastTable.empty d h)
    have tested := needs_for_model next (a .producer) edges limit i
    rcases (ingress_iff rows i p).mp mem with lower | signed
    · exact all (.lower i p) lower CastTable.empty _ tested
    · intro k q observed
      exact all (.signed i p) signed k q (agree i CastTable.empty k q (tested k q observed))
  · intro all
    let both : Assignment n := fun p i =>
      match p with
      | .producer => value next limit [i]
      | .demand => demand next limit [i]
    refine ⟨both,fun i c k q => (value_same next limit [i] c k q).mp,?_⟩
    have seedBelow (i : Fin n) (p : MonoTy) (inSeeds : (i,p) ∈ seeds) :
        Subtype p (value next limit [i]) :=
      long_source_below_value next limit [i] p (ingress_below_cutoff seeds _ inSeeds) (all _ inSeeds)
    intro row inRows
    cases row with
    | edge i l j =>
      exact single_edge_at_value next limit i j l ((outgoing_iff rows i j l).mpr
        ⟨i,FiniteLowerGraph.reaches_self _ n i,inRows⟩)
    | alias i j sign =>
      have sub := value_at_alias next limit i j (alias_contains_outgoing rows i j sign inRows)
      cases sign with
      | false => exact sub
      | true =>
        exact sub CastTable.empty _ (fun k q h => (value_same next limit [j] CastTable.empty k q).mpr h)
    | lower i p => exact seedBelow i p ((ingress_iff rows i p).mpr (.inl inRows))
    | signed i p =>
      exact seedBelow i p ((ingress_iff rows i p).mpr (.inr inRows)) CastTable.empty _
        (fun k q observed => (value_same next limit [i] CastTable.empty k q).mpr observed)

/- Test the unfolding on the source tree itself. At a record only its
first-visible fields are visited, and each closed demand is checked when
the corresponding network states become visible. -/
private def scanHere {n : Nat} (leaf : Fin n → List Demand) (source : MonoTy) (i : Scope n) : Bool :=
  (i.flatMap leaf).all (GroundCheck.accepts source)

private theorem scan_here_exact {n : Nat} (leaf : Fin n → List Demand) (source : MonoTy) (i : Scope n) :
    scanHere leaf source i = true ↔ ∀ d ∈ i.flatMap leaf, Accepts CastTable.empty source d := by
  rw [scanHere,List.all_eq_true]
  exact ⟨fun tested d mem => (GroundCheck.accepts_iff _ _).mp (tested d mem),
    fun holds d mem => (GroundCheck.accepts_iff _ _).mpr (holds d mem)⟩

mutual
  private def seedCheck {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (cut : Demand) :
      {p : Polarity} → Ty Empty p → Nat → Scope n → Bool
    | .producer,t,0,_ => GroundCheck.accepts t cut
    | .demand,_,0,_ => true
    | .producer,.never,_+1,_ => true
    | .producer,.union left right,k+1,i =>
      seedCheck next leaf cut left (k+1) i && seedCheck next leaf cut right (k+1) i
    | .producer,.record written,k+1,i =>
      scanHere leaf (.record written) i &&
        (keys next i).all (fun label => fieldCheck next leaf cut written k label (targets next i label))
    | .producer,t,_+1,i => scanHere leaf t i && (keys next i).isEmpty
    | .demand,_,_+1,i => (keys next i).isEmpty
  termination_by structural _ t _ _ => t

  private def fieldCheck {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (cut : Demand) :
      {p : Polarity} → RecordTy Empty p → Nat → Nat → Scope n → Bool
    | _,.nil,_,_,_ => false
    | _,.cons key value rest,k,label,j =>
      if key = label then seedCheck next leaf cut value k j
      else fieldCheck next leaf cut rest k label j
  termination_by structural _ row _ _ _ => row
end

private def SeedCheckExact {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (cut : Demand)
    {p : Polarity} (source : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ k i, seedCheck next leaf cut source k i = true ↔
    Accepts CastTable.empty source (mixedNeed next leaf cut k i)

private def FieldCheckExact {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (cut : Demand)
    {p : Polarity} (rs : RecordTy Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ k l i, fieldCheck next leaf cut rs k l i = true ↔
    ∃ child, fieldAt rs l = some child ∧ Accepts CastTable.empty child (mixedNeed next leaf cut k i)

private theorem seed_check_exact {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (cut : Demand)
    (source : MonoTy) : SeedCheckExact next leaf cut source := by
  have emptyRoot (s : MonoTy) (i : Scope n) (k : Nat) {e : Nat} {rest : List Nat}
      (has : Accepts CastTable.empty s
        (.record (fields (fun l => mixedNeed next leaf cut k (targets next i l)) (e::rest)))) :
      Probe.holdsAt CastTable.empty 0 s .records :=
    has 0 .records (by simp [Probe.holdsAt,Probe.step])
  apply Ty.rec (motive_1 := fun _ t => SeedCheckExact next leaf cut t)
    (motive_2 := fun _ row => FieldCheckExact next leaf cut row) (t := source)
  case param => intro _ x; exact nomatch x
  case never =>
    intro p
    cases p with
    | demand => trivial
    | producer =>
      intro k i
      cases k with
      | zero => exact GroundCheck.accepts_iff _ _
      | succ _ => exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => rfl⟩
  case union =>
    intro l r left right k i
    cases k with
    | zero => exact GroundCheck.accepts_iff _ _
    | succ k =>
      simp only [seedCheck,Bool.and_eq_true_iff]
      exact (and_congr (left (k+1) i) (right (k+1) i)).trans (Order.accepts_union_iff _ _ _ _).symm
  case inter => intros; exact True.intro
  case record =>
    intro p fs forFields
    cases p with
    | demand => trivial
    | producer =>
      intro k i
      cases k with
      | zero => exact GroundCheck.accepts_iff _ _
      | succ k =>
        simp only [seedCheck,Bool.and_eq_true_iff,mixedNeed,accepts_addNeeds]
        apply and_congr (scan_here_exact _ _ _) ?_
        cases row : keys next i with
        | nil => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => rfl⟩
        | cons top rest =>
          rw [List.all_eq_true,RecordOrder.record_acceptance]
          constructor
          · intro all label need read
            rw [fields_read] at read
            by_cases selected : label ∈ top::rest
            · have eq : mixedNeed next leaf cut k (targets next i label) = need := by
                simpa [selected] using read
              subst need
              exact (forFields k label (targets next i label)).mp (all label selected)
            · simp [selected] at read
          · intro all l member
            apply (forFields k l (targets next i l)).mpr
            exact all l _ (by simp [fields_read,member])
  case nil =>
    intro p
    cases p with
    | demand => trivial
    | producer => intro k l i; simp [fieldCheck,fieldAt]
  case cons =>
    intro p label value rest head tail
    cases p with
    | demand => trivial
    | producer =>
      intro k l i
      by_cases same : label = l
      · subst l
        simpa [fieldCheck,fieldAt] using head k i
      · simpa [fieldCheck,fieldAt,same] using tail k l i
  all_goals
    intro p
    cases p
    case demand => intros; exact True.intro
    case producer =>
      repeat intro
      rename_i k i
      cases k with
      | zero => exact GroundCheck.accepts_iff _ _
      | succ fuel =>
        simp only [seedCheck,Bool.and_eq_true_iff,mixedNeed,accepts_addNeeds]
        apply and_congr (scan_here_exact _ _ _) ?_
        cases seen : keys next i with
        | nil =>
          exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => rfl⟩
        | cons entry rest =>
          constructor
          · simp
          · intro yes
            have impossible := emptyRoot _ i fuel yes
            simp [Probe.holdsAt,Probe.step] at impossible


private def SeedStable {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ (a b : Demand) (l r : Nat) (i : Scope n),
      recordHeight t < l → recordHeight t < r →
        seedCheck next leaf a t l i = seedCheck next leaf b t r i

private def FieldStable {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ (a b : Demand) (l r : Nat) (label : Nat) (i : Scope n),
      recordRowHeight fs < l → recordRowHeight fs < r →
        fieldCheck next leaf a fs l label i = fieldCheck next leaf b fs r label i

private theorem seed_stable {n : Nat} (next : Network n) (leaf : Fin n → List Demand) (t : MonoTy) :
    SeedStable next leaf t := by
  apply Ty.rec (motive_1 := fun _ t => SeedStable next leaf t)
    (motive_2 := fun _ fs => FieldStable next leaf fs) (t := t)
  case param => intro _ name; exact nomatch name
  case inter => intros; trivial
  case union =>
    intro u v left right a b l r i hl hr
    cases l <;> cases r <;> try omega
    rename_i l r
    simp only [recordHeight] at hl hr
    simp only [seedCheck]
    rw [left a b (l+1) (r+1) i (by omega) (by omega),right a b (l+1) (r+1) i (by omega) (by omega)]
  case record =>
    intro p fs follows
    cases p
    · intro a b l r i hl hr
      cases l <;> cases r <;> try omega
      simp only [recordHeight] at hl hr
      simp only [seedCheck]
      congr 2
      funext label
      apply follows a b _ _ label _ (by omega) (by omega)
    · trivial
  case nil =>
    intro p
    cases p <;> simp [FieldStable,fieldCheck]
  case cons =>
    intro p l value rest hv hr
    cases p
    · intro a b f g label i hf hg
      simp only [recordRowHeight] at hf hg
      simp only [fieldCheck]
      split
      · exact hv a b f g i (by omega) (by omega)
      · exact hr a b f g label i (by omega) (by omega)
    · trivial
  case int | bool | unit | any | never =>
    intro p
    cases p
    · intro a b l r i hl hr
      cases l <;> cases r <;> (first | rfl | omega)
    · trivial
  case nominal =>
    intro p id
    cases p
    · intro a b l r i hl hr
      cases l <;> cases r <;> (first | rfl | omega)
    · trivial
  case arrow =>
    intro p input output onInput onOutput
    cases p
    · intro a b l r i hl hr
      cases l <;> cases r <;> (first | rfl | omega)
    · trivial

/-- Once the graph unfolding is deeper than the finite ingress type, its
result on that ingress is independent of both the depth and the cutoff
demand. Terminal tests are not truncated; only graph edges consume depth. -/
theorem finite_source_height_cut_independent {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (t : MonoTy) (i : Scope n) (l r : Nat) (a b : Demand)
    (left : recordHeight t < l) (right : recordHeight t < r) :
    Accepts CastTable.empty t (mixedNeed next leaf a l i) ↔
      Accepts CastTable.empty t (mixedNeed next leaf b r i) := by
  rw [← seed_check_exact next leaf a t l i, ← seed_check_exact next leaf b t r i]
  rw [seed_stable next leaf t a b l r i left right]

#print axioms finite_source_height_cut_independent

theorem finite_source_cut_independent {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (t : MonoTy) (i : Scope n) (l r : Nat) (a b : Demand)
    (left : GroundCheck.nodeCount t < l) (right : GroundCheck.nodeCount t < r) :
    Accepts CastTable.empty t (mixedNeed next leaf a l i) ↔
      Accepts CastTable.empty t (mixedNeed next leaf b r i) :=
  finite_source_height_cut_independent next leaf t i l r a b
    (Nat.lt_of_le_of_lt (record_height_le_nodes t) left)
    (Nat.lt_of_le_of_lt (record_height_le_nodes t) right)

private def scanSeeds {n : Nat} (rows : List (Clause n)) : Bool :=
  let graph := Vector.ofFn (outgoing rows)
  let next : Network n := fun i => graph[i.val]
  let seeds := ingress rows
  let cap := cutoff seeds
  seeds.all (fun (i,p) => seedCheck next (fun _ => []) .any p cap [i])

private theorem scanSeeds_unfold {n : Nat} (rows : List (Clause n)) :
    scanSeeds rows = (ingress rows).all (fun (i,p) =>
      seedCheck (outgoing rows) (fun _ => []) .any p (cutoff (ingress rows)) [i]) := by
  simp [scanSeeds,Vector.getElem_ofFn]

/-- Exact on the closed-seeded labelled grammar, including converging
fields, signed aliases and cycles. No destination-uniqueness premise
and no exponential unfolding are needed by the executable check. -/
def check (s : Scheme) : Option Bool := do
  let rows ← readBounds s.bounds
  some (scanSeeds rows)

theorem check_exact (s : Scheme) (v : Bool) (found : check s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  cases named : readBounds s.bounds with
  | none => simp [check,named] at found
  | some rows =>
    have eq : (ingress rows).all (fun (i,p) =>
          seedCheck (outgoing rows) (fun _ => []) .any p (cutoff (ingress rows)) [i]) = v := by
      simpa [check,named,scanSeeds_unfold] using found
    rw [← eq,List.all_eq_true]
    have tests :
        (∀ p ∈ ingress rows, seedCheck (outgoing rows) (fun _ => []) .any p.2 (cutoff (ingress rows)) [p.1] = true) ↔
        (∃ a : Assignment s.parameters, Intro.Compatible a ∧ ∀ c ∈ rows, c.Holds a) := by
      rw [compiled_exact rows]
      constructor
      · intro all p used
        exact without_terminals _ _ _ ▸ (seed_check_exact _ _ .any p.2 _ _).mp (all p used)
      · intro all p used
        exact (seed_check_exact _ _ .any p.2 _ _).mpr (without_terminals _ _ _ ▸ all p used)
    apply tests.trans
    constructor
    · rintro ⟨a,ok,clauses⟩
      refine ⟨s.body.subst a,a,ok,?_,rfl⟩
      intro b written
      have h := (read_bounds_exact s.bounds rows named a).mpr clauses b written
      cases b <;> exact h
    · rintro ⟨_,a,ok,found,_⟩
      refine ⟨a,ok,(read_bounds_exact s.bounds rows named a).mp ?_⟩
      intro b written
      cases b <;> exact found _ written

#print axioms check_exact


/- A mixed graph retains the authored terminal demands at every alias-reachable
vertex. Structural edges only add labelled observations. This construction is
also usable as a refutation certificate when other bounds are not recognized. -/
private def terminal {n : Nat} : Bound (Fin n) → Option (Fin n × Demand)
  | .accepts (.param i) req => (CloseWrittenType.close req).map (i, ·)
  | .subtype (.param i) req => (ProjectionGraph.SignedPaths.closedCeilingDemand req).map (i, ·)
  | _ => none


private theorem terminal_exact {n : Nat} (b : Bound (Fin n)) (i : Fin n)
    (d : Demand) (read : terminal b = some (i,d)) (a : Assignment n) :
    Apply.Holds a b ↔ Accepts CastTable.empty (a .producer i) d := by
  unfold terminal at read
  split at read
  · rename_i j req
    cases h : CloseWrittenType.close req with
    | none => simp [h] at read
    | some value =>
      have eq : (j,value) = (i,d) := Option.some.inj (by simpa only [h,Option.map_some] using read)
      cases eq
      simp only [Apply.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ h]
  · rename_i j req
    cases h : ProjectionGraph.SignedPaths.closedCeilingDemand req with
    | none => simp [h] at read
    | some value =>
      have eq : (j,value) = (i,d) := Option.some.inj (by simpa only [h,Option.map_some] using read)
      cases eq
      exact ProjectionGraph.SignedPaths.closed_ceiling_exact req _ h a (a .producer i)
  · contradiction

private def closedNeeds {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (i : Fin n) : List Demand :=
  ts.filterMap (fun (j,d) => if FiniteLowerGraph.sparseReached (aliases rows) i j then some d else none)

private theorem closed_needs_iff {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (i : Fin n) (d : Demand) : d ∈ closedNeeds rows ts i ↔
      ∃ j, (j,d) ∈ ts ∧ FiniteLowerGraph.reached (aliases rows) n i j = true := by
  rw [closedNeeds,List.mem_filterMap]
  constructor
  · rintro ⟨⟨j,e⟩,there,proof⟩
    simp only [FiniteLowerGraph.sparseReached_eq] at proof
    split at proof
    · rename_i yes
      cases proof
      exact ⟨j,there,yes⟩
    · contradiction
  · rintro ⟨j,there,yes⟩
    exact ⟨(j,d),there,by simp [FiniteLowerGraph.sparseReached_eq,yes]⟩

private theorem mixed_necessary {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (a : Assignment n) (coherent : Intro.Compatible a)
    (all : ∀ c ∈ rows, c.Holds a)
    (terms : ∀ v ∈ ts, Accepts CastTable.empty (a .producer v.1) v.2)
    (fuel : Nat) (s : Fin n × MonoTy) (mem : s ∈ ingress rows) :
    Accepts CastTable.empty s.2 (mixedNeed (outgoing rows) (closedNeeds rows ts) .any fuel [s.1]) := by
  have jump := alias_step rows a coherent all
  have edges : WeakEdges (outgoing rows) (a .producer) := by
    intro i l j link
    obtain ⟨owner,reach,authored⟩ := (outgoing_iff rows i j l).mp link
    exact fun d h => jump i owner reach d (all (.edge owner l j) authored CastTable.empty d h)
  have leaves : ∀ i d, d ∈ closedNeeds rows ts i → Accepts CastTable.empty (a .producer i) d := by
    intro i d belongs
    obtain ⟨owner,authored,reach⟩ := (closed_needs_iff rows ts i d).mp belongs
    exact jump i owner reach d (terms (owner,d) authored)
  intro k q seen
  rcases mixed_provenance _ _ _ edges leaves fuel [s.1] k q seen with rfl | prov
  · exact triv _ _ _
  · obtain ⟨j,inScope,d,read,held⟩ := prov
    have same : j = s.1 := List.mem_singleton.mp inScope
    subst j
    rcases (ingress_iff rows s.1 s.2).mp mem with lower | signed
    · exact all (.lower s.1 s.2) lower CastTable.empty d held k q read
    · exact all (.signed s.1 s.2) signed k q (coherent s.1 CastTable.empty k q (held k q read))

private def mixedScan {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand)) (fuel : Nat) : Bool :=
  let next := Vector.ofFn (outgoing rows)
  let leaf := Vector.ofFn (closedNeeds rows ts)
  (ingress rows).all (fun (i,p) =>
    seedCheck (fun j => next[j.val]) (fun j => leaf[j.val]) .any p fuel [i])

/-- A failed test refutes the original bounds, not just a proposed type.
Unrecognized constraints are discarded only in this direction. -/
theorem mixed_rejects (s : Scheme) (fuel : Nat)
    (fail : mixedScan (s.bounds.filterMap decode) (s.bounds.filterMap terminal) fuel = false) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨_,a,coherent,all,_⟩
  have held (b : Bound (Fin s.parameters)) (mem : b ∈ s.bounds) : Apply.Holds a b := by
    cases b <;> exact all _ mem
  have yes : mixedScan (s.bounds.filterMap decode) (s.bounds.filterMap terminal) fuel = true := by
    simp only [mixedScan,Vector.getElem_ofFn,List.all_eq_true]
    intro seed mem
    apply (seed_check_exact _ _ .any seed.2 _ _).mpr
    apply mixed_necessary _ _ a coherent _ _ fuel seed mem
    · intro row used
      obtain ⟨b,written,read⟩ := List.mem_filterMap.mp used
      exact (decode_exact b row read a).mp (held b written)
    · rintro ⟨i,d⟩ used
      obtain ⟨b,written,read⟩ := List.mem_filterMap.mp used
      exact (terminal_exact b i d read a).mp (held b written)
  exact Bool.false_ne_true (fail.symm.trans yes)

#print axioms mixed_rejects


/-- Turn a finite demand unfolding into one finite producer proposal.
All authored bounds will be checked, including unrecognized ones. -/
private def flattenNeeds : Demand → List Demand
  | .inter l r => flattenNeeds l ++ flattenNeeds r
  | .any => []
  | v => [v]

private def recordFields : Demand → List Nat
  | .record r => GroundCheck.labels r
  | _ => []

private def fieldNeeds (label : Nat) : Demand → Option Demand
  | .record r => fieldAt r label
  | _ => none

private def allRecords (ds : List Demand) : Bool :=
  ds.all (fun d => match d with | .record _ => true | _ => false)

private def buildNeutral : Nat → List Demand → MonoTy
  | 0,_ => .never
  | fuel+1, ds =>
    match ds.flatMap flattenNeeds with
    | [] => .any
    | head::rest =>
      let active := head::rest
      if allRecords active then
        let labels := (active.flatMap recordFields).eraseDups
        .record (fields (fun label => buildNeutral fuel (active.filterMap (fieldNeeds label))) labels)
      else if rest.all (fun d => decide (d = head)) then PolarView.producerView head
      else (ProjectionGraph.SignedPaths.closedArrowMeet head rest).getD .never

private def verifiesOriginal (s : Scheme) (a : Assignment s.parameters) : Bool :=
  s.bounds.all (fun b => match b with
    | .subtype p q => SubtypeWitness.check (p.subst a) (q.subst a)
    | .accepts p q => GroundCheck.accepts (p.subst a) (q.subst a))

private theorem original_instance (s : Scheme) (a : Assignment s.parameters)
    (compatible : Intro.Compatible a) (checked : verifiesOriginal s a = true) :
    ∃ t, s.Instance t := by
  refine ⟨s.body.subst a,a,compatible,?_,rfl⟩
  intro b authored
  have yes := List.all_eq_true.mp checked b authored
  cases b with
  | subtype p q => exact SubtypeWitness.check_sound _ _ yes
  | accepts p q => exact (GroundCheck.accepts_iff _ _).mp yes


private abbrev OutputArc (n : Nat) := (Nat ⊕ MonoTy) × Fin n

private def readCallArc {n : Nat} : Bound (Fin n) → Option (Fin n × MonoTy × Fin n)
  | .accepts (.param i) (.arrow input (.param into)) =>
    (CloseWrittenType.close input).map (fun domain => (i,domain,into))
  | _ => none

private theorem read_call_exact {n : Nat} (b : Bound (Fin n)) (i : Fin n) (arg : MonoTy)
    (j : Fin n) (read : readCallArc b = some (i,arg,j)) (a : Assignment n) :
    Apply.Holds a b ↔ Accepts CastTable.empty (a .producer i) (.arrow arg (a .demand j)) := by
  unfold readCallArc at read
  split at read
  · rename_i here input into
    cases seen : CloseWrittenType.close input with
    | none => rw [seen] at read; contradiction
    | some domain =>
      have same : (here,domain,into) = (i,arg,j) := by rw [seen] at read; exact Option.some.inj read
      cases same
      simp only [Apply.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ seen]
  · contradiction

def hasGroundCallArc (s : Scheme) : Bool := s.bounds.any (fun b => (readCallArc b).isSome)

private def mixedOutputEdges {n : Nat} (rows : List (Clause n)) (calls : List (Fin n × MonoTy × Fin n))
    (i : Fin n) : List (OutputArc n) :=
  let reaches := FiniteLowerGraph.sparseRow (aliases rows) i
  (outgoing rows i).map (fun (l,j) => (.inl l,j)) ++
    calls.filterMap (fun (j,input,k) =>
      if FiniteLowerGraph.slotContains reaches j then some (.inr input,k) else none)

private def extendOutput (step : Nat ⊕ MonoTy) (rest : Demand) : Demand :=
  match step with
  | .inl l => .record (.cons l rest .nil)
  | .inr input => .arrow input rest

private theorem output_edge_necessary {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) (a : Assignment n) (agree : Intro.Compatible a)
    (all : ∀ c ∈ rows, c.Holds a)
    (onCall : ∀ e ∈ calls, Accepts CastTable.empty (a .producer e.1) (.arrow e.2.1 (a .demand e.2.2)))
    (i j : Fin n) (label : Nat ⊕ MonoTy) (edge : (label,j) ∈ mixedOutputEdges rows calls i)
    (rest : Demand) (suffix : Accepts CastTable.empty (a .producer j) rest) :
    Accepts CastTable.empty (a .producer i) (extendOutput label rest) := by
  have jump := alias_step rows a agree all
  rcases List.mem_append.mp edge with field | call
  · obtain ⟨⟨l,k⟩,written,read⟩ := List.mem_map.mp field
    change (Sum.inl l,k) = (label,j) at read
    cases read
    obtain ⟨owner,reach,authored⟩ := (outgoing_iff rows i j l).mp written
    exact jump i owner reach _ (all (.edge owner l j) authored CastTable.empty _ (wrap l _ _ suffix))
  · obtain ⟨⟨owner,input,into⟩,authored,found⟩ := List.mem_filterMap.mp call
    change (if FiniteLowerGraph.sparseReached (aliases rows) i owner then
      some (Sum.inr input,into) else none) = some (label,j) at found
    cases h : FiniteLowerGraph.sparseReached (aliases rows) i owner with
    | false => simp [h] at found
    | true =>
      have eq : (Sum.inr input,into) = (label,j) := Option.some.inj (by simpa [h] using found)
      cases eq
      apply jump i owner (by simpa only [FiniteLowerGraph.sparseReached_eq] using h)
      intro depth probe observed
      apply onCall (owner,input,j) authored depth probe
      cases depth <;> cases probe <;> try exact observed
      case zero.call argument result =>
        exact ⟨observed.1,agree j CastTable.empty 0 result (suffix 0 result observed.2)⟩
      case succ.call depth argument result =>
        exact ⟨observed.1,agree j CastTable.empty (depth+1) result (suffix (depth+1) result observed.2)⟩

private abbrev DecisionTable (n : Nat) := Vector Bool n

private def scanOutputLeaves {n : Nat} (leaf : Fin n → List Demand) (t : MonoTy) (i : Fin n) : Bool :=
  (leaf i).all (GroundCheck.accepts t)

private def lookupTable {n : Nat} (label : Nat) :
    List (Nat × DecisionTable n) → Option (DecisionTable n)
  | [] => none
  | (l,v)::rest => if l = label then some v else lookupTable label rest

mutual
  /-- Evaluate the graph on the original finite producer. Reusing one
  table per payload avoids expanding cyclic constraint paths. -/
  private def outputTable {n : Nat} (edge : Fin n → List (OutputArc n)) (leaf : Fin n → List Demand) :
      {p : Polarity} → Ty Empty p → DecisionTable n
    | .producer,.never => Vector.replicate n true
    | .producer,.union left right =>
      let ls := outputTable edge leaf left
      let rs := outputTable edge leaf right
      Vector.ofFn (fun i => ls[i.val] && rs[i.val])
    | .producer,.record fs =>
      let tables := outputFieldTables edge leaf fs
      Vector.ofFn (fun i => scanOutputLeaves leaf (.record fs) i &&
        (edge i).all (fun (label,j) =>
          match label with
          | .inl l => ((lookupTable l tables).map (fun v => v[j.val])).getD false
          | .inr _ => false))
    | .producer,.arrow domain result =>
      let table := outputTable edge leaf result
      Vector.ofFn (fun i => scanOutputLeaves leaf (.arrow domain result) i &&
        (edge i).all (fun (label,j) =>
          match label with
          | .inl _ => false
          | .inr arg => GroundCheck.accepts arg domain && table[j.val]))
    | .producer,t => Vector.ofFn (fun i => scanOutputLeaves leaf t i && (edge i).isEmpty)
    | .demand,_ => Vector.replicate n false
  termination_by structural _ t => t

  private def outputFieldTables {n : Nat} (edge : Fin n → List (OutputArc n)) (leaf : Fin n → List Demand) :
      {p : Polarity} → RecordTy Empty p → List (Nat × DecisionTable n)
    | _,.nil => []
    | _,.cons l v rest => (l,outputTable edge leaf v)::outputFieldTables edge leaf rest
  termination_by structural _ fs => fs
end

private theorem lookup_table_exact {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) {p : Polarity} (fs : RecordTy Empty p) (l : Nat) :
    lookupTable l (outputFieldTables edge leaf fs) = (fieldAt fs l).map (outputTable edge leaf) := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ row =>
      lookupTable l (outputFieldTables edge leaf row) = (fieldAt row l).map (outputTable edge leaf))
    (t := fs)
  case nil => intro _; rfl
  case cons =>
    intro _ f v tail _ ih
    by_cases h : f = l
    · simp [outputFieldTables,lookupTable,fieldAt,h]
    · simp [outputFieldTables,lookupTable,fieldAt,h,ih]
  all_goals intros; trivial

private theorem has_field {fs : RecordTy Empty .producer} {l : Nat} {d : Demand}
    (given : Accepts CastTable.empty (.record fs) (.record (.cons l d .nil))) :
    ∃ v, fieldAt fs l = some v ∧ Accepts CastTable.empty v d :=
  (RecordOrder.record_acceptance _ _ _).mp given l d (by simp [fieldAt])

private def Pulls {n : Nat} (a : Assignment n) (source : MonoTy) (i : Fin n) : Prop :=
  ∀ d, Accepts CastTable.empty (a .producer i) d → Accepts CastTable.empty source d

private def SourceScanProof {n : Nat} (a : Assignment n) (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) {p : Polarity} (ty : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ i, Pulls a ty i → (outputTable edge leaf ty)[i.val] = true
  | .demand => True

private def FieldScanProof {n : Nat} (a : Assignment n) (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  match p with
  | .producer => ∀ l t, fieldAt fs l = some t → SourceScanProof a edge leaf t
  | .demand => True

private theorem scan_leaves_ok {n : Nat} (a : Assignment n) (leaf : Fin n → List Demand)
    (leaves : ∀ i d, d ∈ leaf i → Accepts CastTable.empty (a .producer i) d)
    (t : MonoTy) (i : Fin n) (pull : Pulls a t i) : scanOutputLeaves leaf t i = true := by
  rw [scanOutputLeaves,List.all_eq_true]
  exact fun d occurs => (GroundCheck.accepts_iff _ _).mpr (pull d (leaves i d occurs))

private theorem ordinary_wrong_head {t : MonoTy} (l : Nat) (known : Accepts CastTable.empty t (extendOutput (.inl l) (.any : Demand))) :
    Probe.records.holdsAt CastTable.empty 0 t :=
  known 0 .records True.intro

private theorem call_head_required {t input : MonoTy} (known :
    Accepts CastTable.empty t (extendOutput (.inr input) .any)) :
    (Probe.call .never .trivial).holdsAt CastTable.empty 0 t :=
  known 0 (.call .never .trivial) ⟨True.intro,True.intro⟩

private theorem source_scan_sound {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (a : Assignment n)
    (edges : ∀ i label j, (label,j) ∈ edge i → ∀ d,
      Accepts CastTable.empty (a .producer j) d →
      Accepts CastTable.empty (a .producer i) (extendOutput label d))
    (leaves : ∀ i d, d ∈ leaf i → Accepts CastTable.empty (a .producer i) d)
    (source : MonoTy) (slot : Fin n) (carry : Pulls a source slot) :
    (outputTable edge leaf source)[slot.val] = true := by
  apply (show SourceScanProof a edge leaf source from ?_) slot carry
  apply Ty.rec (motive_1 := fun _ t => SourceScanProof a edge leaf t)
    (motive_2 := fun _ fs => FieldScanProof a edge leaf fs) (t := source)
  case param => intro _ impossible; exact nomatch impossible
  case never =>
    intro p
    cases p
    · intro i _
      simp [outputTable]
    · trivial
  case union =>
    intro l r left right i pull
    simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true]
    exact ⟨left i (fun d accept => ((Order.accepts_union_iff _ _ _ _).mp (pull d accept)).1),
      right i (fun d accept => ((Order.accepts_union_iff _ _ _ _).mp (pull d accept)).2)⟩
  case inter => intros; trivial
  case nil =>
    intro p
    cases p
    · intro l t has
      simp [fieldAt] at has
    · trivial
  case cons =>
    intro p l t tail one later
    cases p
    · intro f u found
      by_cases same : l = f
      · have eq : t = u := by simpa [fieldAt,same] using found
        subst u; exact one
      · exact later f u (by simpa [fieldAt,same] using found)
    · trivial
  case record =>
    intro p fs children
    cases p
    · intro i pull
      simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true]
      refine ⟨scan_leaves_ok a leaf leaves _ i pull,?_⟩
      rintro ⟨label,j⟩ seen
      have test (d : Demand) (h : Accepts CastTable.empty (a .producer j) d) :=
        pull _ (edges i label j seen d h)
      cases label with
      | inl l =>
        change ((lookupTable l (outputFieldTables edge leaf fs)).map (fun v => v[j.val])).getD false = true
        obtain ⟨v,atField,_⟩ := has_field (test .any (FunctionOrder.acceptsAny _ _))
        rw [lookup_table_exact,atField]
        change (outputTable edge leaf v)[j.val] = true
        apply children l v atField j
        intro d holds
        obtain ⟨u,read,accepted⟩ := has_field (test d holds)
        have eq : v = u := Option.some.inj (atField.symm.trans read)
        subst u; exact accepted
      | inr arg =>
        exact False.elim (call_head_required (test .any (FunctionOrder.acceptsAny _ _)))
    · trivial
  case arrow =>
    intro p domain result _ ih
    cases p
    · intro i pull
      simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true]
      refine ⟨scan_leaves_ok a leaf leaves _ i pull,?_⟩
      rintro ⟨label,j⟩ seen
      have test (d : Demand) (h : Accepts CastTable.empty (a .producer j) d) :=
        pull _ (edges i label j seen d h)
      cases label with
      | inl l =>
        exact False.elim (ordinary_wrong_head l (test .any (FunctionOrder.acceptsAny _ _)))
      | inr arg =>
        change (GroundCheck.accepts arg domain && (outputTable edge leaf result)[j.val]) = true
        rw [Bool.and_eq_true]
        refine ⟨(GroundCheck.accepts_iff _ _).mpr
          ((GraphDemandStructure.arrow_acceptance _ _ _ _).mp
            (test .any (FunctionOrder.acceptsAny _ _))).1,?_⟩
        exact ih j (fun d seen => ((GraphDemandStructure.arrow_acceptance _ _ _ _).mp (test d seen)).2)
    · trivial
  all_goals
    first | (intro p key; cases p) | (intro p; cases p)
  all_goals try trivial
  all_goals
    intro i pull
    simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true]
    refine ⟨scan_leaves_ok a leaf leaves _ i pull,?_⟩
    apply List.isEmpty_iff.mpr
    cases written : edge i with
    | nil => rfl
    | cons e tail =>
      obtain ⟨label,j⟩ := e
      have taken : (label,j) ∈ edge i := written.symm ▸ List.mem_cons_self
      have test := pull _ (edges i label j taken _ (FunctionOrder.acceptsAny _ _))
      cases label with
      | inl l => exact False.elim (ordinary_wrong_head l test)
      | inr arg => exact False.elim (call_head_required test)

def groundCallScan (s : Scheme) : Bool :=
  let rows := s.bounds.filterMap decode
  let calls := s.bounds.filterMap readCallArc
  let edges := Vector.ofFn (mixedOutputEdges rows calls)
  let leaves := Vector.ofFn (closedNeeds rows (s.bounds.filterMap terminal))
  (ingress rows).all (fun (i,source) =>
    (outputTable (fun j => edges[j.val]) (fun j => leaves[j.val]) source)[i.val])

/-- Failure of a written field/call path rules out every model;
no inference variable is guessed and unrecognized bounds are harmless here. -/
theorem ground_call_scan_refutes (s : Scheme) (failed : groundCallScan s = false) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨_,a,agree,all,_⟩
  have authored (b : Bound (Fin s.parameters)) (mem : b ∈ s.bounds) : Apply.Holds a b := by
    cases b <;> exact all _ mem
  let rows := s.bounds.filterMap decode
  have modeled (row : Clause s.parameters) (mem : row ∈ rows) : row.Holds a := by
    obtain ⟨b,seen,parsed⟩ := List.mem_filterMap.mp mem
    exact (decode_exact b row parsed a).mp (authored b seen)
  have passed : groundCallScan s = true := by
    simp only [groundCallScan,Vector.getElem_ofFn,List.all_eq_true]
    rintro ⟨i,source⟩ seeded
    refine source_scan_sound _ _ a ?_ ?_ source i ?_
    · intro src label into present d rest
      apply output_edge_necessary _ _ a agree modeled _ src into label present d rest
      rintro ⟨caller,input,result⟩ member
      obtain ⟨b,used,read⟩ := List.mem_filterMap.mp member
      exact (read_call_exact b caller input result read a).mp (authored b used)
    · intro atSlot d present
      obtain ⟨owner,member,reach⟩ := (closed_needs_iff _ _ _ _).mp present
      obtain ⟨b,used,parsed⟩ := List.mem_filterMap.mp member
      exact alias_step rows a agree modeled _ _ reach _ ((terminal_exact b owner d parsed a).mp (authored b used))
    · intro d suffix
      rcases (ingress_iff rows i source).mp seeded with lower | signed
      · exact modeled _ lower CastTable.empty d suffix
      · exact fun k q seen => modeled _ signed k q (agree i CastTable.empty k q (suffix k q seen))
  exact Bool.false_ne_true (failed.symm.trans passed)

/-- Merge the requirements that all actual input values share.
The resulting producer candidate is still checked against every
authored bound, so an unsupported common domain returns no witness. -/
private def commonCallDemand (first : MonoTy) (rest : List MonoTy) : Option Demand :=
  if rest.all (fun t => decide (t = first)) then some (PolarView.demandView first)
  else
    let initial := (first,PolarView.demandView first)
    (rest.foldlM (fun (p,d) next =>
      if p = next then some (p,d) else ProjectionGraph.SignedPaths.closedDomainCommon p next) initial).map Prod.snd

private def closedProofTree {n : Nat} (edge : Fin n → List ((Nat ⊕ MonoTy) × Fin n)) :
    (Fin n → List Demand) → Nat → List (Fin n) → MonoTy
  | _,0,_ => .never
  | leaf,k+1,scope =>
    let steps := scope.flatMap edge
    let fields := (steps.filterMap (fun (edge,_) => edge.getLeft?)).eraseDups
    let calls := steps.filterMap (fun (edge,i) => edge.getRight?.map (fun input => (input,i)))
    let leaves := scope.flatMap leaf
    let shape := if calls.isEmpty then
      if fields.isEmpty then .any else
        .record (fields.foldr (fun l tail =>
          let next := steps.filterMap (fun (f,i) => if f = .inl l then some i else none)
          .cons l (closedProofTree edge leaf k next) tail) .nil)
    else if !fields.isEmpty then .never
    else
      match calls with
      | [] => .any
      | (arg,_)::tail =>
        match commonCallDemand arg (tail.map Prod.fst) with
        | none => .never
        | some demand => .arrow demand (closedProofTree edge leaf k (calls.map Prod.snd))
    if leaves.isEmpty then shape
    else if steps.isEmpty then buildNeutral k.succ leaves
    else buildNeutral (2*k+4) (PolarView.demandView shape :: leaves)

private def tryPairedGroundModel (s : Scheme) (cap : Nat) : Lexical.Assignment s.parameters :=
  let graph := Vector.ofFn (mixedOutputEdges (s.bounds.filterMap decode) (s.bounds.filterMap readCallArc))
  let leaf := Vector.ofFn (closedNeeds (s.bounds.filterMap decode) (s.bounds.filterMap terminal))
  let values := Vector.ofFn (fun i => closedProofTree (fun j => graph[j.val]) (fun j => leaf[j.val]) cap [i])
  fun p i => match p with
  | .producer => values[i.val]
  | .demand => PolarView.demandView values[i.val]

/-- Check a candidate built from the actual mixed record/output edges.
A failed candidate makes no claim; all authored bounds are checked. -/
def groundCallWitness (s : Scheme) (cap : Nat) : Bool :=
  verifiesOriginal s (tryPairedGroundModel s cap)

theorem ground_call_witness_sound (s : Scheme) (cap : Nat) (check : groundCallWitness s cap = true) :
    ∃ t, s.Instance t :=
  original_instance s _ (fun _ => PolarView.demandView_guarantees _) check


private structure FixedGraph (n : Nat) where
  row : Network n
  call : Fin n → List (MonoTy × Fin n)
  choose : Scope n → MonoTy × Demand

private def FixedGraph.arcs {n : Nat} (g : FixedGraph n) (i : Fin n) : List (OutputArc n) :=
  (g.row i).map (fun (l,j) => (.inl l,j)) ++ (g.call i).map (fun (arg,j) => (.inr arg,j))

private def callArcs {n : Nat} (g : FixedGraph n) (s : Scope n) : List (MonoTy × Fin n) :=
  s.flatMap g.call

private def callScope {n : Nat} (g : FixedGraph n) (s : Scope n) : Scope n :=
  (callArcs g s).map Prod.snd

private theorem call_scope_iff {n : Nat} (g : FixedGraph n) (s : Scope n) (j : Fin n) :
    j ∈ callScope g s ↔ ∃ input, (input,j) ∈ callArcs g s := by
  constructor
  · intro seen
    obtain ⟨⟨input,v⟩,h,e⟩ := List.mem_map.mp seen
    cases e
    exact ⟨input,h⟩
  · rintro ⟨input,seen⟩
    exact List.mem_map.mpr ⟨(input,j),seen,rfl⟩

private def FixedGraph.domain {n : Nat} (g : FixedGraph n) (s : Scope n) : (p : Polarity) → Ty Empty p.flip
  | .producer => (g.choose s).2
  | .demand => (g.choose s).1

private abbrev ExactChoice {n : Nat} (g : FixedGraph n) : Prop :=
  ∀ s k (q : Probe),
    (q.holdsAt CastTable.empty k (g.choose s).1 ↔ q.holdsAt CastTable.empty k (g.choose s).2) ∧
    (q.holdsAt CastTable.empty k (g.choose s).1 ↔
      ∀ edge ∈ callArcs g s, q.holdsAt CastTable.empty k edge.1)

/-- Only a proof uses the witness; the inference result remains the
original finite scheme and does not allocate this unfolded tree. -/
private def fixedCut {n : Nat} (g : FixedGraph n) {p : Polarity} :
    Nat → Scope n → Ty Empty p
  | 0,_ => .never
  | k+1,s =>
    let ls := keys g.row s
    let out := callScope g s
    match ls,out with
    | [],[] => .any
    | [],_::_ => .arrow (g.domain s p) (fixedCut g k out)
    | _::_,[] => .record (fields (fun l => fixedCut g k (targets g.row s l)) ls)
    | _::_,_::_ => .never

private theorem fixed_cut_views {n : Nat} (g : FixedGraph n) (depth : Nat) (s : Scope n)
    (picked : ExactChoice g)
    (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (fixedCut g depth s : MonoTy) ↔ q.holdsAt c k (fixedCut g depth s : Demand) := by
  induction depth generalizing s q with
  | zero => cases k <;> cases q <;> rfl
  | succ depth ih =>
    cases names : keys g.row s with
    | nil =>
      cases out : callScope g s with
      | nil => simp only [fixedCut,names,out]; cases k <;> cases q <;> rfl
      | cons j rest =>
        simp only [fixedCut,names,out]
        cases k <;> cases q <;> try rfl
        case zero.call argument result =>
          change (True ∧ result.holdsAt c 0 (fixedCut g depth (j::rest) : MonoTy)) ↔
            (True ∧ result.holdsAt c 0 (fixedCut g depth (j::rest) : Demand))
          exact and_congr_right (fun _ => ih _ result)
        case succ.call k argument result =>
          change ((∀ q : Probe, q.holdsAt CastTable.empty k (g.choose s).2 → q.holdsAt c k argument) ∧
            result.holdsAt c (k+1) (fixedCut g depth (j::rest) : MonoTy)) ↔
            ((∀ q : Probe, q.holdsAt CastTable.empty k (g.choose s).1 → q.holdsAt c k argument) ∧
              result.holdsAt c (k+1) (fixedCut g depth (j::rest) : Demand))
          exact and_congr
            ⟨fun holds q seen => holds q ((picked s _ _).1.mp seen),
             fun holds q seen => holds q ((picked s _ _).1.mpr seen)⟩ (ih _ _)
    | cons l ls =>
      cases out : callScope g s with
      | cons j rest => simp only [fixedCut,names,out]; cases k <;> cases q <;> rfl
      | nil =>
        simp only [fixedCut,names,out]
        cases q <;> try (cases k <;> rfl)
        case field label result =>
          rw [holds_field,holds_field,fields_read,fields_read]
          by_cases written : label ∈ l::ls
          · simp [written,ih]
          · simp [written]

private def Cover {n : Nat} (g : FixedGraph n) (more less : Scope n) : Prop :=
  (∀ e ∈ Expanded g.row less, e ∈ Expanded g.row more) ∧
  (∀ j ∈ callArcs g less, j ∈ callArcs g more)

private theorem fixed_cover_of_subset {n : Nat} (g : FixedGraph n) {more less : Scope n}
    (h : ∀ j ∈ less, j ∈ more) : Cover g more less := by
  constructor
  · intro edge mem
    obtain ⟨i,there,found⟩ := List.mem_flatMap.mp mem
    exact List.mem_flatMap.mpr ⟨i,h i there,found⟩
  · intro edge mem
    obtain ⟨i,there,found⟩ := List.mem_flatMap.mp mem
    exact List.mem_flatMap.mpr ⟨i,h i there,found⟩

private theorem fixed_keys_more {n : Nat} (g : FixedGraph n) (s t : Scope n)
    (more : Cover g s t) (l : Nat) (there : l ∈ keys g.row t) :
    l ∈ keys g.row s := by
  obtain ⟨j,w⟩ := (key_iff g.row t l).mp there
  exact (key_iff g.row s l).mpr ⟨j,more.1 _ w⟩

private theorem fixed_targets_more {n : Nat} (g : FixedGraph n) {s t : Scope n}
    (more : Cover g s t) (l : Nat) :
    Cover g (targets g.row s l) (targets g.row t l) := by
  apply fixed_cover_of_subset
  intro j there
  exact (target_iff g.row s l j).mpr (more.1 _ ((target_iff g.row t l j).mp there))

-- Stronger than subtyping: keep every exposed probe in every cast table.
private abbrev OutputIncludes (source target : MonoTy) : Prop :=
  ∀ c k (q : Probe), q.holdsAt c k target → q.holdsAt c k source

private theorem fixed_cut_monotone {n : Nat} (g : FixedGraph n) (short long : Nat)
    (depths : short ≤ long) (s t : Scope n) (more : Cover g s t)
    (picked : ExactChoice g) :
    OutputIncludes (fixedCut g short s) (fixedCut g long t) := by
  induction short generalizing long s t with
  | zero => exact fun c k q _ => FunctionOrder.neverProbe c k q
  | succ short ih =>
    cases long with
    | zero => omega
    | succ long =>
      have length : short ≤ long := Nat.le_of_succ_le_succ depths
      have keyContains : ∀ l ∈ keys g.row t, l ∈ keys g.row s := fixed_keys_more g s t more
      have callContains (j : Fin n) (mem : j ∈ callScope g t) : j ∈ callScope g s := by
        obtain ⟨arg,arc⟩ := (call_scope_iff g t j).mp mem
        exact (call_scope_iff g s j).mpr ⟨arg,more.2 _ arc⟩
      cases ks : keys g.row s with
      | nil =>
        cases kt : keys g.row t with
        | cons l ls =>
          have h := keyContains l (kt.symm ▸ List.mem_cons_self)
          simp [ks] at h
        | nil =>
          cases cs : callScope g s with
          | nil =>
            cases ct : callScope g t with
            | nil => simp only [fixedCut,ks,kt,cs,ct]; exact fun _ _ _ h => h
            | cons j js =>
              have h := callContains j (ct.symm ▸ List.mem_cons_self)
              simp [cs] at h
          | cons j js =>
            cases ct : callScope g t with
            | nil =>
              simp only [fixedCut,kt,ct]
              intro c k q h
              cases k <;> cases q <;> (first | exact triv _ _ _ | contradiction)
            | cons a as =>
              simp only [fixedCut,ks,kt,cs,ct]
              have outMonotone : OutputIncludes (fixedCut g short (j::js)) (fixedCut g long (a::as)) := by
                apply ih _ length _ _ (fixed_cover_of_subset _ ?_)
                intro x occurs
                exact cs ▸ callContains x (ct.symm ▸ occurs)
              intro c k q h
              cases k <;> cases q <;> try exact h
              case zero.call argument result =>
                exact ⟨h.1,outMonotone c 0 result h.2⟩
              case succ.call k argument result =>
                refine ⟨fun q obs => h.1 q ?_,outMonotone c (k+1) result h.2⟩
                apply (picked t k q).1.mp
                refine (picked t k q).2.mpr (fun e mem => ?_)
                exact (picked s k q).2.mp ((picked s k q).1.mpr obs) e (more.2 e mem)
      | cons l ls =>
        cases cs : callScope g s with
        | cons j js =>
          simp only [fixedCut,ks,cs]
          exact fun c k q _ => FunctionOrder.neverProbe c k q
        | nil =>
          have ct : callScope g t = [] := by
            cases out : callScope g t with
            | nil => rfl
            | cons a as =>
              have h := callContains a (out.symm ▸ List.mem_cons_self)
              simp [cs] at h
          cases kt : keys g.row t with
          | nil =>
            simp only [fixedCut,kt,ct]
            intro c k q h
            cases k <;> cases q <;> (first | exact triv _ _ _ | contradiction)
          | cons a as =>
            simp only [fixedCut,ks,kt,cs,ct]
            intro c k q h
            cases q <;> try solve | (cases k <;> exact h)
            case field f result =>
              rw [holds_field,fields_read] at h ⊢
              by_cases present : f ∈ a::as
              · have larger : f ∈ l::ls := ks ▸ keyContains f (kt.symm ▸ present)
                simp only [present,larger,ite_true,Option.some.injEq] at h ⊢
                obtain ⟨_,rfl,observed⟩ := h
                exact ⟨_,rfl,ih long length _ _ (fixed_targets_more g more f) c k result observed⟩
              · simp [present] at h

#print axioms fixed_cut_views
#print axioms fixed_cut_monotone




mutual
  private def outputHeight {p : Polarity} : Ty Empty p → Nat
    | .arrow _ result => 1 + outputHeight result
    | .record fs => 1 + outputRowHeight fs
    | .union l r => max (outputHeight l) (outputHeight r)
    | .inter l r => max (outputHeight l) (outputHeight r)
    | _ => 0
  termination_by structural t => t
  private def outputRowHeight {p : Polarity} : RecordTy Empty p → Nat
    | .nil => 0
    | .cons _ value rest => max (outputHeight value) (outputRowHeight rest)
  termination_by structural fs => fs
end

private abbrev FullOutputScan {n : Nat} (g : FixedGraph n) (t : MonoTy) (i : Fin n) : Prop :=
  (outputTable g.arcs (fun _ => []) t)[i.val] = true

private def TreeSupply {n : Nat} (g : FixedGraph n) {p : Polarity} (ty : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ depth scope, outputHeight ty < depth →
    (∀ i ∈ scope, FullOutputScan g ty i) → OutputIncludes ty (fixedCut g depth scope)
  | .demand => True

private def FieldSupply {n : Nat} (g : FixedGraph n) {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  match p with
  | .producer => ∀ l t, fieldAt fs l = some t →
    outputHeight t ≤ outputRowHeight fs ∧ TreeSupply g t
  | .demand => True

private theorem includes_any (source : MonoTy) : OutputIncludes source .any := by
  intro c k q h
  cases k <;> cases q <;> (first | exact triv _ _ _ | contradiction)

private theorem expanded_row {n : Nat} (g : FixedGraph n) (s : Scope n) (l : Nat) (j : Fin n)
    (found : (l,j) ∈ Expanded g.row s) :
    ∃ i ∈ s, ((.inl l : Nat ⊕ MonoTy),j) ∈ g.arcs i := by
  obtain ⟨i,there,read⟩ := List.mem_flatMap.mp found
  exact ⟨i,there,List.mem_append_left _ (List.mem_map.mpr ⟨_,read,rfl⟩)⟩

private theorem expanded_call {n : Nat} (g : FixedGraph n) (s : Scope n) (arg : MonoTy) (j : Fin n)
    (found : (arg,j) ∈ callArcs g s) :
    ∃ i ∈ s, ((.inr arg : Nat ⊕ MonoTy),j) ∈ g.arcs i := by
  obtain ⟨i,there,read⟩ := List.mem_flatMap.mp found
  exact ⟨i,there,List.mem_append_right _ (List.mem_map.mpr ⟨_,read,rfl⟩)⟩

private theorem passed_record_edge {n : Nat} (g : FixedGraph n)
    (fs : RecordTy Empty .producer) (i j : Fin n) (label : Nat ⊕ MonoTy)
    (accept : FullOutputScan g (.record fs) i) (here : (label,j) ∈ g.arcs i) :
    match label with
    | .inl l => ∃ t, fieldAt fs l = some t ∧ FullOutputScan g t j
    | .inr _ => False := by
  simp only [FullOutputScan,outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true] at accept
  have test := accept.2 (label,j) here
  cases label with
  | inr _ => contradiction
  | inl l =>
    change ((lookupTable l (outputFieldTables g.arcs (fun _ => []) fs)).map
      (fun v => v[j.val])).getD false = true at test
    rw [lookup_table_exact] at test
    cases field : fieldAt fs l with
    | none => rw [field] at test; contradiction
    | some v => rw [field] at test; exact ⟨v,field,test⟩

private theorem passed_call_edge {n : Nat} (g : FixedGraph n)
    (d : Demand) (out : MonoTy) (i j : Fin n) (label : Nat ⊕ MonoTy)
    (accept : FullOutputScan g (.arrow d out) i) (here : (label,j) ∈ g.arcs i) :
    match label with
    | .inl _ => False
    | .inr arg => Accepts CastTable.empty arg d ∧ FullOutputScan g out j := by
  simp only [FullOutputScan,outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true] at accept
  have test := accept.2 (label,j) here
  cases label with
  | inl _ => contradiction
  | inr arg =>
    have joint := (Bool.and_eq_true _ _).mp test
    exact ⟨(GroundCheck.accepts_iff _ _).mp joint.1,joint.2⟩

private theorem fixed_supply_of_scan {n : Nat} (g : FixedGraph n)
    (picked : ExactChoice g)
    (t : MonoTy) (depth : Nat) (scope : Scope n) (high : outputHeight t < depth)
    (passed : ∀ i ∈ scope, FullOutputScan g t i) :
    OutputIncludes t (fixedCut g depth scope) := by
  apply (show TreeSupply g t from ?_) depth scope high passed
  apply Ty.rec (motive_1 := fun _ t => TreeSupply g t)
    (motive_2 := fun _ fs => FieldSupply g fs) (t := t)
  case param => intro _ impossible; exact nomatch impossible
  case inter => intros; trivial
  case never =>
    intro p
    cases p
    · exact fun _ _ _ _ c k q _ => FunctionOrder.neverProbe c k q
    · trivial
  case union =>
    intro left right leftIH rightIH cap s depthOK okay c k q seen
    have fits (i : Fin n) (mem : i ∈ s) : FullOutputScan g left i ∧ FullOutputScan g right i := by
      simpa only [FullOutputScan,outputTable,Vector.getElem_ofFn,Bool.and_eq_true] using okay i mem
    have smaller : outputHeight left < cap ∧ outputHeight right < cap := by
      simp only [outputHeight] at depthOK; omega
    exact (show q.holdsAt c k (.union left right : MonoTy) from by
      have hl := leftIH cap s smaller.1 (fun i mem => (fits i mem).1) c k q seen
      have hr := rightIH cap s smaller.2 (fun i mem => (fits i mem).2) c k q seen
      cases k <;> cases q <;> first | exact True.intro | exact ⟨hl,hr⟩)
  case nil =>
    intro p; cases p
    · intro l t h; contradiction
    · trivial
  case cons =>
    intro p a field rest hfield hrest
    cases p
    · intro l t h
      by_cases eq : a = l
      · have same : field = t := by simpa [fieldAt,eq] using h
        subst t
        exact ⟨by simp only [outputRowHeight]; omega,hfield⟩
      · obtain ⟨smaller,step⟩ := hrest l t (by simpa [fieldAt,eq] using h)
        exact ⟨by simp only [outputRowHeight]; omega,step⟩
    · trivial
  case record =>
    intro p fs child
    cases p
    · intro cap s depthOK okay
      cases cap with
      | zero => omega
      | succ cap =>
        have callsEmpty : callScope g s = [] := by
          cases cs : callScope g s with
          | nil => rfl
          | cons j js =>
            obtain ⟨arg,arc⟩ := (call_scope_iff g s j).mp (cs.symm ▸ List.mem_cons_self)
            obtain ⟨i,inScope,edge⟩ := expanded_call g s arg j arc
            exact False.elim (passed_record_edge g fs i j (.inr arg) (okay i inScope) edge)
        cases ks : keys g.row s with
        | nil => simpa only [fixedCut,ks,callsEmpty] using includes_any (.record fs)
        | cons label labels =>
          simp only [fixedCut,ks,callsEmpty]
          intro c k q test
          cases q <;> try solve | (cases k <;> exact test)
          case field f result =>
            rw [holds_field,fields_read] at test
            rw [holds_field]
            by_cases there : f ∈ label::labels
            · obtain ⟨j,extra⟩ := (key_iff g.row s f).mp (ks.symm ▸ there)
              obtain ⟨owner,member,edge⟩ := expanded_row g s f j extra
              obtain ⟨field,stored,_⟩ := passed_record_edge g fs owner j (.inl f) (okay owner member) edge
              rw [stored]
              simp only [Option.some.injEq]
              simp only [there,ite_true,Option.some.injEq] at test
              obtain ⟨below,recur⟩ := child f field stored
              have small : outputHeight field < cap := by simp only [outputHeight] at depthOK; omega
              have all : ∀ j ∈ targets g.row s f, FullOutputScan g field j := by
                intro j desired
                obtain ⟨i,inScope,arc⟩ := expanded_row g s f j ((target_iff g.row s f j).mp desired)
                obtain ⟨u,h,passes⟩ := passed_record_edge g fs i j (.inl f) (okay i inScope) arc
                rw [stored] at h
                exact (Option.some.inj h).symm ▸ passes
              obtain ⟨_,rfl,observed⟩ := test
              exact ⟨_,rfl,recur cap _ small all c k result observed⟩
            · simp [there] at test
    · trivial
  case arrow =>
    intro p domain result _ recur
    cases p
    · intro cap s depthOK okay
      cases cap with
      | zero => omega
      | succ cap =>
        have fieldsEmpty : keys g.row s = [] := by
          cases ks : keys g.row s with
          | nil => rfl
          | cons f fs =>
            obtain ⟨j,found⟩ := (key_iff g.row s f).mp (ks.symm ▸ List.mem_cons_self)
            obtain ⟨i,member,arc⟩ := expanded_row g s f j found
            exact False.elim (passed_call_edge g domain result i j (.inl f) (okay i member) arc)
        cases calls : callScope g s with
        | nil => simpa only [fixedCut,fieldsEmpty,calls] using includes_any (.arrow domain result)
        | cons j js =>
          have small : outputHeight result < cap := by simp only [outputHeight] at depthOK; omega
          have out (arg : MonoTy) (x : Fin n) (mem : (arg,x) ∈ callArcs g s) :
              Accepts CastTable.empty arg domain ∧ FullOutputScan g result x := by
            obtain ⟨i,member,arc⟩ := expanded_call g s arg x mem
            exact passed_call_edge g domain result i x (.inr arg) (okay i member) arc
          have all (i : Fin n) (mem : i ∈ j::js) : FullOutputScan g result i := by
            obtain ⟨arg,seen⟩ := (call_scope_iff g s i).mp (calls.symm ▸ mem)
            exact (out arg i seen).2
          have fits (k : Nat) (q : Probe) (want : q.holdsAt CastTable.empty k domain) :
              q.holdsAt CastTable.empty k (g.choose s).2 :=
            (picked s k q).1.mp ((picked s k q).2.mpr (fun (arg,i) mem => (out arg i mem).1 k q want))
          have includes := recur cap (j::js) small all
          simp only [fixedCut,fieldsEmpty,calls]
          intro c k q seen
          cases k <;> cases q <;> try exact seen
          case zero.call argument probe =>
            exact ⟨seen.1,includes c 0 probe seen.2⟩
          case succ.call k argument probe =>
            exact ⟨fun q want => seen.1 q (fits k q want),
              includes c (k+1) probe seen.2⟩
    · trivial
  all_goals
    first | (intro p key; cases p) | (intro p; cases p)
  all_goals try trivial
  all_goals
    intro cap s heightOK passes
    cases cap with
    | zero => omega
    | succ cap =>
      have noneAt (i : Fin n) (mem : i ∈ s) : g.arcs i = [] := by
        have pass := passes i mem
        simp only [FullOutputScan,outputTable,Vector.getElem_ofFn,Bool.and_eq_true] at pass
        exact List.isEmpty_iff.mp pass.2
      have fk : keys g.row s = [] := by
        cases named : keys g.row s with
        | nil => rfl
        | cons f fs =>
          obtain ⟨j,found⟩ := (key_iff g.row s f).mp (named.symm ▸ List.mem_cons_self)
          obtain ⟨i,mem,arc⟩ := expanded_row g s f j found
          rw [noneAt i mem] at arc
          exact False.elim (List.not_mem_nil arc)
      have ck : callScope g s = [] := by
        cases found : callScope g s with
        | nil => rfl
        | cons j js =>
          obtain ⟨arg,edge⟩ := (call_scope_iff g s j).mp (found.symm ▸ List.mem_cons_self)
          obtain ⟨i,mem,arc⟩ := expanded_call g s arg j edge
          rw [noneAt i mem] at arc
          exact False.elim (List.not_mem_nil arc)
      simpa only [fixedCut,fk,ck] using includes_any _

#print axioms fixed_supply_of_scan




private theorem fixed_cut_record {n : Nat} (g : FixedGraph n) (limit : Nat) (i j : Fin n) (l : Nat)
    (edge : (l,j) ∈ g.row i) (picked : ExactChoice g) :
    OutputIncludes (fixedCut g limit [i]) (.record (.cons l (fixedCut g limit [j]) .nil)) := by
  cases limit with
  | zero => exact fun c k q _ => FunctionOrder.neverProbe c k q
  | succ cap =>
    have here : (l,j) ∈ Expanded g.row [i] := List.mem_flatMap.mpr ⟨i,List.mem_cons_self,edge⟩
    have named := (key_iff g.row [i] l).mpr ⟨j,here⟩
    cases ls : keys g.row [i] with
    | nil => simp [ls] at named
    | cons f fs =>
      cases out : callScope g [i] with
      | cons j js =>
        simp only [fixedCut,ls,out]
        exact fun c k q _ => FunctionOrder.neverProbe c k q
      | nil =>
        have fits : OutputIncludes (fixedCut g cap (targets g.row [i] l)) (fixedCut g (cap+1) [j]) :=
          fixed_cut_monotone g cap (cap+1) (by omega) _ _ (fixed_cover_of_subset _ (by
            intro x mem
            have eq : x = j := List.mem_singleton.mp mem
            subst x
            exact (target_iff g.row [i] l j).mpr here)) picked
        rw [show (fixedCut g (cap+1) [i] : MonoTy) =
            .record (fields (fun x => fixedCut g cap (targets g.row [i] x)) (f::fs)) by simp [fixedCut,ls,out]]
        intro c k q seen
        cases q <;> try solve | (cases k <;> exact seen)
        case field label test =>
          rw [holds_field] at seen
          rw [holds_field,fields_read]
          by_cases equal : l = label
          · subst label
            simp only [fieldAt,ite_true,Option.some.injEq] at seen
            simp only [show l ∈ f::fs from ls ▸ named,ite_true]
            obtain ⟨_,rfl,obs⟩ := seen
            exact ⟨_,rfl,fits c k test obs⟩
          · simp [fieldAt,equal] at seen

private theorem fixed_cut_call {n : Nat} (g : FixedGraph n) (limit : Nat) (i j : Fin n)
    (arg : MonoTy) (picked : ExactChoice g) (edge : (arg,j) ∈ g.call i) :
    Accepts CastTable.empty (fixedCut g limit [i]) (.arrow arg (fixedCut g limit [j])) := by
  cases limit with
  | zero => exact Order.never_accepts_all_demands _ _
  | succ cap =>
    have arc : (arg,j) ∈ callArcs g [i] := List.mem_flatMap.mpr ⟨i,List.mem_cons_self,edge⟩
    have here := (call_scope_iff g [i] j).mpr ⟨arg,arc⟩
    cases out : callScope g [i] with
    | nil => simp [out] at here
    | cons v vs =>
      cases ls : keys g.row [i] with
      | cons f fs =>
        rw [show (fixedCut g (cap+1) [i] : MonoTy) = .never by simp [fixedCut,ls,out]]
        exact Order.never_accepts_all_demands _ _
      | nil =>
        have fits : OutputIncludes (fixedCut g cap (v::vs)) (fixedCut g (cap+1) [j]) :=
          fixed_cut_monotone g cap (cap+1) (by omega) _ _ (fixed_cover_of_subset _ (by
            intro x mem
            have eq : x = j := List.mem_singleton.mp mem
            subst x
            exact out ▸ here)) picked
        rw [show (fixedCut g (cap+1) [i] : MonoTy) =
          .arrow (g.choose [i]).2 (fixedCut g cap (v::vs)) by simp [fixedCut,ls,out,FixedGraph.domain]]
        apply FunctionOrder.arrow_accepts_intro
        · exact fun k q h => (picked [i] k q).2.mp ((picked [i] k q).1.mpr h) (arg,j) arc
        · exact fun k q h => fits _ _ _ ((fixed_cut_views g (cap+1) [j] picked _ _ _).mpr h)

#print axioms fixed_cut_record
#print axioms fixed_cut_call

open ProjectionGraph.SignedPaths (ClosedCallDomain)

private def chooseClosedCallDomain {n : Nat} (arcs : List (MonoTy × Fin n)) : ClosedCallDomain :=
  (arcs.map (fun edge => ClosedCallDomain.normalize edge.1)).foldr
    ClosedCallDomain.common ClosedCallDomain.bottom

private theorem chosen_closed_domain_observes {n : Nat} (arcs : List (MonoTy × Fin n))
    (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k ((chooseClosedCallDomain arcs).ty .producer) ↔
      ∀ e ∈ arcs, q.holdsAt CastTable.empty k e.1 := by
  induction arcs with
  | nil =>
    exact ⟨fun _ _ w => False.elim (List.not_mem_nil w),fun _ => FunctionOrder.neverProbe _ _ _⟩
  | cons first rest ih =>
    have combined : chooseClosedCallDomain (first::rest) =
        (ClosedCallDomain.normalize first.1).common (chooseClosedCallDomain rest) := rfl
    rw [combined,ClosedCallDomain.common_exact,← ClosedCallDomain.normalize_observations,List.forall_mem_cons,ih]

private def closedDomainChoice {n : Nat} (arcs : List (MonoTy × Fin n)) : MonoTy × Demand :=
  let domain := chooseClosedCallDomain arcs
  (domain.ty .producer,domain.ty .demand)

private def reachableCallTargets {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) (i : Fin n) : List (MonoTy × Fin n) :=
  let reach := FiniteLowerGraph.sparseRow (aliases rows) i
  calls.filterMap (fun (owner,input,target) =>
    if FiniteLowerGraph.slotContains reach owner then some (input,target) else none)

private theorem reachable_call_targets_iff {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) (arg : MonoTy) (i j : Fin n) :
    (arg,j) ∈ reachableCallTargets rows calls i ↔ ∃ owner, (owner,arg,j) ∈ calls ∧
      FiniteLowerGraph.reached (aliases rows) n i owner = true := by
  simp only [reachableCallTargets,List.mem_filterMap]
  constructor
  · rintro ⟨⟨owner,input,result⟩,haveIt,read⟩
    change (if FiniteLowerGraph.sparseReached (aliases rows) i owner
      then some (input,result) else none) = some (arg,j) at read
    split at read
    · rename_i seen
      cases (Option.some.inj read)
      exact ⟨owner,haveIt,by simpa only [FiniteLowerGraph.sparseReached_eq] using seen⟩
    · contradiction
  · rintro ⟨owner,haveIt,reaches⟩
    refine ⟨(owner,arg,j),haveIt,?_⟩
    change (if FiniteLowerGraph.sparseReached (aliases rows) i owner
      then some (arg,j) else none) = some (arg,j)
    simp [FiniteLowerGraph.sparseReached_eq,reaches]

private def makeFixedGraph {n : Nat} (rows : List (Clause n)) (calls : List (Fin n × MonoTy × Fin n)) :
    FixedGraph n :=
  let call := reachableCallTargets rows calls
  ⟨outgoing rows,call,fun s => closedDomainChoice (s.flatMap call)⟩

private theorem exact_choice_for_graph {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) : ExactChoice (makeFixedGraph rows calls) := by
  intro scope k q
  exact ⟨ClosedCallDomain.paired _ CastTable.empty k q,chosen_closed_domain_observes _ k q⟩

private theorem fixed_graph_is_authored {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n))
    (i j : Fin n) (label : Nat ⊕ MonoTy)
    (read : (label,j) ∈ (makeFixedGraph rows calls).arcs i) :
    (label,j) ∈ mixedOutputEdges rows calls i := by
  rcases List.mem_append.mp read with field | call
  · exact List.mem_append_left _ field
  · obtain ⟨⟨arg,dest⟩,written,eq⟩ := List.mem_map.mp call
    change (Sum.inr arg,dest) = (label,j) at eq
    cases eq
    obtain ⟨owner,parsed,reachable⟩ := (reachable_call_targets_iff rows calls arg i j).mp written
    apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨(owner,arg,j),parsed,?_⟩
    change (if FiniteLowerGraph.sparseReached (aliases rows) i owner then
      some (Sum.inr arg,j) else none) = some (Sum.inr arg,j)
    simp [FiniteLowerGraph.sparseReached_eq,reachable]

private theorem fixed_alias_cover {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n))
    (i j : Fin n) (sign : Bool) (written : Clause.alias i j sign ∈ rows) :
    Cover (makeFixedGraph rows calls) [i] [j] := by
  constructor
  · intro e read
    simpa only [Expanded,List.flatMap_cons,List.flatMap_nil,List.append_nil,makeFixedGraph] using
      alias_contains_outgoing rows i j sign written e (by
        simpa only [Expanded,List.flatMap_cons,List.flatMap_nil,List.append_nil,makeFixedGraph] using read)
  · rintro ⟨arg,target⟩ relay
    simp only [callArcs,List.flatMap_cons,List.flatMap_nil,List.append_nil,makeFixedGraph] at relay ⊢
    obtain ⟨owner,authored,found⟩ := (reachable_call_targets_iff _ _ _ _ _).mp relay
    have first := FiniteLowerGraph.reaches_after_edge (aliases rows) n
      (FiniteLowerGraph.closes_at_slots _) i (i,j) ((aliases_iff rows i j).mpr ⟨sign,written⟩)
      (FiniteLowerGraph.reaches_self _ n i)
    exact (reachable_call_targets_iff _ _ _ _ _).mpr
      ⟨owner,authored,FiniteLowerGraph.reached_contains_tail _ _ _ first n _ found⟩

private def fixedScan {n : Nat} (rows : List (Clause n)) (calls : List (Fin n × MonoTy × Fin n))
    : Bool :=
  let edges := Vector.ofFn (makeFixedGraph rows calls).arcs
  (ingress rows).all (fun (i,src) => (outputTable (fun j => edges[j.val]) (fun _ => []) src)[i.val])

private abbrev HoldsWrittenCall {n : Nat} (a : Assignment n) (e : Fin n × MonoTy × Fin n) : Prop :=
  Accepts CastTable.empty (a .producer e.1) (.arrow e.2.1 (a .demand e.2.2))

private theorem fixed_scan_exact {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) :
    fixedScan rows calls = true ↔ ∃ a : Assignment n,
      Intro.Compatible a ∧ (∀ row ∈ rows, row.Holds a) ∧ (∀ call ∈ calls, HoldsWrittenCall a call) := by
  let g := makeFixedGraph rows calls
  have picked : ExactChoice g := exact_choice_for_graph rows calls
  have scan :
      fixedScan rows calls = true ↔ ∀ e ∈ ingress rows, FullOutputScan g e.2 e.1 := by
    simp only [fixedScan,Vector.getElem_ofFn,List.all_eq_true,FullOutputScan,g]
  rw [scan]
  constructor
  · intro positive
    let limit := clearance (fun (r : Fin n × MonoTy) => outputHeight r.2) (ingress rows)
    let a : Assignment n := fun p i => fixedCut g (p := p) limit [i]
    have same (i : Fin n) (c : CastTable) (k : Nat) (q : Probe) :
        q.holdsAt c k (a .producer i) ↔ q.holdsAt c k (a .demand i) :=
      fixed_cut_views _ _ _ picked c k q
    have liftSub (p q : MonoTy) (more : OutputIncludes p q) : Subtype p q :=
      fun c d accepts k probe h => more c k probe (accepts k probe h)
    have lower (i : Fin n) (src : MonoTy) (seed : (i,src) ∈ ingress rows) :
        OutputIncludes src (a .producer i) :=
      fixed_supply_of_scan g picked src limit [i]
        (below_clearance (fun (r : Fin n × MonoTy) => outputHeight r.2) _ _ seed)
        (fun v hv => List.mem_singleton.mp hv ▸ positive (i,src) seed)
    refine ⟨a,fun i c k q => (same i c k q).mp,?_,?_⟩
    · intro row written
      cases row with
      | edge i label j =>
        have arc := (outgoing_iff rows i j label).mpr ⟨i,FiniteLowerGraph.reaches_self _ n i,written⟩
        exact liftSub _ _ (fixed_cut_record g limit i j label arc picked)
      | alias i j sign =>
        have preserves : OutputIncludes (a .producer i) (a .producer j) :=
          fixed_cut_monotone g limit limit (Nat.le_refl _) _ _
            (fixed_alias_cover rows calls i j sign written) picked
        cases sign with
        | false => exact liftSub _ _ preserves
        | true => exact fun k q h => preserves _ _ _ ((same j _ _ _).mpr h)
      | lower i src =>
        exact liftSub _ _ (lower i src ((ingress_iff rows i src).mpr (.inl written)))
      | signed i src =>
        exact fun k q h => lower i src ((ingress_iff rows i src).mpr (.inr written)) _ _ _ ((same i _ _ _).mpr h)
    · rintro ⟨i,dom,j⟩ written
      exact fixed_cut_call g limit i j dom picked ((reachable_call_targets_iff _ _ _ _ _).mpr
        ⟨i,written,FiniteLowerGraph.reaches_self _ n i⟩)
  · rintro ⟨a,agree,modeled,authored⟩ ⟨i,src⟩ seed
    refine source_scan_sound g.arcs (fun _ => []) a ?_ ?_ src i ?_
    · intro j step target occurs d h
      exact output_edge_necessary rows calls a agree modeled authored j target step
        (fixed_graph_is_authored _ _ _ _ _ occurs) d h
    · intro _ _ impossible
      exact False.elim (List.not_mem_nil impossible)
    · intro d h
      rcases (ingress_iff rows i src).mp seed with lower | signed
      · exact modeled _ lower CastTable.empty d h
      · exact fun k q test => modeled _ signed k q (agree i CastTable.empty k q (h k q test))

/-- Membership uses only the closed domain grammar and the written
rows. In particular it does not run a seed test. -/
def fixedOutputGrammar (s : Scheme) : Bool :=
  let calls := s.bounds.filterMap readCallArc
  !calls.isEmpty && s.bounds.all (fun b => (decode b).isSome || (readCallArc b).isSome)

/-- A recognized packet has an exact depth-independent output scan.
Unrecognized packets still use the original-bounds check. -/
def checkFixedOutputs (s : Scheme) : Option Bool :=
  if fixedOutputGrammar s then
    some (fixedScan (s.bounds.filterMap decode) (s.bounds.filterMap readCallArc))
  else none

theorem fixed_output_grammar_decides (s : Scheme) :
    (checkFixedOutputs s).isSome = fixedOutputGrammar s := by
  simp only [checkFixedOutputs]
  split <;> simp_all

theorem check_fixed_outputs_exact (s : Scheme) (v : Bool) (returned : checkFixedOutputs s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  unfold checkFixedOutputs at returned
  split at returned
  · rename_i belongs
    have forms : (s.bounds.all (fun b => (decode b).isSome || (readCallArc b).isSome)) = true :=
      (Bool.and_eq_true_iff.mp belongs).2
    rw [← Option.some.inj returned, fixed_scan_exact]
    constructor
    · rintro ⟨a,agree,rows,calls⟩
      refine ⟨s.body.subst a,a,agree,?_,rfl⟩
      intro b mem
      have test := List.all_eq_true.mp forms b mem
      have written : Apply.Holds a b := by
        cases read : decode b with
        | some row =>
          exact (decode_exact b row read a).mpr (rows row (List.mem_filterMap.mpr ⟨b,mem,read⟩))
        | none =>
          cases receives : readCallArc b with
          | none => simp [read,receives] at test
          | some call =>
            exact (read_call_exact b _ _ _ receives a).mpr (calls call (List.mem_filterMap.mpr ⟨b,mem,receives⟩))
      cases b <;> exact written
    · rintro ⟨_,a,agree,rows,_⟩
      have written (b : Bound (Fin s.parameters)) (mem : b ∈ s.bounds) : Apply.Holds a b := by
        cases b <;> exact rows _ mem
      refine ⟨a,agree,?_,?_⟩
      · intro r mem
        obtain ⟨b,hb,hr⟩ := List.mem_filterMap.mp mem
        exact (decode_exact b r hr a).mp (written b hb)
      · rintro ⟨i,arg,j⟩ mem
        obtain ⟨b,hb,hr⟩ := List.mem_filterMap.mp mem
        exact (read_call_exact b i arg j hr a).mp (written b hb)
  · contradiction

theorem fixed_output_passes_of_model (s : Scheme) (grammar : fixedOutputGrammar s = true)
    (model : ∃ t, s.Instance t) : checkFixedOutputs s = some true := by
  cases reads : checkFixedOutputs s with
  | none =>
    have bad := fixed_output_grammar_decides s
    rw [reads,grammar] at bad
    contradiction
  | some v => rw [(check_fixed_outputs_exact s v reads).mpr model]



private def Dominates {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (covers used : Scope n) : Prop :=
  (∀ edge ∈ Expanded next used, edge ∈ Expanded next covers) ∧
  (∀ terminal ∈ used.flatMap leaf, terminal ∈ covers.flatMap leaf)

private theorem dominates_of_subset {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    {more less : Scope n} (included : ∀ j ∈ less, j ∈ more) :
    Dominates next leaf more less := by
  constructor
  · intro edge visible
    obtain ⟨j,inside,found⟩ := List.mem_flatMap.mp visible
    exact List.mem_flatMap.mpr ⟨j,included j inside,found⟩
  · intro d visible
    obtain ⟨j,inside,found⟩ := List.mem_flatMap.mp visible
    exact List.mem_flatMap.mpr ⟨j,included j inside,found⟩

/-- More obligations and a nearer bottom cut only strengthen the tests.
This is monotonicity of individual observations, including nonempty casts. -/
private theorem mixed_bottom_dominates {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (more less : Scope n) (short long : Nat) (size : short ≤ long)
    (cover : Dominates next leaf more less) (c : CastTable) (k : Nat) (q : Probe)
    (tested : q.holdsAt c k (mixedNeed next leaf .never long less)) :
    q.holdsAt c k (mixedNeed next leaf .never short more) := by
  induction short generalizing more less long q with
  | zero => exact FunctionOrder.neverProbe _ _ _
  | succ short ih =>
    cases long with
    | zero => omega
    | succ long =>
      simp only [mixedNeed,addNeeds_probe] at tested ⊢
      rcases tested with fromShape | ⟨d,member,seen⟩
      · left
        cases read : keys next less with
        | nil =>
          rw [read] at fromShape
          cases q <;> cases k <;> (first | exact triv _ _ _ | contradiction)
        | cons first tail =>
          rw [read] at fromShape
          have admitted (label : Nat) (there : label ∈ first::tail) : label ∈ keys next more := by
            obtain ⟨dest,link⟩ := (key_iff _ _ _).mp (read.symm ▸ there)
            exact (key_iff _ _ _).mpr ⟨dest,cover.1 _ link⟩
          cases h : keys next more with
          | nil =>
            have found := admitted first List.mem_cons_self
            simp [h] at found
          | cons lead rest =>
            cases q with
            | trivial => exact triv _ _ _
            | records => cases k <;> exact True.intro
            | field label q =>
              obtain ⟨child,found,seen⟩ := (holds_field _ _ _ _ _).mp fromShape
              rw [fields_read] at found
              by_cases retained : label ∈ first::tail
              · have eq : mixedNeed next leaf .never long (targets next less label) = child := by
                  simpa [retained] using found
                subst child
                have appears : label ∈ lead::rest := h ▸ admitted label retained
                refine (holds_field _ _ _ _ _).mpr
                  ⟨mixedNeed next leaf .never short (targets next more label),by simp [fields_read,appears],?_⟩
                refine ih (targets next more label) (targets next less label) long (by omega) (dominates_of_subset next leaf ?_) q seen
                intro j there
                exact (target_iff _ _ _ _).mpr (cover.1 _ ((target_iff _ _ _ _).mp there))
              · simp [retained] at found
            | _ => cases k <;> contradiction
      · exact .inr ⟨d,cover.2 _ member,seen⟩

private theorem mixed_bottom_edge {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (i j : Fin n) (label cap : Nat) (has : (label,j) ∈ next i)
    (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (.record (.cons label (mixedNeed next leaf .never cap [j]) .nil)) →
      q.holdsAt c k (mixedNeed next leaf .never cap [i]) := by
  intro seen
  cases cap with
  | zero => exact FunctionOrder.neverProbe _ _ _
  | succ cap =>
    have listed : (label,j) ∈ Expanded next [i] :=
      List.mem_flatMap.mpr ⟨i,List.mem_cons_self,has⟩
    have member : label ∈ keys next [i] := (key_iff _ _ _).mpr ⟨j,listed⟩
    simp only [mixedNeed,addNeeds_probe]
    left
    cases names : keys next [i] with
    | nil => simp [names] at member
    | cons start rest =>
      cases q with
      | trivial => exact triv _ _ _
      | records => cases k <;> exact True.intro
      | field field q =>
        obtain ⟨child,first,held⟩ := (holds_field _ _ _ _ _).mp seen
        by_cases eq : label = field
        · subst field
          have same : mixedNeed next leaf .never (cap+1) [j] = child := by simpa [fieldAt] using first
          subst child
          have atTarget : j ∈ targets next [i] label := (target_iff _ _ _ _).mpr listed
          have marked : label ∈ start::rest := names ▸ member
          refine (holds_field _ _ _ _ _).mpr
            ⟨mixedNeed next leaf .never cap (targets next [i] label),by simp [fields_read,marked],?_⟩
          exact mixed_bottom_dominates next leaf _ [j] cap (cap+1) (by omega)
            (dominates_of_subset next leaf (fun y hy => List.mem_singleton.mp hy ▸ atTarget)) c k q held
        · simp [fieldAt,eq] at first
      | _ => cases k <;> contradiction

private theorem closure_alias_leaf {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (i j : Fin n) (sign : Bool) (used : Clause.alias i j sign ∈ rows) :
    ∀ d ∈ closedNeeds rows ts j, d ∈ closedNeeds rows ts i := by
  intro d occurs
  obtain ⟨owner,there,after⟩ := (closed_needs_iff rows ts j d).mp occurs
  have edge := (aliases_iff rows i j).mpr ⟨sign,used⟩
  have reach := FiniteLowerGraph.reaches_after_edge _ n (FiniteLowerGraph.closes_at_slots _)
    i (i,j) edge (FiniteLowerGraph.reaches_self _ n i)
  exact (closed_needs_iff rows ts i d).mpr
    ⟨owner,there,FiniteLowerGraph.reached_contains_tail _ _ _ reach n _ after⟩

private def Realizes {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (cap : Nat) (a : Assignment n) : Prop :=
  ∀ (p : Polarity) (i : Fin n) (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (a p i) ↔
    q.holdsAt c k (mixedNeed (outgoing rows) (closedNeeds rows ts) .never cap [i])

private theorem assembles_mixed_model {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (a : Assignment n) (reps : Realizes rows ts (terminalCutoff (ingress rows)) a)
    (seeds : ∀ x ∈ ingress rows, Accepts CastTable.empty x.2
      (mixedNeed (outgoing rows) (closedNeeds rows ts) .any (terminalCutoff (ingress rows)) [x.1])) :
    Intro.Compatible a ∧ (∀ r ∈ rows, r.Holds a) ∧
      (∀ x ∈ ts, Accepts CastTable.empty (a .producer x.1) x.2) := by
  let net := outgoing rows
  let leaves := closedNeeds rows ts
  let cap := terminalCutoff (ingress rows)
  let bottom := mixedNeed net leaves .never cap
  have together (p : Polarity) (i : Fin n) (c : CastTable) (k : Nat) (q : Probe) :
      q.holdsAt c k (a p i) ↔ q.holdsAt c k (bottom [i]) :=
    reps p i c k q
  have coherent : Intro.Compatible a :=
    fun i c k q h => (together .demand i c k q).mpr ((together .producer i c k q).mp h)
  have allSeeds (vertex : Fin n) (source : MonoTy) (used : (vertex,source) ∈ ingress rows) :
      Accepts CastTable.empty source (bottom [vertex]) := by
    have small : recordHeight source < cap :=
      below_clearance (fun x => recordHeight x.2) (ingress rows) (vertex,source) used
    exact (finite_source_height_cut_independent net leaves source [vertex] cap cap .any .never small small).mp
      (seeds _ used)
  have aliasAll (i j : Fin n) (sign : Bool) (used : Clause.alias i j sign ∈ rows)
      (c : CastTable) (k : Nat) (q : Probe) :
      q.holdsAt c k (bottom [j]) → q.holdsAt c k (bottom [i]) := by
    apply mixed_bottom_dominates net leaves [i] [j] cap cap (Nat.le_refl _) ?_
    constructor
    · intro edge there
      obtain ⟨owner,here,issued⟩ := List.mem_flatMap.mp there
      have same : owner = j := List.mem_singleton.mp here
      subst owner
      exact List.mem_flatMap.mpr ⟨i,List.mem_cons_self,alias_contains_outgoing rows i j sign used edge issued⟩
    · simpa [leaves] using closure_alias_leaf rows ts i j sign used
  refine ⟨coherent,?_,?_⟩
  · intro row found
    cases row with
    | edge i l j =>
      apply FunctionOrder.subtype_of_probes
      intro c k q held
      have needed : q.holdsAt c k (.record (.cons l (bottom [j]) .nil)) := by
        cases q with
        | field label test =>
          obtain ⟨u,atField,seen⟩ := (holds_field _ _ _ _ _).mp held
          by_cases h : l = label
          · subst label
            have eq : a .producer j = u := by simpa [fieldAt] using atField
            subst u
            exact (holds_field _ _ _ _ _).mpr ⟨_,by simp [fieldAt],(together .producer j c k test).mp seen⟩
          · simp [fieldAt,h] at atField
        | _ => cases k <;> exact held
      have used : (l,j) ∈ net i := (outgoing_iff rows i j l).mpr
        ⟨i,FiniteLowerGraph.reaches_self _ n i,found⟩
      exact (together .producer i c k q).mpr (mixed_bottom_edge net leaves i j l cap used c k q needed)
    | alias i j sign =>
      cases sign with
      | true =>
        intro k q test
        exact (together .producer i _ k q).mpr
          (aliasAll i j true found _ k q ((together .demand j _ k q).mp test))
      | false =>
        apply FunctionOrder.subtype_of_probes
        intro c k q test
        exact (together .producer i c k q).mpr
          (aliasAll i j false found c k q ((together .producer j c k q).mp test))
    | lower i source =>
      apply FunctionOrder.subtype_of_probes
      intro c k q test
      exact empty_accepts_extends source (bottom [i])
        (allSeeds i source ((ingress_iff rows i source).mpr (.inl found))) c k q
        ((together .producer i c k q).mp test)
    | signed i source =>
      intro k q test
      exact allSeeds i source ((ingress_iff rows i source).mpr (.inr found)) k q
        ((together .demand i _ k q).mp test)
  · rintro ⟨i,d⟩ there k q test
    have positive : 0 < cap := by simp [cap,terminalCutoff,clearance]
    obtain ⟨m,h⟩ : ∃ m, cap = m+1 :=
      ⟨cap.pred,(Nat.succ_pred_eq_of_pos positive).symm⟩
    have seen : d ∈ [i].flatMap leaves := List.mem_flatMap.mpr
      ⟨i,List.mem_cons_self,(closed_needs_iff rows ts i d).mpr
        ⟨i,there,FiniteLowerGraph.reaches_self _ n i⟩⟩
    apply (together .producer i _ k q).mpr
    change q.holdsAt CastTable.empty k (mixedNeed net leaves .never cap [i])
    rw [h,mixedNeed,addNeeds_probe]
    exact .inr ⟨d,seen,test⟩


private def coversEveryBound (s : Scheme) : Bool :=
  s.bounds.all (fun b => (decode b).isSome || (terminal b).isSome)

private def mirrorMatches (needed : Demand) (sourceTy : MonoTy) : Bool :=
  match ProjectionGraph.SignedPaths.closedCeilingDemand sourceTy with
  | none => false
  | some d => DemandContainment.preparedCheck needed d && DemandContainment.preparedCheck d needed

private theorem mirror_matches_obs (needed : Demand) (sourceTy : MonoTy)
    (good : mirrorMatches needed sourceTy = true) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k sourceTy ↔ q.holdsAt c k needed := by
  unfold mirrorMatches at good
  cases h : ProjectionGraph.SignedPaths.closedCeilingDemand sourceTy with
  | none => simp [h] at good
  | some mirror =>
    obtain ⟨toMirror,fromMirror⟩ : DemandContainment.preparedCheck needed mirror = true ∧
        DemandContainment.preparedCheck mirror needed = true := by simpa [h] using good
    exact (ProjectionGraph.SignedPaths.closed_ceiling_observations sourceTy mirror h c k q).trans
      ⟨DemandContainment.prepared_sound fromMirror c k q,
        DemandContainment.prepared_sound toMirror c k q⟩

private def mirrorOf (p : MonoTy) : Demand :=
  (ProjectionGraph.SignedPaths.closedCeilingDemand p).getD (PolarView.demandView p)

private theorem mirror_compatible (p : MonoTy) (c : CastTable) (k : Nat) (q : Probe)
    (seen : q.holdsAt c k p) : q.holdsAt c k (mirrorOf p) := by
  unfold mirrorOf
  cases read : ProjectionGraph.SignedPaths.closedCeilingDemand p with
  | none => exact PolarView.demandView_guarantees p c k q seen
  | some mirror =>
    exact (ProjectionGraph.SignedPaths.closed_ceiling_observations p mirror read c k q).mp seen

private theorem mirror_matches_mirror (needed : Demand) (sourceTy : MonoTy)
    (good : mirrorMatches needed sourceTy = true) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (mirrorOf sourceTy) ↔ q.holdsAt c k needed := by
  have found := mirror_matches_obs needed sourceTy good c k q
  unfold mirrorOf
  cases read : ProjectionGraph.SignedPaths.closedCeilingDemand sourceTy with
  | none => simp [mirrorMatches,read] at good
  | some mirror =>
    exact (ProjectionGraph.SignedPaths.closed_ceiling_observations sourceTy mirror read c k q).symm.trans found

private def modelFromProduced {n : Nat} (a : Fin n → MonoTy) : Assignment n
  | .producer,i => a i
  | .demand,i => mirrorOf (a i)

private def depthNeeded {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (cap : Nat) : Fin n → Demand :=
  let next := Vector.ofFn (outgoing rows)
  let leaf := Vector.ofFn (closedNeeds rows ts)
  let needs := Vector.ofFn (fun i => mixedNeed (fun j => next[j.val]) (fun j => leaf[j.val]) .never cap [i])
  fun i => needs[i.val]

private theorem depth_needed_eq {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (cap : Nat) (i : Fin n) :
    depthNeeded rows ts cap i = mixedNeed (outgoing rows) (closedNeeds rows ts) .never cap [i] := by
  simp [depthNeeded,Vector.getElem_ofFn]

private def realizedKeys {n : Nat} (needs : Fin n → Demand) (witness : Fin n → MonoTy) : Bool :=
  (List.finRange n).all (fun i => mirrorMatches (needs i) (witness i))

private theorem realized_family {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (cap : Nat) (witness : Fin n → MonoTy) (tested : realizedKeys (depthNeeded rows ts cap) witness = true) :
    Realizes rows ts cap (modelFromProduced witness) := by
  intro p i c k q
  have aligned := List.all_eq_true.mp tested i (by simp)
  rw [← depth_needed_eq]
  cases p
  · exact mirror_matches_obs _ _ aligned c k q
  · exact mirror_matches_mirror _ _ aligned c k q

private theorem complete_certified_packet (s : Scheme) (witness : Fin s.parameters → MonoTy)
    (covers : coversEveryBound s = true)
    (pass : mixedScan (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
      (terminalCutoff (ingress (s.bounds.filterMap decode))) = true)
    (matched : realizedKeys (depthNeeded (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
      (terminalCutoff (ingress (s.bounds.filterMap decode)))) witness = true) :
    ∃ t, s.Instance t := by
  let a := modelFromProduced witness
  obtain ⟨compatible,rowResults,closedResults⟩ := assembles_mixed_model _ _ a
    (realized_family _ _ _ witness matched)
    (by
      simp only [mixedScan,Vector.getElem_ofFn,List.all_eq_true] at pass
      intro seed present
      exact (seed_check_exact _ _ .any seed.2 _ _).mp (pass seed present))
  refine ⟨s.body.subst a,a,compatible,?_,rfl⟩
  intro b authored
  have check := Bool.or_eq_true_iff.mp (List.all_eq_true.mp covers b authored)
  have held : Apply.Holds a b := by
    rcases check with row | term
    · cases h : decode b with
      | none => simp [h] at row
      | some clause =>
        exact (decode_exact b clause h a).mpr (rowResults clause (List.mem_filterMap.mpr ⟨b,authored,h⟩))
    · cases h : terminal b with
      | none => simp [h] at term
      | some pair =>
        exact (terminal_exact b pair.1 pair.2 h a).mpr
          (closedResults pair (List.mem_filterMap.mpr ⟨b,authored,h⟩))
  cases b <;> exact held



private def demandSize (ds : List Demand) : Nat :=
  ds.foldl (fun acc t => acc + GroundCheck.nodeCount t) 0

private def assembleFields (children : List (Nat × MonoTy)) : RecordTy Empty .producer :=
  children.foldr (fun (label,t) rest => .cons label t rest) .nil

/-- Fuse the local terminal demands before following cyclic edges. A
rigid head that conflicts with a required record cuts off that branch;
it never causes a useless unfolding behind the contradiction. The
result is a candidate, not a negative certificate. -/
private def buildMixedAt {n : Nat} (next : Network n) (leaf : Fin n → List Demand) :
    Nat → Scope n → List Demand → Nat → Option (MonoTy × Nat)
  | 0,_,_,budget => if 1 ≤ budget then some (.never,budget-1) else none
  | fuel+1,s,carried,budget => do
    let localNeeds := carried ++ s.flatMap leaf
    let size := demandSize localNeeds
    let edges := keys next s
    let active := localNeeds.flatMap flattenNeeds
    let names := (edges ++ active.flatMap recordFields).eraseDups
    let start := size + names.length + 2
    if start > budget then none else
      if edges.isEmpty then some (buildNeutral (size+1) localNeeds,budget-start)
      else if ! allRecords active then some (.never,budget-start)
      else
        let (backwards,left) ← names.foldlM (fun (children,remaining) label => do
          let obligations := active.filterMap (fieldNeeds label)
          let childScope := targets next s label
          let (value,left) ←
            if childScope.isEmpty then
              let cost := demandSize obligations + 1
              if cost ≤ remaining then some (buildNeutral cost obligations,remaining-cost) else none
            else buildMixedAt next leaf fuel childScope obligations remaining
          some ((label,value)::children,left)) (([] : List (Nat × MonoTy)),budget-start)
        some (.record (assembleFields backwards.reverse),left)

private def proposeMixed {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand)) (cap : Nat) :
    Option (Fin n → MonoTy) := do
  if cap > 128 then none else
    let graph := Vector.ofFn (outgoing rows)
    let ends := Vector.ofFn (closedNeeds rows ts)
    let (values,_) ← (List.finRange n).foldlM (fun (values,left) i => do
      let (value,remaining) ← buildMixedAt (fun j => graph[j.val]) (fun j => ends[j.val]) cap [i] [] left
      pure (values.push value,remaining)) ((#[] : Array MonoTy),32768)
    some (fun i => values[i.val]?.getD .never)

private def hasStructuralCycle {n : Nat} (rows : List (Clause n)) : Bool :=
  let links := rows.filterMap (fun c => match c with
    | .edge i _ j | .alias i j _ => some (i,j)
    | _ => none)
  let graph : FiniteLowerGraph.Problem n := ⟨links,[],[],[]⟩
  rows.any (fun c => match c with
    | .edge i _ j => FiniteLowerGraph.sparseReached graph j i
    | _ => false)


private def spendUnfold {n : Nat} (next : Network n) (leaf : Fin n → List Demand) :
    Nat → Scope n → Nat → Option Nat
  | 0,_,left => if 1 ≤ left then some (left-1) else none
  | fuel+1,s,left =>
    let names := keys next s
    let termCost := (s.flatMap leaf).foldl (fun acc t => acc+1+GroundCheck.nodeCount t) 0
    let cost := if names.isEmpty then 1 + termCost else 2 + names.length + termCost
    if cost ≤ left then
      names.foldlM (fun remaining label => spendUnfold next leaf fuel (targets next s label) remaining)
        (left-cost)
    else none

/-- Budget the actual unfolding, not the number of different field
names raised to the cutoff. This guard only constrains witness construction. -/
private def withinBudget {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (cap : Nat) : Bool :=
  decide (cap ≤ 128) && Id.run (do
    let graph := Vector.ofFn (outgoing rows)
    let ends := Vector.ofFn (closedNeeds rows ts)
    return ((List.finRange n).foldlM (fun left i =>
      spendUnfold (fun j => graph[j.val]) (fun j => ends[j.val]) cap [i] left) 32768).isSome)

/-- A mixed terminal and its surrounding labelled network are checked
together. In the representable case the global solution is assembled from
the finite cut; otherwise a positive result checks every original bound.
An inconclusive certificate leaves all existing routes available. -/
def checkMixed (s : Scheme) : Option Bool :=
  let rows := s.bounds.filterMap decode
  let terms := s.bounds.filterMap terminal
  if terms.isEmpty || ! hasStructuralCycle rows then none else
    let cap := terminalCutoff (ingress rows)
    if mixedScan rows terms cap then
      match proposeMixed rows terms cap with
      | none => none
      | some proposal =>
        if withinBudget rows terms cap && coversEveryBound s &&
          realizedKeys (depthNeeded rows terms cap) proposal then some true
        else if verifiesOriginal s (modelFromProduced proposal) then some true else none
    else some false

theorem check_mixed_exact (s : Scheme) (v : Bool) (result : checkMixed s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  unfold checkMixed at result
  dsimp only at result
  split at result
  · contradiction
  · split at result
    · rename_i scanPassed
      split at result
      · contradiction
      · rename_i proposal _
        split at result
        · rename_i certified
          obtain ⟨guarded,occurs⟩ := Bool.and_eq_true_iff.mp certified
          have allRead := (Bool.and_eq_true_iff.mp guarded).2
          cases result
          exact ⟨fun _ => complete_certified_packet s proposal allRead scanPassed occurs,fun _ => rfl⟩
        · split at result
          · rename_i yes
            cases result
            exact ⟨fun _ => original_instance s _ (fun _ => mirror_compatible _) yes,
              fun _ => rfl⟩
          · contradiction
    · rename_i no
      cases result
      exact ⟨fun impossible => False.elim (Bool.false_ne_true impossible),fun inst =>
        False.elim (mixed_rejects s _ (by simpa using no) inst)⟩

#print axioms check_mixed_exact

end Yulang.Goal.FiniteRecordNetwork


namespace Yulang.Goal.OpenOutputTrace

open ProjectionGraph.SignedPaths (ClosedCallDomain)
open Lexical

private def chosen : List MonoTy → ClosedCallDomain
  | [] => ClosedCallDomain.bottom
  | first::rest => (ClosedCallDomain.normalize first).common (chosen rest)

private theorem chosen_probes (sources : List MonoTy) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k ((chosen sources).ty .producer) ↔
      ∀ s ∈ sources, q.holdsAt CastTable.empty k s := by
  induction sources with
  | nil => exact ⟨fun _ _ no => False.elim (List.not_mem_nil no),
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | cons top rest ih =>
    change q.holdsAt CastTable.empty k (((ClosedCallDomain.normalize top).common (chosen rest)).ty .producer) ↔ _
    rw [ClosedCallDomain.common_exact,← ClosedCallDomain.normalize_observations,List.forall_mem_cons,ih]

private theorem chosen_accepts (sources : List MonoTy) (d : Demand) :
    Accepts CastTable.empty ((chosen sources).ty .producer) d ↔
      ∀ s ∈ sources, Accepts CastTable.empty s d := by
  constructor
  · intro h src member k q test
    exact (chosen_probes sources k q).mp (h k q test) src member
  · intro all k q test
    exact (chosen_probes sources k q).mpr (fun s has => all s has k q test)

private theorem subtype_from_paired (x y : MonoTy) (need : Demand)
    (pair : ∀ c k (q : Probe), q.holdsAt c k y ↔ q.holdsAt c k need)
    (accepts : Accepts CastTable.empty x need) :
    Subtype x y := by
  apply FunctionOrder.subtype_of_probes
  intro c k q test
  exact CastExtension.empty_accepts_extends _ _ accepts c k q ((pair c k q).mp test)

private theorem field_pair (label : Nat) (d : ClosedCallDomain) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (.record (.cons label (d.ty .producer) .nil) : MonoTy) ↔
      q.holdsAt c k (.record (.cons label (d.ty .demand) .nil) : Demand) := by
  cases q <;> try solve | (cases k <;> rfl)
  case field tag test =>
    rw [CastExtension.holds_field,CastExtension.holds_field]
    by_cases same : label = tag
    · subst tag
      simpa [CastExtension.fieldAt] using d.paired c k test
    · simp [CastExtension.fieldAt,same]

/-- Follow every producer branch. The observed target need not be
of the same type as its source, but it is provided by an authored row. -/
private def followsField (l : Nat) (next : List MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | _, .never => True
  | _, .union a b => followsField l next a ∧ followsField l next b
  | .producer, .record row => ∃ out ∈ next, CastExtension.fieldAt row l = some out
  | _, _ => False
termination_by structural _ source => source

/-- At an open call, each lower source at the input slot must pass
the actual argument requirement of every callable branch. -/
private def followsCall (inputs : List MonoTy) (next : List MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | _, .never => True
  | _, .union a b => followsCall inputs next a ∧ followsCall inputs next b
  | .producer, .arrow input output => (∀ x ∈ inputs, Accepts CastTable.empty x input) ∧ output ∈ next
  | _, _ => False
termination_by structural _ source => source

private theorem lower_into_mirror (src : MonoTy) (targets : List MonoTy) (seen : src ∈ targets) :
    Accepts CastTable.empty src ((chosen targets).ty .demand) := by
  intro k q test
  have yes := ((chosen targets).paired CastTable.empty k q).mpr test
  exact (chosen_probes targets k q).mp yes src seen

private theorem authored_field_accepted (l : Nat) (next : List MonoTy) (s : MonoTy)
    (follow : followsField l next s) :
    Accepts CastTable.empty s (.record (.cons l ((chosen next).ty .demand) .nil)) := by
  have loop : ∀ cap (x : MonoTy), GroundCheck.nodeCount x < cap → followsField l next x →
      Accepts CastTable.empty x (.record (.cons l ((chosen next).ty .demand) .nil)) := by
    intro cap
    induction cap with
    | zero => intro _ empty; omega
    | succ cap step =>
      intro x size ok
      cases x with
      | never => exact Order.never_accepts_all_demands _ _
      | union a b =>
        have small : 1+GroundCheck.nodeCount a+GroundCheck.nodeCount b < cap+1 := size
        exact (Order.accepts_union_iff _ _ _ _).mpr ⟨step a (by omega) ok.1,step b (by omega) ok.2⟩
      | record row =>
        obtain ⟨t,there,found⟩ := ok
        apply (RecordOrder.record_acceptance _ _ _).mpr
        intro name required written
        by_cases same : l = name
        · subst name
          have matchType : (chosen next).ty .demand = required := by
            simpa [CastExtension.fieldAt] using written
          subst required
          exact ⟨t,found,lower_into_mirror t next there⟩
        · simp [CastExtension.fieldAt,same] at written
      | _ => contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega) follow

private theorem authored_call_accepted (inputs next : List MonoTy) (arg s : MonoTy)
    (argument : ∀ d, (∀ x ∈ inputs, Accepts CastTable.empty x d) → Accepts CastTable.empty arg d)
    (follow : followsCall inputs next s) :
    Accepts CastTable.empty s (.arrow arg ((chosen next).ty .demand)) := by
  have loop : ∀ cap (x : MonoTy), GroundCheck.nodeCount x < cap → followsCall inputs next x →
      Accepts CastTable.empty x (.arrow arg ((chosen next).ty .demand)) := by
    intro cap
    induction cap with
    | zero => intro _ empty; omega
    | succ cap step =>
      intro x size ok
      cases x with
      | never => exact Order.never_accepts_all_demands _ _
      | union a b =>
        have small : 1+GroundCheck.nodeCount a+GroundCheck.nodeCount b < cap+1 := size
        exact (Order.accepts_union_iff _ _ _ _).mpr ⟨step a (by omega) ok.1,step b (by omega) ok.2⟩
      | arrow input out =>
        exact (GraphDemandStructure.arrow_acceptance input out _ _).mpr
          ⟨argument input ok.1,lower_into_mirror out next ok.2⟩
      | _ => contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega) follow

/-- Necessary written lower input and upper result pairs. Neither
unresolved slot is filled to construct these obligations. -/
private def negativeRequirements : {p : Polarity} → Ty Empty p → Option (List (MonoTy × Demand))
  | .demand,.any => some []
  | .demand,.arrow d r => some [(d,r)]
  | .demand,.inter a b => do
    let first ← negativeRequirements a
    let second ← negativeRequirements b
    some (first++second)
  | _,_ => none
termination_by structural _ t => t

private theorem negative_requirements_exact (input : Demand) (result : MonoTy) (need : Demand) :
    Accepts CastTable.empty (.arrow input result) need ↔
      ∃ rows, negativeRequirements need = some rows ∧
        ∀ pair ∈ rows, Accepts CastTable.empty pair.1 input ∧ Accepts CastTable.empty result pair.2 := by
  cases need with
  | param n => exact nomatch n
  | any => simp [negativeRequirements,FunctionOrder.acceptsAny]
  | arrow d r =>
    refine (GraphDemandStructure.arrow_acceptance input result (show MonoTy from d) r).trans ?_
    constructor
    · intro good
      refine ⟨[(d,r)],rfl,?_⟩
      intro sub here
      have eq : sub = ((show MonoTy from d),r) := List.mem_singleton.mp here
      subst sub
      exact good
    · rintro ⟨rows,seen,valid⟩
      have eq : [((show MonoTy from d),r)] = rows := by simpa [negativeRequirements] using seen
      subst rows
      exact valid _ List.mem_cons_self
  | inter l r =>
    rw [Order.accepts_inter_iff,negative_requirements_exact input result l,
      negative_requirements_exact input result r]
    constructor
    · rintro ⟨⟨a,ha,allA⟩,⟨b,hb,allB⟩⟩
      exact ⟨a++b,by simp [negativeRequirements,ha,hb],fun p used =>
        (List.mem_append.mp used).elim (allA p) (allB p)⟩
    · rintro ⟨rows,parsed,checks⟩
      cases a : negativeRequirements l with
      | none => simp [negativeRequirements,a] at parsed
      | some as' =>
        cases b : negativeRequirements r with
        | none => simp [negativeRequirements,a,b] at parsed
        | some bs =>
          have eq : as'++bs = rows := by simpa [negativeRequirements,a,b] using parsed
          subst rows
          exact ⟨⟨as',rfl,fun p h => checks p (List.mem_append_left _ h)⟩,
            ⟨bs,rfl,fun p h => checks p (List.mem_append_right _ h)⟩⟩
  | int => exact ⟨fun bad => False.elim (bad 0 .int (Or.inl rfl)),by simp [negativeRequirements]⟩
  | bool => exact ⟨fun bad => False.elim (bad 0 .bool (Or.inl rfl)),by simp [negativeRequirements]⟩
  | unit => exact ⟨fun bad => False.elim (bad 0 .unit (Or.inl rfl)),by simp [negativeRequirements]⟩
  | never => exact ⟨fun bad => False.elim (bad 0 .int True.intro),by simp [negativeRequirements]⟩
  | nominal fam =>
    exact ⟨fun bad => False.elim (bad 0 (.nominal fam) (Or.inl rfl)),by simp [negativeRequirements]⟩
  | record fs =>
    exact ⟨fun bad => False.elim (bad 0 .records True.intro),by simp [negativeRequirements]⟩
termination_by sizeOf need

private def negativeDomainCodes : {p : Polarity} → Ty Empty p → List MonoTy
  | .demand,.arrow input _ => [input]
  | .demand,.inter l r => negativeDomainCodes l ++ negativeDomainCodes r
  | _,_ => []
termination_by structural _ d => d

private theorem lower_was_written (d : Demand) (xs : List (MonoTy × Demand))
    (read : negativeRequirements d = some xs) (p : MonoTy × Demand) (here : p ∈ xs) :
    p.1 ∈ negativeDomainCodes d := by
  cases d with
  | any =>
    have eq : [] = xs := Option.some.inj read
    subst xs
    exact False.elim (List.not_mem_nil here)
  | arrow input required =>
    have eq : [((show MonoTy from input),required)] = xs := by simpa [negativeRequirements] using read
    subst xs
    have eq' : p = ((show MonoTy from input),required) := List.mem_singleton.mp here
    subst p
    exact List.mem_cons_self
  | inter l r =>
    cases a : negativeRequirements l with
    | none => simp [negativeRequirements,a] at read
    | some u =>
      cases b : negativeRequirements r with
      | none => simp [negativeRequirements,a,b] at read
      | some v =>
        have eq : u++v = xs := by simpa [negativeRequirements,a,b] using read
        subst xs
        rcases List.mem_append.mp here with lhere | rthere
        · exact List.mem_append_left _ (lower_was_written l u a p lhere)
        · exact List.mem_append_right _ (lower_was_written r v b p rthere)
  | _ => contradiction
termination_by sizeOf d

mutual
  inductive CallArgument (n : Nat) where
    | fixed (type : MonoTy)
    | slot (i : Fin n)
    | record (fields : CallArgumentRows n)
  inductive CallArgumentRows (n : Nat) where
    | nil
    | cons (label : Nat) (field : CallArgument n) (rest : CallArgumentRows n)
end

mutual
  def CallArgument.written {n : Nat} : CallArgument n → Ty (Fin n) .producer
    | .fixed t => MonomorphicCtor.liftClosed t
    | .slot i => .param i
    | .record fields => .record fields.written
  def CallArgumentRows.written {n : Nat} : CallArgumentRows n → RecordTy (Fin n) .producer
    | .nil => .nil
    | .cons label field rest => .cons label field.written rest.written
end

mutual
  def CallArgument.value {n : Nat} (a : Assignment n) : CallArgument n → MonoTy
    | .fixed t => t
    | .slot i => a .producer i
    | .record fields => .record (fields.value a)
  def CallArgumentRows.value {n : Nat} (a : Assignment n) : CallArgumentRows n → RecordTy Empty .producer
    | .nil => .nil
    | .cons label field rest => .cons label (field.value a) (rest.value a)
end

mutual
  private theorem CallArgument.subst_written {n : Nat} (a : Assignment n) (arg : CallArgument n) :
      arg.written.subst a = arg.value a := by
    cases arg with
    | fixed t => exact MonomorphicCtor.subst_lift_closed t a
    | slot i => rfl
    | record fs => exact congrArg Ty.record (fs.subst_written a)
  private theorem CallArgumentRows.subst_written {n : Nat} (a : Assignment n) (fs : CallArgumentRows n) :
      fs.written.subst a = fs.value a := by
    cases fs with
    | nil => rfl
    | cons label field rest =>
      simp only [CallArgumentRows.written,RecordTy.subst,CallArgumentRows.value,
        field.subst_written a,rest.subst_written a]
end

private def CallArgumentRows.anchor {n : Nat} : CallArgumentRows n → RecordTy Empty .producer
  | .nil => .nil
  | .cons label _ rest => .cons label .never rest.anchor

-- Instead of a Cartesian product, vary one field at a time from the record of bottoms.
mutual
  private def CallArgument.tests {n : Nat} (trace : Fin n → List MonoTy) : CallArgument n → List MonoTy
    | .fixed t => [t]
    | .slot i => trace i
    | .record fs => .record fs.anchor :: (fs.tests trace).map Ty.record
  private def CallArgumentRows.tests {n : Nat} (trace : Fin n → List MonoTy) :
      CallArgumentRows n → List (RecordTy Empty .producer)
    | .nil => []
    | .cons label field rest =>
      (field.tests trace).map (fun t => .cons label t rest.anchor) ++
        (rest.tests trace).map (.cons label .never)
end

mutual
  def CallArgument.isOpen {n : Nat} : CallArgument n → Bool
    | .fixed _ => false
    | .slot _ => true
    | .record fs => fs.isOpen
  def CallArgumentRows.isOpen {n : Nat} : CallArgumentRows n → Bool
    | .nil => false
    | .cons _ t fs => t.isOpen || fs.isOpen
end

private abbrev modelAt {n : Nat} (trace : Fin n → List MonoTy) : Assignment n :=
  fun p i => (chosen (trace i)).ty p

private abbrev fieldProbe (fs : RecordTy Empty .producer) (l : Nat) (k : Nat) (q : Probe) : Prop :=
  (Probe.field l q).holdsAt CastTable.empty k (.record fs : MonoTy)

private theorem field_current (label : Nat) (v : MonoTy) (fs : RecordTy Empty .producer) (k : Nat) (q : Probe) :
    fieldProbe (.cons label v fs) label k q ↔ q.holdsAt CastTable.empty k v := by
  exact (CastExtension.holds_field _ _ _ _ _).trans (by simp [CastExtension.fieldAt])

private theorem field_after (name label : Nat) (h : name ≠ label) (v : MonoTy)
    (fs : RecordTy Empty .producer) (k : Nat) (q : Probe) :
    fieldProbe (.cons name v fs) label k q ↔ fieldProbe fs label k q := by
  rw [show fieldProbe (.cons name v fs) label k q ↔
      ∃ t, CastExtension.fieldAt (.cons name v fs) label = some t ∧ q.holdsAt CastTable.empty k t
        from CastExtension.holds_field _ _ _ _ _]
  rw [show fieldProbe fs label k q ↔
      ∃ t, CastExtension.fieldAt fs label = some t ∧ q.holdsAt CastTable.empty k t
        from CastExtension.holds_field _ _ _ _ _]
  simp only [CastExtension.fieldAt,h,ite_false]

mutual
  private theorem CallArgument.observations {n : Nat} (trace : Fin n → List MonoTy)
      (arg : CallArgument n) (k : Nat) (q : Probe) :
      q.holdsAt CastTable.empty k (arg.value (modelAt trace)) ↔
        ∀ t ∈ arg.tests trace, q.holdsAt CastTable.empty k t := by
    cases arg with
    | fixed t => simp [CallArgument.value,CallArgument.tests]
    | slot i => exact chosen_probes _ _ _
    | record fs =>
      cases q with
      | field l q =>
        change fieldProbe (fs.value (modelAt trace)) l k q ↔ _
        simpa only [CallArgument.tests,List.forall_mem_cons,List.forall_mem_map] using
          fs.observations trace l k q
      | _ =>
        cases k <;> simp [CallArgument.value,CallArgument.tests,Probe.holdsAt,Probe.step]
  private theorem CallArgumentRows.observations {n : Nat} (trace : Fin n → List MonoTy)
      (fs : CallArgumentRows n) (l : Nat) (k : Nat) (q : Probe) :
      fieldProbe (fs.value (modelAt trace)) l k q ↔
        fieldProbe fs.anchor l k q ∧ ∀ r ∈ fs.tests trace, fieldProbe r l k q := by
    cases fs with
    | nil => simp [CallArgumentRows.value,CallArgumentRows.anchor,CallArgumentRows.tests]
    | cons label arg tail =>
      simp only [CallArgumentRows.value,CallArgumentRows.anchor,CallArgumentRows.tests,
        List.forall_mem_append,List.forall_mem_map]
      by_cases here : label = l
      · subst l
        simp only [field_current,FunctionOrder.neverProbe,true_and]
        exact (arg.observations trace k q).trans
          ⟨fun x => ⟨x,fun _ _ => True.intro⟩,fun x => x.1⟩
      · simp only [field_after label l here]
        rw [tail.observations trace l k q]
        exact ⟨fun ⟨x,y⟩ => ⟨x,fun _ _ => x,y⟩,fun ⟨x,_,y⟩ => ⟨x,y⟩⟩
end

private def PullsType (lower upper : MonoTy) : Prop :=
  ∀ d, Accepts CastTable.empty upper d → Accepts CastTable.empty lower d

private def PullsFields (lower upper : RecordTy Empty .producer) : Prop :=
  ∀ label ty, CastExtension.fieldAt upper label = some ty →
    ∃ given, CastExtension.fieldAt lower label = some given ∧ PullsType given ty

private theorem lower_cons {v w : MonoTy} {lower upper : RecordTy Empty .producer} (label : Nat)
    (head : PullsType v w) (tail : PullsFields lower upper) :
    PullsFields (.cons label v lower) (.cons label w upper) := by
  intro key needed found
  by_cases same : label = key
  · subst key
    simp [CastExtension.fieldAt] at found
    subst needed
    exact ⟨v,by simp [CastExtension.fieldAt],head⟩
  · have there : CastExtension.fieldAt upper key = some needed := by simpa [CastExtension.fieldAt,same] using found
    obtain ⟨ty,hit,below⟩ := tail key needed there
    exact ⟨ty,by simpa [CastExtension.fieldAt,same] using hit,below⟩

private theorem lower_record (x y : RecordTy Empty .producer) (transfer : PullsFields x y)
    (d : Demand) (held : Accepts CastTable.empty (.record y) d) :
    Accepts CastTable.empty (.record x) d := by
  cases d with
  | param name => exact nomatch name
  | int => exact False.elim (held 0 .int (Or.inl rfl))
  | bool => exact False.elim (held 0 .bool (Or.inl rfl))
  | unit => exact False.elim (held 0 .unit (Or.inl rfl))
  | never => exact False.elim (held 0 .int True.intro)
  | any => exact FunctionOrder.acceptsAny _ _
  | nominal fam => exact False.elim (held 0 (.nominal fam) (Or.inl rfl))
  | arrow a r =>
    exact False.elim (held 0 (.call .never .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 r⟩)
  | inter a b =>
    obtain ⟨ha,hb⟩ := (Order.accepts_inter_iff _ _ _ _).mp held
    exact (Order.accepts_inter_iff _ _ _ _).mpr ⟨lower_record x y transfer a ha,lower_record x y transfer b hb⟩
  | record fields =>
    apply (RecordOrder.record_acceptance _ _ _).mpr
    intro key need known
    obtain ⟨value,atKey,accepts⟩ := (RecordOrder.record_acceptance _ _ _).mp held key need known
    obtain ⟨actual,here,below⟩ := transfer key value atKey
    exact ⟨actual,here,below need accepts⟩
termination_by sizeOf d

private theorem CallArgumentRows.anchor_lower {n : Nat} (a : Assignment n) (fs : CallArgumentRows n) :
    PullsFields fs.anchor (fs.value a) := by
  cases fs with
  | nil =>
    intro label t h
    contradiction
  | cons label arg rest =>
    exact lower_cons label (fun d _ => Order.never_accepts_all_demands _ d) (rest.anchor_lower a)
termination_by structural fs

mutual
  private theorem CallArgument.tests_lower {n : Nat} (trace : Fin n → List MonoTy)
      (a : Assignment n) (arrivals : ∀ i t, t ∈ trace i → PullsType t (a .producer i))
      (arg : CallArgument n) (d : Demand) (good : Accepts CastTable.empty (arg.value a) d)
      (test : MonoTy) (inTests : test ∈ arg.tests trace) : Accepts CastTable.empty test d := by
    cases arg with
    | fixed t =>
      have same : test = t := by simpa [CallArgument.tests] using inTests
      simpa only [same,CallArgument.value] using good
    | slot i => exact arrivals i test inTests d good
    | record fs =>
      rcases List.mem_cons.mp inTests with anchored | source
      · subst test
        exact lower_record _ _ (fs.anchor_lower a) d good
      · obtain ⟨rs,seen,rfl⟩ := List.mem_map.mp source
        exact lower_record _ _ (fs.tests_lower trace a arrivals rs seen) d good
  private theorem CallArgumentRows.tests_lower {n : Nat} (trace : Fin n → List MonoTy)
      (a : Assignment n) (arrivals : ∀ i t, t ∈ trace i → PullsType t (a .producer i))
      (fs : CallArgumentRows n) (test : RecordTy Empty .producer)
      (inTests : test ∈ fs.tests trace) : PullsFields test (fs.value a) := by
    cases fs with
    | nil => contradiction
    | cons label head tail =>
      rcases List.mem_append.mp inTests with first | remaining
      · obtain ⟨value,seen,rfl⟩ := List.mem_map.mp first
        exact lower_cons label (fun d ok => head.tests_lower trace a arrivals d ok value seen)
          (tail.anchor_lower a)
      · obtain ⟨rest,seen,rfl⟩ := List.mem_map.mp remaining
        exact lower_cons label (fun d _ => Order.never_accepts_all_demands _ d)
          (tail.tests_lower trace a arrivals rest seen)
end

inductive ResultPort (n : Nat) where
  | fixed (type : MonoTy)
  | slot (i : Fin n)

def ResultPort.written {n : Nat} : ResultPort n → Ty (Fin n) .producer
  | .fixed r => MonomorphicCtor.liftClosed r
  | .slot j => .param j

private def ResultPort.value {n : Nat} (a : Assignment n) : ResultPort n → MonoTy
  | .fixed r => r
  | .slot j => a .producer j

private theorem ResultPort.subst_written {n : Nat} (r : ResultPort n) (a : Assignment n) :
    r.written.subst a = r.value a := by
  cases r with
  | fixed r => exact MonomorphicCtor.subst_lift_closed r a
  | slot j => rfl

private def ResultPort.passes {n : Nat} (trace : Fin n → List MonoTy) (want : Demand) : ResultPort n → Prop
  | .fixed r => Accepts CastTable.empty r want
  | .slot j => ∀ x ∈ trace j, Accepts CastTable.empty x want

private theorem ResultPort.passes_exact {n : Nat} (trace : Fin n → List MonoTy) (want : Demand) (r : ResultPort n) :
    Accepts CastTable.empty (r.value (fun p i => (chosen (trace i)).ty p)) want ↔ r.passes trace want := by
  cases r with
  | fixed r => rfl
  | slot j => exact chosen_accepts _ _

private def ResultPort.check {n : Nat} (trace : Fin n → List MonoTy) (want : Demand) : ResultPort n → Bool
  | .fixed r => GroundCheck.accepts r want
  | .slot j => (trace j).all (fun r => GroundCheck.accepts r want)

private theorem ResultPort.check_exact {n : Nat} (trace : Fin n → List MonoTy) (want : Demand) (r : ResultPort n) :
    r.check trace want = true ↔ r.passes trace want := by
  cases r with
  | fixed r => exact GroundCheck.accepts_iff _ _
  | slot i =>
    simp only [ResultPort.check,ResultPort.passes,List.all_eq_true]
    exact ⟨fun h x hx => (GroundCheck.accepts_iff _ _).mp (h x hx),
      fun h x hx => (GroundCheck.accepts_iff _ _).mpr (h x hx)⟩

private def readResultPort {n : Nat} : Ty (Fin n) .producer → Option (ResultPort n)
  | .param i => some (.slot i)
  | t => (CloseWrittenType.close t).map .fixed

private theorem readResultPort_subst {n : Nat} (t : Ty (Fin n) .producer) (r : ResultPort n)
    (h : readResultPort t = some r) (a : Assignment n) : t.subst a = r.value a := by
  unfold readResultPort at h
  split at h
  · cases Option.some.inj h
    rfl
  · cases closed : CloseWrittenType.close t with
    | none => simp [closed] at h
    | some q =>
      have eq : ResultPort.fixed q = r := by simpa [closed] using h
      subst r
      exact CloseWrittenType.closed_subst t q closed a


private def followsHigherCall {n : Nat} (trace : Fin n → List MonoTy) (dom : Fin n) (next : List MonoTy)
    (result : ResultPort n) : {p : Polarity} → Ty Empty p → Prop
  | _, .never => True
  | _, .union l r => followsHigherCall trace dom next result l ∧ followsHigherCall trace dom next result r
  | .producer,.arrow need out =>
    (∃ checks, negativeRequirements need = some checks ∧
      ∀ pair ∈ checks, pair.1 ∈ trace dom ∧ result.passes trace pair.2) ∧ out ∈ next
  | _,_ => False
termination_by structural _ source => source

private theorem authored_higher_call_accepted {n : Nat} (trace : Fin n → List MonoTy)
    (dom : Fin n) (next : List MonoTy) (result : ResultPort n) (s : MonoTy)
    (follow : followsHigherCall trace dom next result s) :
    Accepts CastTable.empty s
      (.arrow (.arrow ((chosen (trace dom)).ty .demand) (result.value (modelAt trace)))
        ((chosen next).ty .demand)) := by
  have loop : ∀ cap (x : MonoTy), GroundCheck.nodeCount x < cap → followsHigherCall trace dom next result x →
      Accepts CastTable.empty x
        (.arrow (.arrow ((chosen (trace dom)).ty .demand) (result.value (modelAt trace)))
          ((chosen next).ty .demand)) := by
    intro cap
    induction cap with
    | zero => intro _ empty; omega
    | succ cap step =>
      intro x size ok
      cases x with
      | never => exact Order.never_accepts_all_demands _ _
      | union a b =>
        have small : 1+GroundCheck.nodeCount a+GroundCheck.nodeCount b < cap+1 := size
        exact (Order.accepts_union_iff _ _ _ _).mpr ⟨step a (by omega) ok.1,step b (by omega) ok.2⟩
      | arrow input out =>
        obtain ⟨⟨xs,known,lower⟩,output⟩ := ok
        exact (GraphDemandStructure.arrow_acceptance input out _ _).mpr
          ⟨(negative_requirements_exact _ _ _).mpr ⟨xs,known,fun x goes =>
            ⟨lower_into_mirror x.1 (trace dom) (lower x goes).1,
              (result.passes_exact trace x.2).mpr (lower x goes).2⟩⟩,
           lower_into_mirror out next output⟩
      | _ => contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega) follow

inductive Edge (n : Nat) where
  | seed (i : Fin n) (ty : MonoTy) (sign : Bool)
  | relay (i j : Fin n) (sign : Bool)
  | field (i : Fin n) (name : Nat) (j : Fin n)
  | call (i : Fin n) (input : CallArgument n) (output : Fin n)
  | higherCall (i domain : Fin n) (result : ResultPort n) (output : Fin n)

def Edge.bound {n : Nat} : Edge n → Bound (Fin n)
  | .seed i t true => .accepts (MonomorphicCtor.liftClosed t) (.param i)
  | .seed i t false => .subtype (MonomorphicCtor.liftClosed t) (.param i)
  | .relay i j true => .accepts (.param i) (.param j)
  | .relay i j false => .subtype (.param i) (.param j)
  | .field i label j => .subtype (.param i) (.record (.cons label (.param j) .nil))
  | .call i input output => .accepts (.param i) (.arrow input.written (.param output))
  | .higherCall i dom result output =>
    .accepts (.param i) (.arrow (.arrow (.param dom) result.written) (.param output))

def Edge.Checked {n : Nat} (trace : Fin n → List MonoTy) : Edge n → Prop
  | .seed i t _ => t ∈ trace i
  | .relay i j _ => ∀ t ∈ trace i, t ∈ trace j
  | .field i label j => ∀ t ∈ trace i, followsField label (trace j) t
  | .call i input output => ∀ t ∈ trace i, followsCall (input.tests trace) (trace output) t
  | .higherCall i dom result output =>
    ∀ t ∈ trace i, followsHigherCall trace dom (trace output) result t

private def model {n : Nat} (trace : Fin n → List MonoTy) : Assignment n :=
  fun p i => (chosen (trace i)).ty p

private theorem trace_check_holds {n : Nat} (trace : Fin n → List MonoTy)
    (edge : Edge n) (checked : edge.Checked trace) : Apply.Holds (model trace) edge.bound := by
  cases edge with
  | seed i t sign =>
    cases sign
    · change Subtype ((MonomorphicCtor.liftClosed t).subst (model trace)) ((chosen (trace i)).ty .producer)
      rw [MonomorphicCtor.subst_lift_closed]
      exact subtype_from_paired _ _ _ (ClosedCallDomain.paired _) (lower_into_mirror t (trace i) checked)
    · change Accepts CastTable.empty ((MonomorphicCtor.liftClosed t).subst (model trace)) ((chosen (trace i)).ty .demand)
      rw [MonomorphicCtor.subst_lift_closed]
      exact lower_into_mirror t (trace i) checked
  | relay i j sign =>
    have forward : Accepts CastTable.empty ((chosen (trace i)).ty .producer) ((chosen (trace j)).ty .demand) :=
      (chosen_accepts _ _).mpr (fun type belongs => lower_into_mirror type (trace j) (checked type belongs))
    cases sign
    · exact subtype_from_paired _ _ _ (ClosedCallDomain.paired _) forward
    · exact forward
  | field i label j =>
    change Subtype ((chosen (trace i)).ty .producer)
      (.record (.cons label ((chosen (trace j)).ty .producer) .nil))
    exact subtype_from_paired _ _ _ (field_pair label _) ((chosen_accepts _ _).mpr
      (fun type belongs => authored_field_accepted label (trace j) type (checked type belongs)))
  | call i input output =>
    change Accepts CastTable.empty ((chosen (trace i)).ty .producer)
      (.arrow (input.written.subst (model trace)) ((chosen (trace output)).ty .demand))
    rw [input.subst_written]
    exact (chosen_accepts _ _).mpr
      (fun type belongs => authored_call_accepted (input.tests trace) (trace output) _ type
        (fun d need k q obs => (input.observations trace k q).mpr (fun x has => need x has k q obs))
        (checked type belongs))
  | higherCall i dom result output =>
    change Accepts CastTable.empty ((chosen (trace i)).ty .producer)
      (.arrow (.arrow ((chosen (trace dom)).ty .demand) (result.written.subst (model trace)))
        ((chosen (trace output)).ty .demand))
    rw [result.subst_written]
    exact (chosen_accepts _ _).mpr
      (fun t belongs => authored_higher_call_accepted trace dom _ result t (checked t belongs))

/-- A finite closed trace satisfying structural propagation realizes
the original packet, including calls whose argument is closed or a shared parameter. No assignment or type inference oracle is passed in. -/
theorem checked_trace_realizes_original {n : Nat} (edges : List (Edge n))
    (trace : Fin n → List MonoTy) (checked : ∀ e ∈ edges, e.Checked trace)
    (body : Ty (Fin n) .producer) :
    ∃ t, (⟨n,edges.map Edge.bound,body⟩ : Scheme).Instance t := by
  refine ⟨body.subst (model trace),model trace,?_,?_,rfl⟩
  · intro i c k q seen
    exact ((chosen (trace i)).paired c k q).mp seen
  · intro b authored
    obtain ⟨edge,here,rfl⟩ := List.mem_map.mp authored
    have validated := trace_check_holds trace edge (checked edge here)
    cases edge with
    | seed _ _ sign | relay _ _ sign => cases sign <;> exact validated
    | _ => exact validated

#print axioms checked_trace_realizes_original


/-- The derivative closure deliberately does not compare a call's input.
Its argument requirements are checked only after all closed arrivals have
been collected. Arrows send their original result subtree. -/
inductive Reached {n : Nat} (edges : List (Edge n)) : Fin n → MonoTy → Prop where
  | seed {i t sign} : Edge.seed i t sign ∈ edges → Reached edges i t
  | relay {i j t sign} : Edge.relay i j sign ∈ edges → Reached edges i t → Reached edges j t
  | left {i a b} : Reached edges i (.union a b) → Reached edges i a
  | right {i a b} : Reached edges i (.union a b) → Reached edges i b
  | field {i j label row out} :
    Edge.field i label j ∈ edges → Reached edges i (.record row) →
    CastExtension.fieldAt row label = some out → Reached edges j out
  | result {i input output d r} :
    Edge.call i input output ∈ edges → Reached edges i (.arrow d r) → Reached edges output r
  | higherResult {i dom result output d r} :
    Edge.higherCall i dom result output ∈ edges → Reached edges i (.arrow d r) → Reached edges output r
  | higherDomain {i dom result output d r lowers x} :
    Edge.higherCall i dom result output ∈ edges → Reached edges i (.arrow d r) →
      negativeRequirements d = some lowers → x ∈ lowers → Reached edges dom x.1

private def Pulls {n : Nat} (a : Assignment n) (s : MonoTy) (i : Fin n) : Prop :=
  ∀ d, Accepts CastTable.empty (a .producer i) d → Accepts CastTable.empty s d

private theorem wrap_demand (l : Nat) (x : MonoTy) (need : Demand)
    (passes : Accepts CastTable.empty x need) :
    Accepts CastTable.empty (.record (.cons l x .nil)) (.record (.cons l need .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro f expected known
  by_cases same : l = f
  · subst f
    have sameType : need = expected := by simpa [CastExtension.fieldAt] using known
    subst expected
    exact ⟨x,by simp [CastExtension.fieldAt],passes⟩
  · simp [CastExtension.fieldAt,same] at known

private theorem redirect_result {n : Nat} (a : Assignment n) (good : Intro.Compatible a)
    (i j : Fin n) (arg : MonoTy) (target : Demand)
    (passed : Accepts CastTable.empty (a .producer i) (.arrow arg (a .demand j)))
    (returns : Accepts CastTable.empty (a .producer j) target) :
    Accepts CastTable.empty (a .producer i) (.arrow arg target) := by
  intro depth probe observes
  apply passed depth probe
  cases depth <;> cases probe <;> try exact observes
  case zero.call arg result =>
    exact ⟨observes.1,good j CastTable.empty 0 result (returns 0 result observes.2)⟩
  case succ.call depth arg result =>
    exact ⟨observes.1,good j CastTable.empty (depth+1) result (returns (depth+1) result observes.2)⟩

private theorem reach_pulls {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i : Fin n) (s : MonoTy) (reach : Reached edges i s) : Pulls a s i := by
  induction reach with
  | @seed i t sign h =>
    have modeled := all _ h
    cases sign
    · change Subtype ((MonomorphicCtor.liftClosed t).subst a) (a .producer i) at modeled
      rw [MonomorphicCtor.subst_lift_closed] at modeled
      exact modeled CastTable.empty
    · change Accepts CastTable.empty ((MonomorphicCtor.liftClosed t).subst a) (a .demand i) at modeled
      rw [MonomorphicCtor.subst_lift_closed] at modeled
      intro d pass k q probe
      exact modeled k q (good i CastTable.empty k q (pass k q probe))
  | @relay i j t sign h _ step =>
    intro d observed
    have modeled := all _ h
    cases sign
    · exact step d (modeled CastTable.empty d observed)
    · exact step d (fun k q probe => modeled k q (good j CastTable.empty k q (observed k q probe)))
  | left _ step =>
    intro d observed
    exact ((Order.accepts_union_iff _ _ _ _).mp (step d observed)).1
  | right _ step =>
    intro d observed
    exact ((Order.accepts_union_iff _ _ _ _).mp (step d observed)).2
  | field h _ read step =>
    rename_i label row value origin
    intro d observed
    have lower := all _ h CastTable.empty _ (wrap_demand label _ d observed)
    have passes := step _ lower
    obtain ⟨out,seen,goodOut⟩ := (RecordOrder.record_acceptance _ _ _).mp passes label
      d (by simp [CastExtension.fieldAt])
    rw [read] at seen
    cases seen
    exact goodOut
  | @result i input j dom r h _ step =>
    intro d observed
    have authored := all _ h
    change Accepts CastTable.empty (a .producer i)
      (.arrow (input.written.subst a) (a .demand j)) at authored
    rw [input.subst_written] at authored
    have lower := redirect_result a good _ _ _ d authored observed
    exact ((GraphDemandStructure.arrow_acceptance dom r _ _).mp (step _ lower)).2
  | @higherResult i dom result j d r h _ step =>
    intro observed passes
    have written := all _ h
    change Accepts CastTable.empty (a .producer i)
      (.arrow (.arrow (a .demand dom) (result.written.subst a)) (a .demand j)) at written
    rw [result.subst_written] at written
    have found := redirect_result a good i j (.arrow (a .demand dom) (result.value a)) observed written passes
    exact ((GraphDemandStructure.arrow_acceptance d r _ _).mp (step _ found)).2
  | @higherDomain i dom result j d r lowers x h _ read present step =>
    have written := all _ h
    change Accepts CastTable.empty (a .producer i)
      (.arrow (.arrow (a .demand dom) (result.written.subst a)) (a .demand j)) at written
    rw [result.subst_written] at written
    have req := ((GraphDemandStructure.arrow_acceptance d r _ _).mp (step _ written)).1
    obtain ⟨xs,seen,actual⟩ := (negative_requirements_exact (a .demand dom) (result.value a) d).mp req
    have s1 : negativeRequirements (p := .demand) d = some xs := seen
    have s2 : negativeRequirements (p := .demand) d = some lowers := read
    have eq := Option.some.inj (s2.symm.trans s1)
    subst xs
    intro d ok k q obs
    exact (actual x present).1 k q (good dom CastTable.empty k q (ok k q obs))

private theorem trace_field_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i j : Fin n) (label : Nat) (authored : Edge.field i label j ∈ edges)
    (trace : Fin n → List MonoTy)
    (complete : ∀ f t, Reached edges f t → t ∈ trace f)
    (s : MonoTy) (reaches : Reached edges i s) :
    followsField label (trace j) s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges i t →
      followsField label (trace j) t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have pull := reach_pulls edges a good all i t has
      have base := all _ authored CastTable.empty _ (wrap_demand label (a .producer j) .any
        (FunctionOrder.acceptsAny _ _))
      have demands := pull _ base
      cases t with
      | never => exact True.intro
      | union l r =>
        have small : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < cap+1 := size
        exact ⟨step l (by omega) (.left has),step r (by omega) (.right has)⟩
      | record row =>
        obtain ⟨out,found,_⟩ := (RecordOrder.record_acceptance _ _ _).mp demands label
          .any (by simp [CastExtension.fieldAt])
        exact ⟨out,complete j out (.field authored has found),found⟩
      | param name => exact nomatch name
      | _ => exact False.elim (demands 0 .records True.intro)
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

private theorem trace_call_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i j : Fin n) (arg : MonoTy) (inputs next : List MonoTy)
    (authored : Accepts CastTable.empty (a .producer i) (.arrow arg (a .demand j)))
    (inputsLower : ∀ d, Accepts CastTable.empty arg d → ∀ v ∈ inputs, Accepts CastTable.empty v d)
    (results : ∀ d r, Reached edges i (.arrow d r) → r ∈ next)
    (s : MonoTy) (reaches : Reached edges i s) : followsCall inputs next s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges i t →
      followsCall inputs next t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have pull := reach_pulls edges a good all i t has
      have demands := pull (.arrow arg (a .demand j)) authored
      cases t with
      | never => exact True.intro
      | union l r =>
        have small : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < cap+1 := size
        exact ⟨step l (by omega) (.left has),step r (by omega) (.right has)⟩
      | arrow d r =>
        have input := ((GraphDemandStructure.arrow_acceptance d r _ _).mp demands).1
        exact ⟨inputsLower d input, results d r has⟩
      | param name => exact nomatch name
      | _ =>
        have bad := demands 0 (.call .never .trivial)
          ⟨True.intro,CastExtension.triv CastTable.empty 0 (a .demand j)⟩
        exact False.elim bad
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

private theorem trace_higher_call_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i dom j : Fin n) (result : ResultPort n) (authored : Edge.higherCall i dom result j ∈ edges)
    (trace : Fin n → List MonoTy) (closed : ∀ f t, Reached edges f t ↔ t ∈ trace f)
    (s : MonoTy) (reaches : Reached edges i s) :
    followsHigherCall trace dom (trace j) result s := by
  have written := all _ authored
  change Accepts CastTable.empty (a .producer i)
    (.arrow (.arrow (a .demand dom) (result.written.subst a)) (a .demand j)) at written
  rw [result.subst_written] at written
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges i t →
      followsHigherCall trace dom (trace j) result t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have demands := reach_pulls edges a good all i t has _ written
      cases t with
      | never => exact True.intro
      | union l r =>
        have small : 1 + GroundCheck.nodeCount l + GroundCheck.nodeCount r < cap+1 := size
        exact ⟨step l (by omega) (.left has),step r (by omega) (.right has)⟩
      | arrow d r =>
        have belongs := ((GraphDemandStructure.arrow_acceptance d r _ _).mp demands).1
        obtain ⟨xs,found,pairs⟩ := (negative_requirements_exact (a .demand dom) (result.value a) d).mp belongs
        refine ⟨⟨xs,found,?_⟩,(closed j r).mp (.higherResult authored has)⟩
        intro pair hv
        refine ⟨(closed dom pair.1).mp (.higherDomain authored has found hv),?_⟩
        have requested := (pairs pair hv).2
        cases result with
        | fixed t => exact requested
        | slot k =>
          exact fun t arrives => reach_pulls edges a good all k t ((closed k t).mpr arrives) pair.2 requested
      | param name => exact nomatch name
      | _ => exact False.elim (demands 0 (.call .never .trivial)
          ⟨True.intro,CastExtension.triv CastTable.empty 0 (a .demand j)⟩)
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

/-- If the recorded sources are precisely the derivative closure,
local structural checks are equivalent to a model of the original
call packet. The tests are on the original finite closed sources;
call-positive output and open-input requirements are not conflated. -/
theorem exact_of_derivative_closure {n : Nat} (edges : List (Edge n))
    (trace : Fin n → List MonoTy) (closed : ∀ f t, Reached edges f t ↔ t ∈ trace f)
    (body : Ty (Fin n) .producer) :
    (∀ e ∈ edges, e.Checked trace) ↔
      ∃ t, (⟨n,edges.map Edge.bound,body⟩ : Scheme).Instance t := by
  refine ⟨fun pass => checked_trace_realizes_original edges trace pass body,?_⟩
  rintro ⟨_,a,good,written,_⟩
  have typed (e : Edge n) (inGraph : e ∈ edges) : Apply.Holds a e.bound := by
    have h := written e.bound (List.mem_map.mpr ⟨e,inGraph,rfl⟩)
    cases e with
    | seed _ _ sign | relay _ _ sign => cases sign <;> exact h
    | _ => exact h
  intro e authored
  cases e with
  | seed i ty _ => exact (closed i ty).mp (.seed authored)
  | relay i j _ => exact fun src has => (closed j src).mp (.relay authored ((closed i src).mpr has))
  | field i label j =>
    exact fun src has => trace_field_necessary edges a good typed i j label authored trace
      (fun f t => (closed f t).mp) src ((closed i src).mpr has)
  | call i input j =>
    have bound := typed _ authored
    change Accepts CastTable.empty (a .producer i)
      (.arrow (input.written.subst a) (a .demand j)) at bound
    rw [input.subst_written] at bound
    exact fun src has => trace_call_necessary edges a good typed i j (input.value a) (input.tests trace) (trace j) bound
      (fun d yes v seen => input.tests_lower trace a
        (fun slot t here => reach_pulls edges a good typed slot t ((closed slot t).mpr here))
        d yes v seen)
      (fun _ r goes => (closed j r).mp (.result authored goes)) src ((closed i src).mpr has)
  | higherCall i dom result j =>
    exact fun src has => trace_higher_call_necessary edges a good typed i dom j result authored trace closed
      src ((closed i src).mpr has)

#print axioms exact_of_derivative_closure

private def containsPoint {α : Type} [DecidableEq α] (seen : List α) (a : α) : Bool :=
  seen.any (fun b => decide (b=a))

private theorem containsPoint_iff {α : Type} [DecidableEq α] (seen : List α) (a : α) :
    containsPoint seen a = true ↔ a ∈ seen := by
  simp [containsPoint,List.any_eq_true]

private def closePending {α : Type} [DecidableEq α] (fuel : Nat)
    (pending : List (α × α)) (seen : List α) : List α :=
  match fuel with
  | 0 => seen
  | f+1 =>
    let active := pending.filter (fun e => containsPoint seen e.1)
    if active.isEmpty then seen
    else closePending f (pending.filter (fun e => !containsPoint seen e.1))
      (seen ++ active.map Prod.snd)
termination_by structural fuel

private theorem pending_keeps {α : Type} [DecidableEq α] (fuel : Nat)
    (pending : List (α × α)) (seen : List α) : seen ⊆ closePending fuel pending seen := by
  induction fuel generalizing pending seen with
  | zero => exact fun _ h => h
  | succ f ih =>
    intro x h
    simp only [closePending]
    split
    · exact h
    · apply ih
      exact List.mem_append_left _ h

private theorem pending_sound {α : Type} [DecidableEq α] (fuel : Nat)
    (pending : List (α × α)) (seen : List α) (fact : α → Prop)
    (starts : ∀ x ∈ seen, fact x)
    (moves : ∀ e ∈ pending, fact e.1 → fact e.2) :
    ∀ x ∈ closePending fuel pending seen, fact x := by
  induction fuel generalizing pending seen with
  | zero => exact starts
  | succ f ih =>
    intro x found
    simp only [closePending] at found
    split at found
    · exact starts x found
    · apply ih _ _ _ _ x found
      · intro p observed
        rcases List.mem_append.mp observed with old | later
        · exact starts p old
        · obtain ⟨edge,h,rfl⟩ := List.mem_map.mp later
          obtain ⟨authored,witness⟩ := List.mem_filter.mp h
          exact moves edge authored (starts edge.1 ((containsPoint_iff _ _).mp witness))
      · exact fun e h => moves e (List.mem_filter.mp h).1

private theorem pending_closed {α : Type} [DecidableEq α] (fuel : Nat)
    (pending : List (α × α)) (seen : List α) (enough : pending.length ≤ fuel) :
    ∀ e ∈ pending, e.1 ∈ closePending fuel pending seen → e.2 ∈ closePending fuel pending seen := by
  induction fuel generalizing pending seen with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (by omega)
    simp [empty]
  | succ f ih =>
    let active := pending.filter (fun e => containsPoint seen e.1)
    let future := pending.filter (fun e => !containsPoint seen e.1)
    let now := seen ++ active.map Prod.snd
    by_cases quiet : active.isEmpty = true
    · intro e member source
      have old : e.1 ∈ seen := by
        change e.1 ∈ (if active.isEmpty then seen else _) at source
        simpa [quiet] using source
      have wouldTake : e ∈ active :=
        List.mem_filter.mpr ⟨member,(containsPoint_iff _ _).mpr old⟩
      have none : active = [] := List.isEmpty_iff.mp quiet
      simp [none] at wouldTake
    · have changes : ∃ e ∈ pending, containsPoint seen e.1 = true := by
        cases h : active with
        | nil => simp [h] at quiet
        | cons e tail =>
          have known : e ∈ active := h ▸ List.mem_cons_self
          exact ⟨e,List.mem_filter.mp known⟩
      have smaller : future.length ≤ f := by
        have atMost : future.length ≤ pending.length := List.length_filter_le ..
        have notSame : future.length ≠ pending.length := by
          intro eq
          obtain ⟨e,usable,seenIt⟩ := changes
          have rem := List.length_filter_eq_length_iff.mp eq e usable
          simp [seenIt] at rem
        omega
      have move : closePending (f+1) pending seen = closePending f future now := by
        change (if active.isEmpty then seen else _) = _
        split
        · contradiction
        · rfl
      intro e authored source
      rw [move] at source ⊢
      by_cases ready : containsPoint seen e.1 = true
      · apply pending_keeps f future now
        exact List.mem_append_right _ (List.mem_map.mpr
          ⟨e,List.mem_filter.mpr ⟨authored,ready⟩,rfl⟩)
      · have blocked : !containsPoint seen e.1 = true := by
          cases it : containsPoint seen e.1 <;> simp_all
        exact ih future now smaller e (List.mem_filter.mpr ⟨authored,blocked⟩) source

private def directFields : {p : Polarity} → RecordTy Empty p → List MonoTy
  | _, .nil => []
  | .producer, .cons _ v tail => v::directFields tail
  | .demand, .cons _ _ _ => []
termination_by structural _ row => row

private def directCodes (s : MonoTy) : List MonoTy :=
  match s with
  | .arrow d out => out :: negativeDomainCodes d
  | .union a b => [a,b]
  | .record row => directFields row
  | _ => []

mutual
  private def subterms : {p : Polarity} → Ty Empty p → List MonoTy
    | .producer, t@(.arrow d r) => t :: (subterms d ++ subterms r)
    | .producer, t@(.union a b) => t :: (subterms a ++ subterms b)
    | .producer, t@(.record row) => t :: subfields row
    | .producer, t => [t]
    | .demand, .arrow d r => subterms d ++ subterms r
    | .demand, .inter l r => subterms l ++ subterms r
    | .demand, .record row => subfields row
    | .demand, _ => []
  termination_by structural _ t => t

  private def subfields : {p : Polarity} → RecordTy Empty p → List MonoTy
    | _, .nil => []
    | _, .cons _ v tail => subterms v ++ subfields tail
  termination_by structural _ row => row
end

private theorem self_subterm (x : MonoTy) : x ∈ subterms x := by
  cases x <;> simp [subterms]

private def ClosedCodes (types : List MonoTy) : Prop :=
  ∀ t ∈ types, ∀ y ∈ directCodes t, y ∈ types

private theorem closed_codes_append (a b : List MonoTy) (ha : ClosedCodes a) (hb : ClosedCodes b) :
    ClosedCodes (a++b) := by
  intro x present y child
  rcases List.mem_append.mp present with old | new
  · exact List.mem_append_left _ (ha x old y child)
  · exact List.mem_append_right _ (hb x new y child)

private theorem closed_codes_cons (x : MonoTy) (tail : List MonoTy) (h : ClosedCodes tail)
    (children : directCodes x ⊆ tail) : ClosedCodes (x::tail) := by
  intro u seen v child
  rcases List.mem_cons.mp seen with yes | later
  · subst u
    exact List.mem_cons_of_mem _ (children child)
  · exact List.mem_cons_of_mem _ (h u later v child)

private theorem subterm_facts {p : Polarity} (x : Ty Empty p) :
    ClosedCodes (subterms x) ∧
      (match p with | .producer => True | .demand => negativeDomainCodes x ⊆ subterms x) := by
  apply Ty.rec (motive_1 := fun p t =>
      ClosedCodes (subterms t) ∧
        (match p with | .producer => True | .demand => negativeDomainCodes t ⊆ subterms t))
    (motive_2 := fun p fs => ClosedCodes (subfields fs) ∧ directFields fs ⊆ subfields fs) (t := x)
  case param => intro _ v; exact nomatch v
  case arrow =>
    intro p d r dh rh
    cases p
    · refine ⟨closed_codes_cons _ _ (closed_codes_append _ _ dh.1 rh.1) ?_,True.intro⟩
      intro t seen
      rcases List.mem_cons.mp seen with rfl | lower
      · exact List.mem_append_right _ (self_subterm _)
      · exact List.mem_append_left _ (dh.2 lower)
    · refine ⟨closed_codes_append _ _ dh.1 rh.1,?_⟩
      intro t found
      have eq : t = d := List.mem_singleton.mp found
      subst t
      exact List.mem_append_left _ (self_subterm _)
  case union =>
    intro a b ah bh
    refine ⟨closed_codes_cons _ _ (closed_codes_append _ _ ah.1 bh.1) ?_,True.intro⟩
    intro t found
    simp [directCodes] at found
    rcases found with rfl | rfl
    · exact List.mem_append_left _ (self_subterm _)
    · exact List.mem_append_right _ (self_subterm _)
  case record =>
    intro p row ih
    cases p
    · exact ⟨closed_codes_cons _ _ ih.1 ih.2,True.intro⟩
    · exact ⟨ih.1,fun t seen => False.elim (List.not_mem_nil seen)⟩
  case nil =>
    intro p; simp [subfields,directFields,ClosedCodes]
  case cons =>
    intro p label v tail vh th
    refine ⟨closed_codes_append _ _ vh.1 th.1,?_⟩
    cases p
    · intro t found
      rcases List.mem_cons.mp found with rfl | later
      · exact List.mem_append_left _ (self_subterm _)
      · exact List.mem_append_right _ (th.2 later)
    · intro t found; exact False.elim (List.not_mem_nil found)
  case inter =>
    intro l r lh rh
    refine ⟨closed_codes_append _ _ lh.1 rh.1,?_⟩
    intro t found
    rcases List.mem_append.mp found with li | ri
    · exact List.mem_append_left _ (lh.2 li)
    · exact List.mem_append_right _ (rh.2 ri)
  case nominal =>
    intro p idx; cases p <;> simp [ClosedCodes,subterms,directCodes,negativeDomainCodes]
  case any | never | int | bool | unit =>
    intro p; cases p <;> simp [ClosedCodes,subterms,directCodes,negativeDomainCodes]

private theorem subterm_closed (x : MonoTy) : ClosedCodes (subterms x) := (subterm_facts x).1

private theorem visible_field_is_child (row : RecordTy Empty .producer) (label : Nat) (t : MonoTy)
    (found : CastExtension.fieldAt row label = some t) : t ∈ directFields row := by
  revert found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p r => match p with
      | .producer => CastExtension.fieldAt r label = some t → t ∈ directFields r
      | .demand => True) (t := row)
  case nil =>
    intro p
    cases p <;> simp [CastExtension.fieldAt]
  case cons =>
    intro p name value rows _ step
    cases p
    · intro h
      by_cases same : name = label
      · have eq : value = t := by simpa [CastExtension.fieldAt,same] using h
        subst t; exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (step (by simpa [CastExtension.fieldAt,same] using h))
    · trivial
  all_goals intros; trivial


private abbrev Point (n : Nat) := Fin n × MonoTy
private abbrev Change (n : Nat) := Point n × Point n

private def seedPoints {n : Nat} (edges : List (Edge n)) : List (Point n) :=
  edges.filterMap (fun e => match e with | .seed i t _ => some (i,t) | _ => none)

private theorem seed_points_iff {n : Nat} (edges : List (Edge n)) (i : Fin n) (t : MonoTy) :
    (i,t) ∈ seedPoints edges ↔ ∃ sign, Edge.seed i t sign ∈ edges := by
  simp only [seedPoints,List.mem_filterMap]
  constructor
  · rintro ⟨e,written,found⟩
    cases e <;> try contradiction
    rename_i j v sign
    have same : (j,v) = (i,t) := Option.some.inj found
    cases same
    exact ⟨sign,written⟩
  · rintro ⟨sign,written⟩
    exact ⟨.seed i t sign,written,rfl⟩

private def sourceCodes {n : Nat} (edges : List (Edge n)) : List MonoTy :=
  (seedPoints edges).flatMap (fun e => subterms e.2)

private theorem source_codes_closed {n : Nat} (edges : List (Edge n)) : ClosedCodes (sourceCodes edges) := by
  intro x present y child
  obtain ⟨p,seeded,here⟩ := List.mem_flatMap.mp present
  exact List.mem_flatMap.mpr ⟨p,seeded,subterm_closed p.2 x here y child⟩

private theorem reached_type_in_pool {n : Nat} (edges : List (Edge n)) (i : Fin n) (t : MonoTy)
    (here : Reached edges i t) : t ∈ sourceCodes edges := by
  induction here with
  | seed written =>
    exact List.mem_flatMap.mpr ⟨(_, _),(seed_points_iff _ _ _).mpr ⟨_,written⟩,self_subterm _⟩
  | relay _ _ ih => exact ih
  | left _ ih =>
    exact source_codes_closed edges _ ih _ List.mem_cons_self
  | right _ ih =>
    exact source_codes_closed edges _ ih _
      (List.mem_cons_of_mem _ List.mem_cons_self)
  | field _ _ known ih =>
    exact source_codes_closed edges _ ih _ (visible_field_is_child _ _ _ known)
  | result _ _ ih | higherResult _ _ ih =>
    exact source_codes_closed edges _ ih _ List.mem_cons_self
  | higherDomain _ _ known belongs ih =>
    exact source_codes_closed edges _ ih _ (List.mem_cons_of_mem _ (lower_was_written _ _ known _ belongs))

private def writtenTransitions {n : Nat} (source : MonoTy) : Edge n → List (Change n)
  | .relay i j _ => [((i,source),(j,source))]
  | .field i label j =>
    match source with
    | .record row =>
      match CastExtension.fieldAt row label with
      | some v => [((i,source),(j,v))]
      | none => []
    | _ => []
  | .call i _ j =>
    match source with
    | .arrow _ r => [((i,source),(j,r))]
    | _ => []
  | .higherCall i dom _ j =>
    match source with
    | .arrow need out =>
      ((i,source),(j,out)) :: ((negativeRequirements need).getD []).map (fun pair => ((i,source),(dom,pair.1)))
    | _ => []
  | .seed .. => []

private def branchTransitions {n : Nat} (i : Fin n) (source : MonoTy) : List (Change n) :=
  match source with
  | .union a b => [((i,source),(i,a)),((i,source),(i,b))]
  | _ => []

private def graphTransitions {n : Nat} (edges : List (Edge n)) : List (Change n) :=
  (sourceCodes edges).flatMap (fun t => edges.flatMap (writtenTransitions t) ++
    (List.finRange n).flatMap (fun i => branchTransitions i t))

private theorem written_transition_sound {n : Nat} (edges : List (Edge n)) (e : Edge n)
    (written : e ∈ edges) (source : MonoTy) (pair : Change n)
    (found : pair ∈ writtenTransitions source e) :
    Reached edges pair.1.1 pair.1.2 → Reached edges pair.2.1 pair.2.2 := by
  cases e with
  | relay i j sign =>
    have eq : pair = ((i,source),(j,source)) := List.mem_singleton.mp found
    subst pair
    exact Reached.relay written
  | field i label j =>
    cases source <;> try contradiction
    rename_i row
    cases get : CastExtension.fieldAt row label with
    | none => simp [writtenTransitions,get] at found
    | some value =>
      have eq : pair = ((i,.record row),(j,value)) := by simpa [writtenTransitions,get] using found
      subst pair
      exact fun h => Reached.field written h get
  | call i arg j =>
    cases source <;> try contradiction
    rename_i d o
    have eq : pair = ((i,.arrow d o),(j,o)) := List.mem_singleton.mp found
    subst pair
    exact Reached.result written
  | higherCall i dom fixed j =>
    cases source <;> try contradiction
    rename_i d o
    rcases List.mem_cons.mp found with same | later
    · subst pair
      exact Reached.higherResult written
    · cases h : negativeRequirements d with
      | none => simp [h] at later
      | some xs =>
        have mapped : pair ∈ xs.map (fun arg => ((i,Ty.arrow d o),(dom,arg.1))) := by simpa [h] using later
        obtain ⟨t,has,rfl⟩ := List.mem_map.mp mapped
        exact fun atSource => Reached.higherDomain written atSource h has
  | seed => contradiction

private theorem graph_transition_sound {n : Nat} (edges : List (Edge n)) (pair : Change n)
    (seen : pair ∈ graphTransitions edges) :
    Reached edges pair.1.1 pair.1.2 → Reached edges pair.2.1 pair.2.2 := by
  obtain ⟨source,pool,chosen⟩ := List.mem_flatMap.mp seen
  rcases List.mem_append.mp chosen with original | branches
  · obtain ⟨e,authored,read⟩ := List.mem_flatMap.mp original
    exact written_transition_sound edges e authored source pair read
  · obtain ⟨slot,listed,branch⟩ := List.mem_flatMap.mp branches
    cases source <;> try contradiction
    rename_i a b
    have cases : pair = ((slot,.union a b),(slot,a)) ∨ pair = ((slot,.union a b),(slot,b)) := by
      simpa [branchTransitions] using branch
    rcases cases with rfl | rfl
    · exact Reached.left
    · exact Reached.right

private def saturatedPoints {n : Nat} (edges : List (Edge n)) : List (Point n) :=
  let arcs := graphTransitions edges
  closePending arcs.length arcs (seedPoints edges)

private theorem saturated_points_iff {n : Nat} (edges : List (Edge n)) (i : Fin n) (t : MonoTy) :
    (i,t) ∈ saturatedPoints edges ↔ Reached edges i t := by
  constructor
  · intro inTrace
    apply pending_sound _ _ _ (fun pt : Point n => Reached edges pt.1 pt.2) _ _ (i,t) inTrace
    · rintro ⟨f,source⟩ used
      obtain ⟨sign,authored⟩ := (seed_points_iff edges f source).mp used
      exact .seed authored
    · exact graph_transition_sound edges
  · have writtenMove (s : MonoTy) (e : Edge n) (used : e ∈ edges) (pair : Change n)
        (inPool : s ∈ sourceCodes edges) (next : pair ∈ writtenTransitions s e)
        (arrives : pair.1 ∈ saturatedPoints edges) :
        pair.2 ∈ saturatedPoints edges := by
      apply pending_closed _ _ _ (Nat.le_refl _) pair
      · exact List.mem_flatMap.mpr ⟨s,inPool,List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,used,next⟩)⟩
      · exact arrives
    have armMove (s : MonoTy) (slot : Fin n) (pair : Change n)
        (inPool : s ∈ sourceCodes edges) (next : pair ∈ branchTransitions slot s)
        (arrives : pair.1 ∈ saturatedPoints edges) :
        pair.2 ∈ saturatedPoints edges := by
      apply pending_closed _ _ _ (Nat.le_refl _) pair
      · exact List.mem_flatMap.mpr ⟨s,inPool,List.mem_append_right _
          (List.mem_flatMap.mpr ⟨slot,by simp,next⟩)⟩
      · exact arrives
    intro reached
    induction reached with
    | seed e =>
      exact pending_keeps _ _ _ ((seed_points_iff _ _ _).mpr ⟨_,e⟩)
    | relay e previous ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous) List.mem_cons_self ih
    | left previous ih =>
      exact armMove _ _ (_,_) (reached_type_in_pool _ _ _ previous) List.mem_cons_self ih
    | right previous ih =>
      exact armMove _ _ (_,_) (reached_type_in_pool _ _ _ previous)
        (List.mem_cons_of_mem _ List.mem_cons_self) ih
    | field e previous found ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous)
        (by simp [writtenTransitions,found]) ih
    | result e previous ih | higherResult e previous ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous) List.mem_cons_self ih
    | higherDomain e previous lowers present ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,by simpa [lowers] using present,rfl⟩)) ih

private def arrivalsAt {n : Nat} (points : List (Point n)) (i : Fin n) : List MonoTy :=
  points.filterMap (fun (slot,t) => if slot = i then some t else none)

def finiteTrace {n : Nat} (edges : List (Edge n)) (i : Fin n) : List MonoTy :=
  arrivalsAt (saturatedPoints edges) i

theorem finite_trace_exact {n : Nat} (edges : List (Edge n)) (i : Fin n) (s : MonoTy) :
    Reached edges i s ↔ s ∈ finiteTrace edges i := by
  rw [← saturated_points_iff]
  simp only [finiteTrace,arrivalsAt,List.mem_filterMap]
  constructor
  · intro h
    exact ⟨(i,s),h,by simp⟩
  · rintro ⟨⟨slot,t⟩,present,read⟩
    by_cases same : slot = i
    · subst slot
      have eq : t = s := by simpa using read
      subst t
      exact present
    · simp [same] at read

#print axioms finite_trace_exact

private def checkField (field : Nat) (next : List MonoTy) : {p : Polarity} → Ty Empty p → Bool
  | _,.never => true
  | _,.union a b => checkField field next a && checkField field next b
  | .producer,.record row => (CastExtension.fieldAt row field).any (containsPoint next)
  | _,_ => false
termination_by structural _ source => source

private theorem check_field_exact (label : Nat) (next : List MonoTy) (s : MonoTy) :
    checkField label next s = true ↔ followsField label next s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap →
      (checkField label next t = true ↔ followsField label next t) := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap ih =>
      intro t small
      cases t with
      | union a b =>
        have len : 1 + GroundCheck.nodeCount a + GroundCheck.nodeCount b < cap+1 := small
        simp only [checkField,followsField,Bool.and_eq_true_iff,ih a (by omega),ih b (by omega)]
      | record row =>
        simp only [checkField,followsField]
        cases got : CastExtension.fieldAt row label with
        | none => simp
        | some v => simp [containsPoint_iff]
      | param name => exact nomatch name
      | _ => simp [checkField,followsField]
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private def checkCall (inputs next : List MonoTy) : {p : Polarity} → Ty Empty p → Bool
  | _,.never => true
  | _,.union a b => checkCall inputs next a && checkCall inputs next b
  | .producer,.arrow d r => inputs.all (fun a => GroundCheck.accepts a d) && containsPoint next r
  | _,_ => false
termination_by structural _ source => source

private theorem check_call_exact (inputs next : List MonoTy) (s : MonoTy) :
    checkCall inputs next s = true ↔ followsCall inputs next s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap →
      (checkCall inputs next t = true ↔ followsCall inputs next t) := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap ih =>
      intro t small
      cases t with
      | union a b =>
        have len : 1 + GroundCheck.nodeCount a + GroundCheck.nodeCount b < cap+1 := small
        simp only [checkCall,followsCall,Bool.and_eq_true_iff,ih a (by omega),ih b (by omega)]
      | arrow d r =>
        simp only [checkCall,followsCall,Bool.and_eq_true_iff,List.all_eq_true,containsPoint_iff]
        apply and_congr_left
        intro _
        exact ⟨fun all x member => (GroundCheck.accepts_iff x d).mp (all x member),
          fun all x member => (GroundCheck.accepts_iff x d).mpr (all x member)⟩
      | param name => exact nomatch name
      | _ => simp [checkCall,followsCall]
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private def checkHigher {n : Nat} (trace : Fin n → List MonoTy) (dom : Fin n) (next : List MonoTy)
    (result : ResultPort n) : {p : Polarity} → Ty Empty p → Bool
  | _,.never => true
  | _,.union a b => checkHigher trace dom next result a && checkHigher trace dom next result b
  | .producer,.arrow d r =>
    ((negativeRequirements d).any (fun pairs =>
      pairs.all (fun q => containsPoint (trace dom) q.1 && result.check trace q.2))) && containsPoint next r
  | _,_ => false
termination_by structural _ source => source

private theorem check_higher_exact {n : Nat} (trace : Fin n → List MonoTy) (dom : Fin n) (next : List MonoTy)
    (result : ResultPort n) (s : MonoTy) :
    checkHigher trace dom next result s = true ↔ followsHigherCall trace dom next result s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap →
      (checkHigher trace dom next result t = true ↔ followsHigherCall trace dom next result t) := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap ih =>
      intro t small
      cases t with
      | union a b =>
        have len : 1 + GroundCheck.nodeCount a + GroundCheck.nodeCount b < cap+1 := small
        simp only [checkHigher,followsHigherCall,Bool.and_eq_true_iff,ih a (by omega),ih b (by omega)]
      | arrow d r =>
        cases h : negativeRequirements d <;>
          simp [checkHigher,followsHigherCall,h,List.all_eq_true,containsPoint_iff,ResultPort.check_exact]
      | param name => exact nomatch name
      | _ => simp [checkHigher,followsHigherCall]
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private def Edge.check {n : Nat} (trace : Fin n → List MonoTy) : Edge n → Bool
  | .seed i t _ => containsPoint (trace i) t
  | .relay i j _ => (trace i).all (containsPoint (trace j))
  | .field i l j => (trace i).all (checkField l (trace j))
  | .call i arg j => (trace i).all (checkCall (arg.tests trace) (trace j))
  | .higherCall i dom result j => (trace i).all (checkHigher trace dom (trace j) result)

private theorem edge_check_exact {n : Nat} (trace : Fin n → List MonoTy) (e : Edge n) :
    e.check trace = true ↔ e.Checked trace := by
  cases e <;> simp [Edge.check,Edge.Checked,List.all_eq_true,containsPoint_iff,check_field_exact,check_call_exact,check_higher_exact]

/-- Share a single saturated set between all input and output checks. -/
def decideEdges {n : Nat} (es : List (Edge n)) : Bool :=
  let points := saturatedPoints es
  es.all (Edge.check (arrivalsAt points))

theorem decide_edges_exact {n : Nat} (es : List (Edge n)) (body : Ty (Fin n) .producer) :
    decideEdges es = true ↔ ∃ t, (⟨n,es.map Edge.bound,body⟩ : Scheme).Instance t := by
  simp only [decideEdges,List.all_eq_true,edge_check_exact]
  exact exact_of_derivative_closure es _ (finite_trace_exact es) body

#print axioms decideEdges
#print axioms decide_edges_exact

mutual
  private def readArgument {n : Nat} (t : Ty (Fin n) .producer) : Option (CallArgument n) :=
    match t with
    | .param i => some (.slot i)
    | .record fields => (readArgumentRows fields).map .record
    | other => (CloseWrittenType.close other).map .fixed
  private def readArgumentRows {n : Nat} (fs : RecordTy (Fin n) .producer) : Option (CallArgumentRows n) :=
    match fs with
    | .nil => some .nil
    | .cons label field rest => do
      let head ← readArgument field
      let tail ← readArgumentRows rest
      some (.cons label head tail)
end

mutual
  private theorem read_argument_subst {n : Nat} (term : Ty (Fin n) .producer)
      (arg : CallArgument n) (parsed : readArgument term = some arg) (a : Assignment n) :
      term.subst a = arg.value a := by
    unfold readArgument at parsed
    split at parsed
    · cases (Option.some.inj parsed)
      rfl
    · rename_i fs
      cases h : readArgumentRows fs with
      | none => simp [h] at parsed
      | some inner =>
        have eq : CallArgument.record inner = arg := by simpa [h] using parsed
        subst arg
        exact congrArg Ty.record (read_argument_rows_subst fs inner h a)
    · cases h : CloseWrittenType.close term with
      | none => simp [h] at parsed
      | some typ =>
        have eq : CallArgument.fixed typ = arg := by simpa [h] using parsed
        subst arg
        exact CloseWrittenType.closed_subst term typ h a
  private theorem read_argument_rows_subst {n : Nat} (fs : RecordTy (Fin n) .producer)
      (result : CallArgumentRows n) (parsed : readArgumentRows fs = some result) (a : Assignment n) :
      fs.subst a = result.value a := by
    cases fs with
    | nil =>
      have eq : (CallArgumentRows.nil : CallArgumentRows n) = result := by simpa [readArgumentRows] using parsed
      subst result
      rfl
    | cons label field rest =>
      cases left : readArgument field with
      | none => simp [readArgumentRows,left] at parsed
      | some head =>
        cases right : readArgumentRows rest with
        | none => simp [readArgumentRows,left,right] at parsed
        | some tail =>
          have eq : CallArgumentRows.cons label head tail = result := by simpa [readArgumentRows,left,right] using parsed
          subst result
          simp only [RecordTy.subst,CallArgumentRows.value,read_argument_subst field head left a,
            read_argument_rows_subst rest tail right a]
end

private def parseEdge {n : Nat} : Bound (Fin n) → Option (Edge n)
  | .subtype (.param i) (.param j) => some (.relay i j false)
  | .accepts (.param i) (.param j) => some (.relay i j true)
  | .subtype (.param i) (.record (.cons label (.param j) .nil)) => some (.field i label j)
  | .accepts (.param i) (.arrow (.arrow (.param dom) result) (.param j)) =>
    (readResultPort result).map (fun t => .higherCall i dom t j)
  | .accepts (.param i) (.arrow arg (.param j)) => (readArgument arg).map (fun t => .call i t j)
  | .subtype source (.param i) => (CloseWrittenType.close source).map (fun t => .seed i t false)
  | .accepts source (.param i) => (CloseWrittenType.close source).map (fun t => .seed i t true)
  | _ => none

private theorem parse_edge_exact {n : Nat} (b : Bound (Fin n)) (e : Edge n)
    (read : parseEdge b = some e) (a : Assignment n) :
    Apply.Holds a e.bound ↔ Apply.Holds a b := by
  unfold parseEdge at read
  split at read
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
  · rename_i i dom result j
    change (readResultPort result).map (fun t => Edge.higherCall i dom t j) = some e at read
    cases h : readResultPort result with
    | none => rw [h] at read; contradiction
    | some t =>
      rw [h] at read
      have eq : Edge.higherCall i dom t j = e := Option.some.inj read
      subst e
      simp only [Apply.Holds,Edge.bound,Ty.subst,Polarity.flip]
      rw [t.subst_written]
      have sameTy : (show Ty (Fin n) .producer from result).subst a = t.value a :=
        readResultPort_subst result t h a
      exact Iff.of_eq (congrArg (fun u : MonoTy => Accepts CastTable.empty (a .producer i)
        (.arrow (.arrow (a .demand dom) u) (a .demand j))) sameTy.symm)
  · rename_i i arg j _
    change (readArgument arg).map (fun t => Edge.call i t j) = some e at read
    cases h : readArgument arg with
    | none => rw [h] at read; contradiction
    | some t =>
      rw [h] at read
      have eq : Edge.call i t j = e := Option.some.inj read
      subst e
      simp only [Apply.Holds,Edge.bound,Ty.subst,Polarity.flip]
      rw [t.subst_written]
      have sameTy : (show Ty (Fin n) .producer from arg).subst a = t.value a :=
        read_argument_subst arg t h a
      exact Iff.of_eq (congrArg (fun u : MonoTy =>
        Accepts CastTable.empty (a .producer i) (.arrow u (a .demand j))) sameTy.symm)
  · rename_i p i _
    cases h : CloseWrittenType.close p with
    | none => simp [h] at read
    | some t =>
      have eq : Edge.seed i t false = e := by simpa [h] using read
      subst e
      simp only [Apply.Holds,Edge.bound,Ty.subst,MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ h]
  · rename_i p i _
    cases h : CloseWrittenType.close p with
    | none => simp [h] at read
    | some t =>
      have eq : Edge.seed i t true = e := by simpa [h] using read
      subst e
      simp only [Apply.Holds,Edge.bound,Ty.subst,MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ h]
  · contradiction

private theorem identified_rows {n : Nat} (original : List (Bound (Fin n))) (es : List (Edge n))
    (parsed : original.mapM parseEdge = some es) (a : Assignment n) :
    (∀ e ∈ es, Apply.Holds a e.bound) ↔ ∀ b ∈ original, Apply.Holds a b := by
  induction original generalizing es with
  | nil =>
    have eq : [] = es := Option.some.inj parsed
    subst es
    simp
  | cons front rest ih =>
    cases h : parseEdge front with
    | none => simp [List.mapM_cons,h] at parsed
    | some e =>
      cases later : rest.mapM parseEdge with
      | none => simp [List.mapM_cons,h,later] at parsed
      | some es' =>
        have eq : e::es' = es := by simpa [List.mapM_cons,h,later] using parsed
        subst es
        simp only [List.forall_mem_cons,parse_edge_exact front e h a,ih es' later]

/-- The residual is read without guessing or introducing any slot. -/
def readPacket (s : Scheme) : Option (List (Edge s.parameters)) :=
  s.bounds.mapM parseEdge

/-- Reading the mixed graph preserves each particular result type,
in both directions with the original assignment. -/
theorem read_preserves_instances (s : Scheme) (es : List (Edge s.parameters))
    (read : readPacket s = some es) (t : MonoTy) :
    (⟨s.parameters,es.map Edge.bound,s.body⟩ : Scheme).Instance t ↔ s.Instance t := by
  have same (a : Assignment s.parameters) := identified_rows s.bounds es read a
  constructor
  · rintro ⟨a,coherent,kept,out⟩
    have validated : ∀ e ∈ es, Apply.Holds a e.bound := by
      intro e present
      have h := kept e.bound (List.mem_map.mpr ⟨e,present,rfl⟩)
      cases e with
      | seed _ _ sign | relay _ _ sign => cases sign <;> exact h
      | _ => exact h
    refine ⟨a,coherent,?_,out⟩
    intro b occurs
    have v := (same a).mp validated b occurs
    cases b <;> exact v
  · rintro ⟨a,coherent,kept,out⟩
    have original : ∀ b ∈ s.bounds, Apply.Holds a b := by
      intro b occurs
      cases b <;> exact kept _ occurs
    refine ⟨a,coherent,?_,out⟩
    intro b authored
    obtain ⟨e,belongs,rfl⟩ := List.mem_map.mp authored
    have valid := (same a).mpr original e belongs
    cases e with
    | seed _ _ sign | relay _ _ sign => cases sign <;> exact valid
    | _ => exact valid

def decideOpenPacket (s : Scheme) : Option Bool :=
  (readPacket s).map decideEdges

theorem decide_open_packet_exact (s : Scheme) (yes : Bool) (read : decideOpenPacket s = some yes) :
    yes = true ↔ ∃ t, s.Instance t := by
  cases h : readPacket s with
  | none => simp [decideOpenPacket,h] at read
  | some es =>
    have value : decideEdges es = yes := by simpa [decideOpenPacket,h] using read
    subst yes
    rw [decide_edges_exact es s.body]
    exact ⟨fun ⟨t,p⟩ => ⟨t,(read_preserves_instances _ _ h _).mp p⟩,
      fun ⟨t,p⟩ => ⟨t,(read_preserves_instances _ _ h _).mpr p⟩⟩

#print axioms read_preserves_instances
#print axioms decideOpenPacket
#print axioms decide_open_packet_exact

private def isOpenCall {n : Nat} : Edge n → Bool
  | .call _ input _ => input.isOpen
  | .higherCall .. => true
  | _ => false

/-- The derivative route still handles only packets with an open input;
other packets keep the preceding closed-domain route. Fixed arguments
may occur alongside open calls, including shared slots inside finite records,
without adding graph vertices. -/
def recognized (s : Scheme) : Bool :=
  (readPacket s).any (fun es => es.any isOpenCall)

def decision (s : Scheme) : Option Bool :=
  (readPacket s).bind (fun es => if es.any isOpenCall then some (decideEdges es) else none)

private theorem decision_eq (s : Scheme) :
    decision s = if recognized s then decideOpenPacket s else none := by
  cases parsed : readPacket s <;>
    simp [decision,recognized,decideOpenPacket,parsed]

theorem decision_exact (s : Scheme) (v : Bool) (decided : decision s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  rw [decision_eq] at decided
  split at decided
  · exact decide_open_packet_exact s v decided
  · contradiction

theorem recognized_has_decision (s : Scheme) (seen : recognized s = true) :
    ∃ v, decision s = some v := by
  cases h : readPacket s with
  | none => simp [recognized,h] at seen
  | some es =>
    exact ⟨decideEdges es,by simp [decision_eq,seen,decideOpenPacket,h]⟩

theorem recognized_model_accepted (s : Scheme) (seen : recognized s = true)
    (actual : ∃ t, s.Instance t) : decision s = some true := by
  obtain ⟨v,decisionAt⟩ := recognized_has_decision s seen
  rw [(decision_exact s v decisionAt).mpr actual] at decisionAt
  exact decisionAt

#print axioms decision
#print axioms decision_exact
#print axioms recognized_model_accepted

end Yulang.Goal.OpenOutputTrace
