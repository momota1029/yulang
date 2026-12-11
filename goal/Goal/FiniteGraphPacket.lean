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

/-- Test a proposed substitution in the fixed all-cast order. A
successful older cheap check remains useful, but failure of that check
is not used as evidence against the proposed substitution. -/
private def exactAuthoredSubtype (p q : MonoTy) : Bool :=
  SubtypeWitness.check p q || ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.checkFast p q

private theorem exact_authored_subtype (p q : MonoTy) :
    exactAuthoredSubtype p q = true ↔ Subtype p q := by
  rw [exactAuthoredSubtype,Bool.or_eq_true_iff,
    ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.check_fast_exact]
  exact ⟨fun h => h.elim (SubtypeWitness.check_sound p q) id,Or.inr⟩

private def checksAuthored {n : Nat} (a : Lexical.Assignment n) : Bound (Fin n) → Bool
  | .subtype p q => exactAuthoredSubtype (p.subst a) (q.subst a)
  | .accepts p q => GroundCheck.accepts (p.subst a) (q.subst a)

private theorem checks_authored_exact {n : Nat} (a : Lexical.Assignment n) (row : Bound (Fin n)) :
    checksAuthored a row = true ↔ Apply.Holds a row := by
  cases row with
  | subtype p q => exact exact_authored_subtype _ _
  | accepts p q => exact GroundCheck.accepts_iff _ _

private def verifiesOriginal (s : Scheme) (a : Assignment s.parameters) : Bool :=
  s.bounds.all (checksAuthored a)

private theorem verifies_original_exact (s : Scheme) (a : Assignment s.parameters) :
    verifiesOriginal s a = true ↔ ∀ row ∈ s.bounds, Apply.Holds a row := by
  rw [verifiesOriginal,List.all_eq_true]
  exact ⟨fun yes row occurs => (checks_authored_exact a row).mp (yes row occurs),
    fun yes row occurs => (checks_authored_exact a row).mpr (yes row occurs)⟩

private theorem original_instance (s : Scheme) (a : Assignment s.parameters)
    (compatible : Intro.Compatible a) (checked : verifiesOriginal s a = true) :
    ∃ t, s.Instance t := by
  refine ⟨s.body.subst a,a,compatible,?_,rfl⟩
  intro b authored
  have yes := (verifies_original_exact s a).mp checked b authored
  cases b <;> exact yes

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

/-- The verifier is exact for the proposed finite assignment; searching
which assignment to propose is still a separate problem. -/
theorem ground_call_witness_exact_at_assignment (s : Scheme) (cap : Nat) :
    groundCallWitness s cap = true ↔
      ∀ row ∈ s.bounds, Apply.Holds (tryPairedGroundModel s cap) row :=
  verifies_original_exact s (tryPairedGroundModel s cap)

/-- An incomplete closed comparison never becomes a negative filter
when checking the same candidate. -/
theorem ground_call_old_checks_preserved (s : Scheme) (cap : Nat)
    (yes : s.bounds.all (fun b => match b with
      | .subtype p q => SubtypeWitness.check (p.subst (tryPairedGroundModel s cap))
          (q.subst (tryPairedGroundModel s cap))
      | .accepts p q => GroundCheck.accepts (p.subst (tryPairedGroundModel s cap))
          (q.subst (tryPairedGroundModel s cap))) = true) :
    groundCallWitness s cap = true := by
  apply (ground_call_witness_exact_at_assignment s cap).mpr
  intro row used
  have now := List.all_eq_true.mp yes row used
  cases row with
  | subtype p q => exact SubtypeWitness.check_sound _ _ now
  | accepts p q => exact (GroundCheck.accepts_iff _ _).mp now

#print axioms ground_call_witness_exact_at_assignment
#print axioms ground_call_old_checks_preserved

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

/-- A measured result carries the precise number of units spent by the
former guarded traversal. The unit count is for the comparison theorem;
the executable construction below needs no attempted work limit. -/
private def spendMeasured {α : Type} (m : α × Nat) (budget : Nat) :
    Option (α × Nat) :=
  if m.2 ≤ budget then some (m.1,budget-m.2) else none

private def measureStep {α β : Type} (step : α → β → α × Nat)
    (state : α × Nat) (b : β) : α × Nat :=
  let next := step state.1 b
  (next.1,state.2+next.2)

private def measureFold {α β : Type} (step : α → β → α × Nat) (a : α)
    (xs : List β) : α × Nat :=
  xs.foldl (measureStep step) (a,0)

private theorem measure_fold_initial {α β : Type} (step : α → β → α × Nat)
    (xs : List β) (a : α) (used : Nat) :
    xs.foldl (measureStep step) (a,used) =
      ((measureFold step a xs).1,used+(measureFold step a xs).2) := by
  induction xs generalizing a used with
  | nil => simp [measureFold]
  | cons x xs ih =>
    simp only [measureFold,List.foldl_cons,measureStep,Nat.zero_add]
    rw [ih,ih]
    simp [Nat.add_assoc]

private theorem measure_fold_cons {α β : Type} (step : α → β → α × Nat)
    (a : α) (x : β) (xs : List β) :
    measureFold step a (x::xs) =
      ((measureFold step (step a x).1 xs).1,(step a x).2+(measureFold step (step a x).1 xs).2) := by
  unfold measureFold
  simp only [List.foldl_cons,measureStep,Nat.zero_add]
  rw [measure_fold_initial]
  rfl

private theorem measure_fold_spend {α β : Type} (step : α → β → α × Nat) (xs : List β)
    (a : α) (budget : Nat) :
    xs.foldlM (fun (state : α × Nat) b => spendMeasured (step state.1 b) state.2) (a,budget) =
      spendMeasured (measureFold step a xs) budget := by
  induction xs generalizing a budget with
  | nil => simp [List.foldlM,measureFold,spendMeasured]
  | cons x xs ih =>
    simp only [List.foldlM_cons,measure_fold_cons]
    cases h : step a x with
    | mk b used =>
      by_cases fit : used ≤ budget
      · rw [show spendMeasured (b,used) budget = some (b,budget-used) by
          simp [spendMeasured,fit]]
        change xs.foldlM _ (b,budget-used) = _
        rw [ih]
        by_cases fitTail : (measureFold step b xs).2 ≤ budget-used
        · have allFit : used+(measureFold step b xs).2 ≤ budget := by omega
          have same : budget-used-(measureFold step b xs).2 =
              budget-(used+(measureFold step b xs).2) := by omega
          simp [spendMeasured,fitTail,allFit,same]
        · have big : ¬ used+(measureFold step b xs).2 ≤ budget := by omega
          simp [spendMeasured,fitTail,big]
      · have bad : ¬ used + (measureFold step b xs).2 ≤ budget := by omega
        simp [spendMeasured,fit,bad]

private def buildMixedMeasured {n : Nat} (next : Network n) (leaf : Fin n → List Demand) :
    Nat → Scope n → List Demand → MonoTy × Nat
  | 0,_,_ => (.never,1)
  | fuel+1,s,carried =>
    let localNeeds := carried ++ s.flatMap leaf
    let size := demandSize localNeeds
    let edges := keys next s
    let active := localNeeds.flatMap flattenNeeds
    let names := (edges ++ active.flatMap recordFields).eraseDups
    let start := size + names.length + 2
    if edges.isEmpty then (buildNeutral (size+1) localNeeds,start)
    else if ! allRecords active then (.never,start)
    else
      let (backwards,spent) := measureFold (fun children label =>
        let obligations := active.filterMap (fieldNeeds label)
        let childScope := targets next s label
        let (value,cost) :=
          if childScope.isEmpty then
            let c := demandSize obligations + 1
            (buildNeutral c obligations,c)
          else buildMixedMeasured next leaf fuel childScope obligations
        ((label,value)::children,cost)) ([] : List (Nat × MonoTy)) names
      (.record (assembleFields backwards.reverse),start+spent)

set_option linter.unusedSimpArgs false in
private theorem mixed_measured_spend {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (fuel : Nat) (s : Scope n) (carried : List Demand) (budget : Nat) :
    buildMixedAt next leaf fuel s carried budget =
      spendMeasured (buildMixedMeasured next leaf fuel s carried) budget := by
  induction fuel generalizing s carried budget with
  | zero => rfl
  | succ fuel ih =>
    simp only [buildMixedAt,buildMixedMeasured]
    let localNeeds := carried ++ s.flatMap leaf
    let size := demandSize localNeeds
    let edges := keys next s
    let active := localNeeds.flatMap flattenNeeds
    let names := (edges ++ active.flatMap recordFields).eraseDups
    let start := size + names.length + 2
    let step : List (Nat × MonoTy) → Nat → List (Nat × MonoTy) × Nat := fun children l =>
      let obligations := active.filterMap (fieldNeeds l)
      let childScope := targets next s l
      let (value,cost) :=
        if childScope.isEmpty then
          let c := demandSize obligations+1
          (buildNeutral c obligations,c)
        else buildMixedMeasured next leaf fuel childScope obligations
      ((l,value)::children,cost)
    have runStep (children : List (Nat × MonoTy)) (left l : Nat) :
        (do
          let obligations := active.filterMap (fieldNeeds l)
          let childScope := targets next s l
          let (value,remaining) ←
            if childScope.isEmpty then
              let cost := demandSize obligations + 1
              if cost ≤ left then some (buildNeutral cost obligations,left-cost) else none
            else buildMixedAt next leaf fuel childScope obligations left
          some ((l,value)::children,remaining)) = spendMeasured (step children l) left := by
      unfold step
      by_cases empty : (targets next s l).isEmpty = true
      · simp [empty,spendMeasured]
      · simp [empty,ih,spendMeasured]
        by_cases fits : (buildMixedMeasured next leaf fuel (targets next s l)
            (List.filterMap (fieldNeeds l) active)).2 ≤ left
        · simp [fits]
        · simp [fits] <;> rfl
    have eq : (fun (state : List (Nat × MonoTy) × Nat) l => do
        let obligations := active.filterMap (fieldNeeds l)
        let childScope := targets next s l
        let (value,remaining) ←
          if childScope.isEmpty then
            let cost := demandSize obligations + 1
            if cost ≤ state.2 then some (buildNeutral cost obligations,state.2-cost) else none
          else buildMixedAt next leaf fuel childScope obligations state.2
        some ((l,value)::state.1,remaining)) =
        (fun state l => spendMeasured (step state.1 l) state.2) := by
      funext state l
      exact runStep state.1 state.2 l
    change (if start > budget then _ else
      if edges.isEmpty then _ else if ! allRecords active then _ else
        (do
          let (backwards,left) ← names.foldlM _ (([] : List (Nat × MonoTy)),budget-start)
          some (.record (assembleFields backwards.reverse),left))) =
        spendMeasured (if edges.isEmpty then (buildNeutral (size+1) localNeeds,start)
          else if ! allRecords active then (.never,start)
          else let m := measureFold step [] names
               (.record (assembleFields m.1.reverse),start+m.2)) budget
    rw [eq, measure_fold_spend]
    by_cases room : start ≤ budget
    · have no : ¬ start > budget := by omega
      simp only [no,ite_false]
      by_cases noEdges : edges.isEmpty = true
      · simp only [noEdges,ite_true,spendMeasured,room] <;> rfl
      · by_cases clash : (! allRecords active) = true
        · simp only [noEdges,clash,Bool.false_eq_true,ite_true,ite_false,spendMeasured,room] <;> rfl
        · simp only [noEdges,clash,ite_false]
          by_cases tailFit : (measureFold step [] names).2 ≤ budget-start
          · have allFit : start+(measureFold step [] names).2 ≤ budget := by omega
            have same : budget-start-(measureFold step [] names).2 =
               budget-(start+(measureFold step [] names).2) := by omega
            simp [spendMeasured,tailFit,allFit,same]
          · have noFit : ¬ start+(measureFold step [] names).2 ≤ budget := by omega
            simp [spendMeasured,tailFit,noFit] <;> rfl
    · have yes : start > budget := by omega
      simp only [yes,ite_true]
      split
      · simp [spendMeasured,room]
      · split
        · simp [spendMeasured,room]
        · have no : ¬ start + (measureFold step [] names).2 ≤ budget := by omega
          simp [spendMeasured,no]

/-- The construction height is supplied by the input's closed lower bounds.
Every branch terminates, including in the presence of a graph cycle. -/
private def measuredMixedPacket {n : Nat} (rows : List (Clause n))
    (ts : List (Fin n × Demand)) (depth : Nat) : Array MonoTy × Nat :=
  let graph := Vector.ofFn (outgoing rows)
  let ends := Vector.ofFn (closedNeeds rows ts)
  measureFold (fun values (i : Fin n) =>
    let m := buildMixedMeasured (fun j => graph[j.val]) (fun j => ends[j.val]) depth [i] []
    (values.push m.1,m.2)) (#[] : Array MonoTy) (List.finRange n)

private def proposeMixed {n : Nat} (rows : List (Clause n))
    (ts : List (Fin n × Demand)) (depth : Nat) : Fin n → MonoTy :=
  let values := (measuredMixedPacket rows ts depth).1
  fun i => values[i.val]?.getD .never

private def replayWithBudget {n : Nat} (rows : List (Clause n))
    (ts : List (Fin n × Demand)) (depth budget : Nat) : Option (Array MonoTy × Nat) :=
  let graph := Vector.ofFn (outgoing rows)
  let ends := Vector.ofFn (closedNeeds rows ts)
  (List.finRange n).foldlM (fun (values,left) i => do
    let (value,remaining) ← buildMixedAt (fun j => graph[j.val]) (fun j => ends[j.val]) depth [i] [] left
    pure (values.push value,remaining)) ((#[] : Array MonoTy),budget)

/-- The input-specific cost is enough for the whole packet, with the same
ordered vector as a guarded run. Every smaller allowance fails, and every
larger allowance returns precisely the unused difference. -/
private theorem mixed_packet_budget_exact {n : Nat} (rows : List (Clause n))
    (ts : List (Fin n × Demand)) (depth budget : Nat) :
    replayWithBudget rows ts depth budget =
      spendMeasured (measuredMixedPacket rows ts depth) budget := by
  unfold replayWithBudget measuredMixedPacket
  let graph := Vector.ofFn (outgoing rows)
  let ends := Vector.ofFn (closedNeeds rows ts)
  let step : Array MonoTy → Fin n → Array MonoTy × Nat := fun values i =>
    let m := buildMixedMeasured (fun j => graph[j.val]) (fun j => ends[j.val]) depth [i] []
    (values.push m.1,m.2)
  have eq :
      (fun (state : Array MonoTy × Nat) (i : Fin n) =>
        (show Option (Array MonoTy × Nat) from do
          let (values,budget) := state
          let (value,left) ← buildMixedAt (fun j => graph[j.val]) (fun j => ends[j.val]) depth [i] [] budget
          pure (values.push value,left))) =
        (fun state i => spendMeasured (step state.1 i) state.2) := by
    funext state i
    cases state
    simp only
    rw [mixed_measured_spend]
    unfold spendMeasured step
    split <;> rfl
  change (List.finRange n).foldlM _ ((#[] : Array MonoTy),budget) =
    spendMeasured (measureFold step (#[] : Array MonoTy) (List.finRange n)) budget
  rw [eq,measure_fold_spend]

private theorem mixed_packet_budget_sufficient {n : Nat} (rows : List (Clause n))
    (ts : List (Fin n × Demand)) (depth : Nat) :
    replayWithBudget rows ts depth (measuredMixedPacket rows ts depth).2 =
      some ((measuredMixedPacket rows ts depth).1,0) := by
  rw [mixed_packet_budget_exact]
  simp [spendMeasured]

#print axioms mixed_packet_budget_exact
#print axioms mixed_packet_budget_sufficient

private def hasStructuralCycle {n : Nat} (rows : List (Clause n)) : Bool :=
  let links := rows.filterMap (fun c => match c with
    | .edge i _ j | .alias i j _ => some (i,j)
    | _ => none)
  let graph : FiniteLowerGraph.Problem n := ⟨links,[],[],[]⟩
  rows.any (fun c => match c with
    | .edge i _ j => FiniteLowerGraph.sparseReached graph j i
    | _ => false)


/-- Check the finite unfolding at the height given by the authored lower
bounds. When every row is covered, comparing observations suffices;
otherwise a positive result must still check every original bound. -/
def checkMixed (s : Scheme) : Option Bool :=
  let rows := s.bounds.filterMap decode
  let terms := s.bounds.filterMap terminal
  if terms.isEmpty || ! hasStructuralCycle rows then none else
    let depth := terminalCutoff (ingress rows)
    if mixedScan rows terms depth then
      let proposal := proposeMixed rows terms depth
      if coversEveryBound s && realizedKeys (depthNeeded rows terms depth) proposal then some true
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
      · rename_i certified
        obtain ⟨allRead,occurs⟩ := Bool.and_eq_true_iff.mp certified
        cases result
        exact ⟨fun _ => complete_certified_packet s _ allRead scanPassed occurs,fun _ => rfl⟩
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

/-- A replay which fit any budget returned the same ordered values. -/
private theorem mixed_replay_values {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (depth budget left : Nat) (values : Array MonoTy)
    (replayed : replayWithBudget rows ts depth budget = some (values,left)) :
    proposeMixed rows ts depth = (fun i => values[i.val]?.getD .never) := by
  rw [mixed_packet_budget_exact] at replayed
  unfold spendMeasured at replayed
  split at replayed
  · have equal := congrArg Prod.fst (Option.some.inj replayed)
    unfold proposeMixed
    rw [equal]
  · contradiction

/-- Factored reference for the former checker: a caller could decline to
make the proposal, limit the traversal, and gate the exact certificate.
All three controls could only change a definite verdict to no verdict. -/
private def guardedMixed (s : Scheme) (enabled exactEnabled : Bool) (budget : Nat) : Option Bool :=
  let rows := s.bounds.filterMap decode
  let terms := s.bounds.filterMap terminal
  if terms.isEmpty || !hasStructuralCycle rows then none else
    let depth := terminalCutoff (ingress rows)
    if mixedScan rows terms depth then
      if !enabled then none else
        match replayWithBudget rows terms depth budget with
        | none => none
        | some (values,_) =>
          let proposal : Fin s.parameters → MonoTy := fun i => values[i.val]?.getD .never
          if exactEnabled && coversEveryBound s &&
            realizedKeys (depthNeeded rows terms depth) proposal then some true
          else if verifiesOriginal s (modelFromProduced proposal) then some true else none
    else some false

private theorem mixed_guarded_verdict_preserved (s : Scheme) (enabled exactEnabled : Bool)
    (budget : Nat) (answer : Bool)
    (old : guardedMixed s enabled exactEnabled budget = some answer) :
    checkMixed s = some answer := by
  unfold guardedMixed at old
  unfold checkMixed
  dsimp only at old ⊢
  split at old
  · contradiction
  · rename_i applies
    rw [ite_eq_right applies]
    split at old
    · rename_i scan
      rw [ite_eq_left scan]
      split at old
      · contradiction
      · cases h : replayWithBudget (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
          (terminalCutoff (ingress (s.bounds.filterMap decode))) budget with
        | none => simp [h] at old
        | some result =>
          obtain ⟨values,left⟩ := result
          simp only [h] at old
          rw [mixed_replay_values _ _ _ budget left values h]
          let accepted :=
            coversEveryBound s &&
              realizedKeys (depthNeeded (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
                (terminalCutoff (ingress (s.bounds.filterMap decode))))
                (fun i => values[i.val]?.getD .never)
          let backup :=
            verifiesOriginal s (modelFromProduced (fun i => values[i.val]?.getD .never))
          change (if accepted then some true else if backup then some true else none) = _
          change (if (exactEnabled && coversEveryBound s &&
              realizedKeys (depthNeeded (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
                (terminalCutoff (ingress (s.bounds.filterMap decode))))
                (fun i => values[i.val]?.getD .never)) then
                  some true else if backup then some true else none) = _ at old
          have regroup : (exactEnabled && coversEveryBound s &&
              realizedKeys (depthNeeded (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
                (terminalCutoff (ingress (s.bounds.filterMap decode))))
                (fun i => values[i.val]?.getD .never)) = (exactEnabled && accepted) := by
            exact Bool.and_assoc _ _ _
          rw [regroup] at old
          cases ra : accepted <;> cases bo : backup <;> cases exactEnabled <;> simp_all
    · rename_i failed
      rw [ite_eq_right failed]
      exact old

#print axioms mixed_guarded_verdict_preserved

#print axioms check_mixed_exact

/-- Realize a closed demand by a producer and its exact polar mirror.
The original demand and the mirror need not have the same individual
probes: the equivalence is on the closed producers accepting them. -/
structure DemandRealization where
  producer : Demand → MonoTy
  consumer : Demand → Demand
  acceptance : ∀ p d, Accepts CastTable.empty p (consumer d) ↔ Accepts CastTable.empty p d
  mirror : ∀ d c k (q : Probe), q.holdsAt c k (producer d) ↔ q.holdsAt c k (consumer d)

private theorem realization_self (m : DemandRealization) (d : Demand) :
    Accepts CastTable.empty (m.producer d) d :=
  (m.acceptance _ _).mp (fun k q h => (m.mirror d _ k q).mpr h)

private theorem realization_least (m : DemandRealization) (t : MonoTy) (d : Demand)
    (fits : Accepts CastTable.empty t d) : Subtype t (m.producer d) := by
  apply FunctionOrder.subtype_of_probes
  intro c k q h
  exact empty_accepts_extends t (m.consumer d) ((m.acceptance _ _).mpr fits) c k q
    ((m.mirror d c k q).mp h)

/-- Covariantly lift acceptance equivalence through one written field.
This uses the actual first field of each lower producer, not the
unjustified equality of probes on the two requirements. -/
private theorem map_field_acceptance (l : Nat) (d e : Demand)
    (map : ∀ t, Accepts CastTable.empty t d → Accepts CastTable.empty t e)
    (t : MonoTy)
    (before : Accepts CastTable.empty t (.record (.cons l d .nil))) :
    Accepts CastTable.empty t (.record (.cons l e .nil)) := by
  cases ht : t
  all_goals rw [ht] at before
  case param a => exact nomatch a
  case never => exact Order.never_accepts_all_demands _ _
  case union x y =>
    obtain ⟨bx,by'⟩ := (Order.accepts_union_iff _ _ _ _).mp before
    exact (Order.accepts_union_iff _ _ _ _).mpr
      ⟨map_field_acceptance l d e map x bx,map_field_acceptance l d e map y by'⟩
  case record fields =>
    obtain ⟨child,field,haveD⟩ := (RecordOrder.record_acceptance _ _ _).mp before l d (by simp [fieldAt])
    apply (RecordOrder.record_acceptance _ _ _).mpr
    intro name ask hit
    by_cases same : l = name
    · subst name
      simp [fieldAt] at hit
      subst ask
      exact ⟨child,field,map child haveD⟩
    · simp [fieldAt,same] at hit
  all_goals
    have absurd := before 0 .records True.intro
    simp [Probe.holdsAt,Probe.step] at absurd
termination_by sizeOf t
decreasing_by all_goals rw [ht] <;> simp_wf <;> omega

private theorem realization_field (m : DemandRealization) (l : Nat) (d : Demand) (t : MonoTy)
    (fits : Accepts CastTable.empty t (.record (.cons l d .nil))) :
    Subtype t (.record (.cons l (m.producer d) .nil)) := by
  have mapped := map_field_acceptance l d (m.consumer d) (fun u a => (m.acceptance u d).mpr a) t fits
  apply FunctionOrder.subtype_of_probes
  intro c k q observed
  apply empty_accepts_extends _ _ mapped c k q
  cases q with
  | field label test =>
    obtain ⟨u,field,pass⟩ := (holds_field _ _ _ _ _).mp observed
    by_cases eq : l = label
    · subst label
      have same : m.producer d = u := by simpa [fieldAt] using field
      subst u
      exact (holds_field _ _ _ _ _).mpr ⟨m.consumer d,by simp [fieldAt],(m.mirror d c k test).mp pass⟩
    · simp [fieldAt,eq] at field
  | _ => cases k <;> exact observed

private theorem canonical_mixed_supply {n : Nat} (m : DemandRealization)
    (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (pass : mixedScan rows ts (terminalCutoff (ingress rows)) = true) :
    ∃ a : Assignment n, Intro.Compatible a ∧ (∀ r ∈ rows, r.Holds a) ∧
      (∀ x ∈ ts, Accepts CastTable.empty (a .producer x.1) x.2) := by
  let net := outgoing rows
  let leaves := closedNeeds rows ts
  let cap := terminalCutoff (ingress rows)
  let bottom := mixedNeed net leaves .never cap
  let a : Assignment n := fun p i => match p with
    | .producer => m.producer (bottom [i])
    | .demand => m.consumer (bottom [i])
  have scanSeeds : ∀ x ∈ ingress rows,
      Accepts CastTable.empty x.2 (mixedNeed net leaves .any cap [x.1]) := by
    simp only [mixedScan,Vector.getElem_ofFn,List.all_eq_true] at pass
    intro seed present
    exact (seed_check_exact _ _ .any seed.2 _ _).mp (pass seed present)
  have allSeeds (i : Fin n) (source : MonoTy) (used : (i,source) ∈ ingress rows) :
      Accepts CastTable.empty source (bottom [i]) := by
    have small : recordHeight source < cap :=
      below_clearance (fun x => recordHeight x.2) (ingress rows) (i,source) used
    exact (finite_source_height_cut_independent net leaves source [i] cap cap .any .never small small).mp
      (scanSeeds _ used)
  have fromAlias (i j : Fin n) (sign : Bool) (used : Clause.alias i j sign ∈ rows) :
      Accepts CastTable.empty (m.producer (bottom [i])) (bottom [j]) := by
    intro k q seen
    apply realization_self m _ k q
    apply mixed_bottom_dominates net leaves [i] [j] cap cap (Nat.le_refl _) ?_ _ _ _ seen
    constructor
    · intro edge there
      obtain ⟨owner,here,issued⟩ := List.mem_flatMap.mp there
      have same : owner = j := List.mem_singleton.mp here
      subst owner
      exact List.mem_flatMap.mpr ⟨i,List.mem_cons_self,alias_contains_outgoing rows i j sign used edge issued⟩
    · simpa [leaves] using closure_alias_leaf rows ts i j sign used
  refine ⟨a,fun i c k q h => (m.mirror (bottom [i]) c k q).mp h,?_,?_⟩
  · intro r used
    cases r with
    | edge i l j =>
      apply realization_field m l (bottom [j])
      intro k q observed
      have edge : (l,j) ∈ net i := (outgoing_iff rows i j l).mpr
        ⟨i,FiniteLowerGraph.reaches_self _ n i,used⟩
      exact realization_self m _ k q (mixed_bottom_edge net leaves i j l cap edge _ _ _ observed)
    | alias i j sign =>
      cases sign
      · exact realization_least m _ _ (fromAlias i j false used)
      · exact (m.acceptance _ _).mpr (fromAlias i j true used)
    | lower i t =>
      exact realization_least m _ _ (allSeeds i t ((ingress_iff rows i t).mpr (.inl used)))
    | signed i t =>
      exact (m.acceptance _ _).mpr (allSeeds i t ((ingress_iff rows i t).mpr (.inr used)))
  · rintro ⟨i,d⟩ there k q test
    have positive : 0 < cap := by simp [cap,terminalCutoff,clearance]
    obtain ⟨depth,h⟩ : ∃ depth, cap = depth+1 :=
      ⟨cap.pred,(Nat.succ_pred_eq_of_pos positive).symm⟩
    have seen : d ∈ [i].flatMap leaves := List.mem_flatMap.mpr
      ⟨i,List.mem_cons_self,(closed_needs_iff rows ts i d).mpr
        ⟨i,there,FiniteLowerGraph.reaches_self _ n i⟩⟩
    apply realization_self m (bottom [i]) k q
    change q.holdsAt CastTable.empty k (mixedNeed net leaves .never cap [i])
    rw [h,mixedNeed,addNeeds_probe]
    exact .inr ⟨d,seen,test⟩

/-- All terminal observations and all one-step requirements are
conjoined at each slot. The zero cut is chosen independently of the
graph, and .never is used for the realized model. -/
private def jointOutputCut {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (base : Demand) : Nat → Fin n → Demand
  | 0,_ => base
  | h+1,i => addNeeds (leaf i ++ (edge i).map (fun (step,j) =>
      extendOutput step (jointOutputCut edge leaf base h j))) .any

private theorem extend_output_mono (step : Nat ⊕ MonoTy) (d e : Demand)
    (inc : ∀ k (q : Probe), q.holdsAt CastTable.empty k d → q.holdsAt CastTable.empty k e)
    (k : Nat) (q : Probe) (h : q.holdsAt CastTable.empty k (extendOutput step d)) :
    q.holdsAt CastTable.empty k (extendOutput step e) := by
  cases step with
  | inl l =>
    cases q with
    | field label test =>
      obtain ⟨u,field,pass⟩ := (holds_field _ _ _ _ _).mp h
      by_cases same : l = label
      · subst label
        have eq : d = u := by simpa [fieldAt] using field
        subst u
        exact (holds_field _ _ _ _ _).mpr ⟨e,by simp [fieldAt],inc k test pass⟩
      · simp [fieldAt,same] at field
    | _ => cases k <;> exact h
  | inr arg =>
    cases k <;> cases q <;> try exact h
    case zero.call input test => exact ⟨h.1,inc 0 test h.2⟩
    case succ.call k input test => exact ⟨h.1,inc (k+1) test h.2⟩

private theorem joint_next {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (base : Demand) (h : Nat) (i j : Fin n)
    (step : Nat ⊕ MonoTy) (mem : (step,j) ∈ edge i) (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (extendOutput step (jointOutputCut edge leaf base h j))) :
    q.holdsAt CastTable.empty k (jointOutputCut edge leaf base (h+1) i) := by
  rw [jointOutputCut,addNeeds_probe]
  exact .inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨(step,j),mem,rfl⟩),seen⟩

private theorem joint_no_more_than_bottom {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (h : Nat) (i : Fin n) (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (jointOutputCut edge leaf .never (h+1) i)) :
    q.holdsAt CastTable.empty k (jointOutputCut edge leaf .never h i) := by
  induction h generalizing i k q with
  | zero => exact FunctionOrder.neverProbe _ _ _
  | succ h ih =>
    rw [jointOutputCut,addNeeds_probe] at seen ⊢
    rcases seen with base | ⟨d,mem,obs⟩
    · exact .inl base
    rcases List.mem_append.mp mem with isLeaf | isEdge
    · exact .inr ⟨d,List.mem_append_left _ isLeaf,obs⟩
    obtain ⟨⟨step,j⟩,arc,eq⟩ := List.mem_map.mp isEdge
    subst d
    exact .inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨(step,j),arc,rfl⟩),
      extend_output_mono step _ _ (ih j) k q obs⟩

private theorem joint_site_inclusion {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (base : Demand) (h : Nat) (i j : Fin n)
    (arcs : ∀ a ∈ edge j, a ∈ edge i) (leaves : ∀ d ∈ leaf j, d ∈ leaf i)
    (k : Nat) (q : Probe) (seen : q.holdsAt CastTable.empty k (jointOutputCut edge leaf base h j)) :
    q.holdsAt CastTable.empty k (jointOutputCut edge leaf base h i) := by
  cases h with
  | zero => exact seen
  | succ h =>
    rw [jointOutputCut,addNeeds_probe] at seen ⊢
    rcases seen with same | ⟨d,mem,obs⟩
    · exact .inl same
    rcases List.mem_append.mp mem with isLeaf | isEdge
    · exact .inr ⟨d,List.mem_append_left _ (leaves d isLeaf),obs⟩
    obtain ⟨⟨step,into⟩,arc,rfl⟩ := List.mem_map.mp isEdge
    exact .inr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,arcs _ arc,rfl⟩),obs⟩

private theorem joint_succ_accepts {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (base : Demand) (h : Nat) (i : Fin n) (t : MonoTy)
    (term : ∀ d ∈ leaf i, Accepts CastTable.empty t d)
    (next : ∀ step j, (step,j) ∈ edge i → Accepts CastTable.empty t
      (extendOutput step (jointOutputCut edge leaf base h j))) :
    Accepts CastTable.empty t (jointOutputCut edge leaf base (h+1) i) := by
  intro k q seen
  rw [jointOutputCut,addNeeds_probe] at seen
  rcases seen with any | ⟨d,mem,obs⟩
  · exact FunctionOrder.acceptsAny _ _ k q any
  rcases List.mem_append.mp mem with isLeaf | isEdge
  · exact term _ isLeaf k q obs
  obtain ⟨⟨step,j⟩,arc,rfl⟩ := List.mem_map.mp isEdge
  exact next step j arc k q obs

private theorem joint_alias_arcs {n : Nat} (rows : List (Clause n))
    (calls : List (Fin n × MonoTy × Fin n)) (i j : Fin n) (sign : Bool)
    (written : Clause.alias i j sign ∈ rows) :
    ∀ e ∈ mixedOutputEdges rows calls j, e ∈ mixedOutputEdges rows calls i := by
  intro e found
  rcases List.mem_append.mp found with field | call
  · obtain ⟨⟨l,k⟩,mem,rfl⟩ := List.mem_map.mp field
    exact List.mem_append_left _ (List.mem_map.mpr ⟨_,alias_contains_outgoing rows i j sign written _ mem,rfl⟩)
  · obtain ⟨⟨owner,arg,target⟩,authored,read⟩ := List.mem_filterMap.mp call
    change (if FiniteLowerGraph.sparseReached (aliases rows) j owner then
      some (Sum.inr arg,target) else none) = some e at read
    by_cases hit : FiniteLowerGraph.sparseReached (aliases rows) j owner = true
    · have eq : (Sum.inr arg,target) = e := Option.some.inj (by simpa [hit] using read)
      subst e
      have first := FiniteLowerGraph.reaches_after_edge (aliases rows) n
        (FiniteLowerGraph.closes_at_slots _) i (i,j) ((aliases_iff rows i j).mpr ⟨sign,written⟩)
        (FiniteLowerGraph.reaches_self _ n i)
      have tail := FiniteLowerGraph.reached_contains_tail _ _ _ first n owner
        (FiniteLowerGraph.sparseReached_eq _ _ _ ▸ hit)
      apply List.mem_append_right
      refine List.mem_filterMap.mpr ⟨(owner,arg,target),authored,?_⟩
      change (if FiniteLowerGraph.sparseReached (aliases rows) i owner then
        some (Sum.inr arg,target) else none) = some (Sum.inr arg,target)
      simp [FiniteLowerGraph.sparseReached_eq,tail]
    · simp [hit] at read

private def JointSource {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) {p : Polarity} (ty : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ (base : Demand) (depth : Nat) (i : Fin n), outputHeight ty < depth →
    (outputTable edge leaf ty)[i.val] = true →
    Accepts CastTable.empty ty (jointOutputCut edge leaf base depth i)
  | .demand => True

private def JointFields {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  match p with
  | .producer => ∀ l t, fieldAt fs l = some t →
    outputHeight t ≤ outputRowHeight fs ∧ JointSource edge leaf t
  | .demand => True

private theorem joint_output_supply {n : Nat} (edge : Fin n → List (OutputArc n))
    (leaf : Fin n → List Demand) (t : MonoTy) (base : Demand) (depth : Nat) (i : Fin n)
    (height : outputHeight t < depth) (passed : (outputTable edge leaf t)[i.val] = true) :
    Accepts CastTable.empty t (jointOutputCut edge leaf base depth i) := by
  apply (show JointSource edge leaf t from ?_) base depth i height passed
  apply Ty.rec (motive_1 := fun _ t => JointSource edge leaf t)
    (motive_2 := fun _ fs => JointFields edge leaf fs) (t := t)
  case param => intro _ impossible; exact nomatch impossible
  case inter => intros; trivial
  case never =>
    intro p
    cases p
    · intro base depth i _ _
      exact Order.never_accepts_all_demands _ _
    · trivial
  case union =>
    intro l r left right base depth i height passed
    simp only [outputHeight] at height
    simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true] at passed
    exact (Order.accepts_union_iff _ _ _ _).mpr
      ⟨left base depth i (by omega) passed.1,right base depth i (by omega) passed.2⟩
  case nil =>
    intro p
    cases p
    · intro l t eq; simp [fieldAt] at eq
    · trivial
  case cons =>
    intro p l t fs one later
    cases p
    · intro f u field
      by_cases same : l = f
      · have eq : t = u := by simpa [fieldAt,same] using field
        subst u
        exact ⟨Nat.le_max_left _ _,one⟩
      · have bound := later f u (by simpa [fieldAt,same] using field)
        exact ⟨Nat.le_trans bound.1 (Nat.le_max_right _ _),bound.2⟩
    · trivial
  case record =>
    intro p fs children
    cases p
    · intro base depth i height passed
      cases depth with
      | zero => omega
      | succ h =>
        simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true] at passed
        refine joint_succ_accepts edge leaf base h i _ ?_ ?_
        · intro d mem
          exact (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp passed.1 _ mem)
        · intro step j mem
          have fit := passed.2 (step,j) mem
          cases step with
          | inr _ => contradiction
          | inl label =>
            change ((lookupTable label (outputFieldTables edge leaf fs)).map
              (fun v => v[j.val])).getD false = true at fit
            rw [lookup_table_exact] at fit
            cases field : fieldAt fs label with
            | none => rw [field] at fit; contradiction
            | some v =>
              rw [field] at fit
              have child := children label v field
              have hsmall : outputHeight v < h := by simp only [outputHeight] at height; omega
              exact (RecordOrder.record_acceptance _ _ _).mpr (fun name ask hit => by
                change fieldAt (.cons label (jointOutputCut edge leaf base h j) .nil) name = some ask at hit
                by_cases same : label = name
                · subst name
                  simp [fieldAt] at hit
                  subst ask
                  exact ⟨v,field,child.2 base h j hsmall fit⟩
                · simp [fieldAt,same] at hit)
    · trivial
  case arrow =>
    intro p dom out _ recur
    cases p
    · intro base depth i height passed
      cases depth with
      | zero => omega
      | succ h =>
        simp only [outputHeight] at height
        simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true,List.all_eq_true] at passed
        refine joint_succ_accepts edge leaf base h i _ ?_ ?_
        · intro d mem
          exact (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp passed.1 _ mem)
        · intro step j mem
          have fit := passed.2 (step,j) mem
          cases step with
          | inl _ => contradiction
          | inr arg =>
            exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr
              ⟨(GroundCheck.accepts_iff _ _).mp ((Bool.and_eq_true _ _).mp fit).1,
                recur base h j (by omega) ((Bool.and_eq_true _ _).mp fit).2⟩
    · trivial
  all_goals
    first | (intro p key; cases p) | (intro p; cases p)
  all_goals try trivial
  all_goals
    intro base depth i height passed
    cases depth with
    | zero => omega
    | succ h =>
      simp only [outputTable,Vector.getElem_ofFn,Bool.and_eq_true] at passed
      refine joint_succ_accepts edge leaf base h i _ (fun d mem =>
        (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp passed.1 _ mem)) ?_
      intro step j mem
      have empty := List.isEmpty_iff.mp passed.2
      rw [empty] at mem
      contradiction

theorem map_call_acceptance (arg : MonoTy) (d e : Demand)
    (map : ∀ t, Accepts CastTable.empty t d → Accepts CastTable.empty t e)
    (t : MonoTy) (before : Accepts CastTable.empty t (.arrow arg d)) :
    Accepts CastTable.empty t (.arrow arg e) := by
  cases ht : t
  all_goals rw [ht] at before
  case param a => exact nomatch a
  case never => exact Order.never_accepts_all_demands _ _
  case union x y =>
    obtain ⟨bx,by'⟩ := (Order.accepts_union_iff _ _ _ _).mp before
    exact (Order.accepts_union_iff _ _ _ _).mpr
      ⟨map_call_acceptance arg d e map x bx,map_call_acceptance arg d e map y by'⟩
  case arrow dom out =>
    have both := (GraphDemandStructure.arrow_acceptance dom out arg d).mp before
    exact (GraphDemandStructure.arrow_acceptance dom out arg e).mpr ⟨both.1,map out both.2⟩
  all_goals
    have bad := before 0 (.call .never .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 d⟩
    simp [Probe.holdsAt,Probe.step] at bad
termination_by sizeOf t
decreasing_by all_goals rw [ht] <;> simp_wf <;> omega

private theorem canonical_joint_supply {n : Nat} (m : DemandRealization)
    (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (calls : List (Fin n × MonoTy × Fin n))
    (pass : (ingress rows).all (fun (i,source) =>
      (outputTable (mixedOutputEdges rows calls) (closedNeeds rows ts) source)[i.val]) = true) :
    ∃ a : Assignment n, Intro.Compatible a ∧ (∀ r ∈ rows, r.Holds a) ∧
      (∀ x ∈ ts, Accepts CastTable.empty (a .producer x.1) x.2) ∧
      (∀ x ∈ calls, HoldsWrittenCall a x) := by
  let edge := mixedOutputEdges rows calls
  let leaf := closedNeeds rows ts
  let depth := clearance (fun (x : Fin n × MonoTy) => outputHeight x.2) (ingress rows)
  let cut := jointOutputCut edge leaf .never
  let bottom := cut depth
  let a : Assignment n := fun p i => match p with
    | .producer => m.producer (bottom i)
    | .demand => m.consumer (bottom i)
  have positive : 0 < depth := by simp [depth,clearance]
  obtain ⟨h,eq⟩ : ∃ h, depth = h+1 :=
    ⟨depth.pred,(Nat.succ_pred_eq_of_pos positive).symm⟩
  have allSeeds (i : Fin n) (t : MonoTy) (used : (i,t) ∈ ingress rows) :
      Accepts CastTable.empty t (bottom i) :=
    joint_output_supply edge leaf t .never depth i
      (below_clearance (fun (x : Fin n × MonoTy) => outputHeight x.2) _ (i,t) used) (List.all_eq_true.mp pass _ used)
  have fromAlias (i j : Fin n) (sign : Bool) (used : Clause.alias i j sign ∈ rows) :
      Accepts CastTable.empty (m.producer (bottom i)) (bottom j) := by
    intro k q observed
    exact realization_self m _ k q
      (joint_site_inclusion edge leaf .never depth i j
        (joint_alias_arcs rows calls i j sign used) (closure_alias_leaf rows ts i j sign used)
        k q observed)
  have follows (i j : Fin n) (step : Nat ⊕ MonoTy) (mem : (step,j) ∈ edge i) :
      Accepts CastTable.empty (m.producer (bottom i)) (extendOutput step (bottom j)) := by
    intro k q observed
    apply realization_self m (bottom i) k q
    change q.holdsAt CastTable.empty k (cut depth i)
    rw [eq]
    apply joint_next edge leaf .never h i j step mem k q
    apply extend_output_mono step (bottom j) (cut h j) ?_ _ _ observed
    intro t probe seen
    change probe.holdsAt CastTable.empty t (cut depth j) at seen
    rw [eq] at seen
    exact joint_no_more_than_bottom edge leaf h j t probe seen
  refine ⟨a,fun i c k q h => (m.mirror (bottom i) c k q).mp h,?_,?_,?_⟩
  · intro r mem
    cases r with
    | edge i label j =>
      apply realization_field m label (bottom j)
      exact follows i j (.inl label) (List.mem_append_left _ (List.mem_map.mpr
        ⟨(label,j),(outgoing_iff rows i j label).mpr ⟨i,FiniteLowerGraph.reaches_self _ n i,mem⟩,rfl⟩))
    | alias i j sign =>
      cases sign
      · exact realization_least m _ _ (fromAlias i j false mem)
      · exact (m.acceptance _ _).mpr (fromAlias i j true mem)
    | lower i t =>
      exact realization_least m _ _ (allSeeds i t ((ingress_iff rows i t).mpr (.inl mem)))
    | signed i t =>
      exact (m.acceptance _ _).mpr (allSeeds i t ((ingress_iff rows i t).mpr (.inr mem)))
  · rintro ⟨i,d⟩ there k q obs
    apply realization_self m (bottom i) k q
    change q.holdsAt CastTable.empty k (cut depth i)
    rw [eq]
    change q.holdsAt CastTable.empty k (jointOutputCut edge leaf .never (h+1) i)
    rw [jointOutputCut,addNeeds_probe]
    exact .inr ⟨d,List.mem_append_left _ ((closed_needs_iff rows ts i d).mpr
      ⟨i,there,FiniteLowerGraph.reaches_self _ n i⟩),obs⟩
  · rintro ⟨i,arg,j⟩ mem
    apply map_call_acceptance arg (bottom j) (m.consumer (bottom j))
      (fun v fits => (m.acceptance v (bottom j)).mpr fits)
    apply follows i j (.inr arg)
    apply List.mem_append_right
    refine List.mem_filterMap.mpr ⟨(i,arg,j),mem,?_⟩
    change (if FiniteLowerGraph.sparseReached (aliases rows) i i then
      some (Sum.inr arg,j) else none) = some (Sum.inr arg,j)
    simp [FiniteLowerGraph.sparseReached_eq,FiniteLowerGraph.reaches_self]

def coversJointBound {n : Nat} (b : Bound (Fin n)) : Bool :=
  (decode b).isSome || (terminal b).isSome || (readCallArc b).isSome

theorem close_written_rename {A B : Type} (f : A → B) {p : Polarity} (t : Ty A p) :
    CloseWrittenType.close (t.subst (fun _ i => .param (f i))) = CloseWrittenType.close t := by
  apply Ty.rec (motive_1 := fun _ t =>
    CloseWrittenType.close (t.subst (fun _ i => .param (f i))) = CloseWrittenType.close t)
    (motive_2 := fun _ rs =>
      CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i))) = CloseWrittenType.closeRows rs)
    (t := t)
  all_goals intros <;> simp_all [CloseWrittenType.close,CloseWrittenType.closeRows,Ty.subst,RecordTy.subst]

private theorem close_rows_rename {A B : Type} (f : A → B) {p : Polarity} (rs : RecordTy A p) :
    CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i))) = CloseWrittenType.closeRows rs := by
  have h := close_written_rename f (.record rs)
  change (CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i)))).map Ty.record =
    (CloseWrittenType.closeRows rs).map Ty.record at h
  cases x : CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i))) <;>
    cases y : CloseWrittenType.closeRows rs <;> simp_all

private theorem decode_isSome_map {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n)) :
    (decode (Apply.mapBound f b)).isSome = (decode b).isSome := by
  cases b with
  | subtype s t =>
    cases s with
    | param i =>
      cases t with
      | record r =>
        cases r with
        | nil => rfl
        | cons k v rest =>
          cases rest with
          | nil => cases v <;> rfl
          | cons k' v' r' => cases v <;> rfl
      | _ => rfl
    | _ =>
      cases t <;> first | rfl | simp_all [Apply.mapBound,Ty.subst,decode,CloseWrittenType.close,close_written_rename,close_rows_rename,Option.isSome_bind,Option.isSome_map]
  | accepts s d =>
    cases s <;> cases d <;> first | rfl | simp_all [Apply.mapBound,Ty.subst,decode,CloseWrittenType.close,close_written_rename,close_rows_rename,Option.isSome_bind,Option.isSome_map]

private theorem terminal_isSome_map {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n))
    (ceiling : ∀ t : Ty (Fin n) .producer,
      ProjectionGraph.SignedPaths.closedCeilingDemand (t.subst (fun _ i => .param (f i))) =
        ProjectionGraph.SignedPaths.closedCeilingDemand t) :
    (terminal (Apply.mapBound f b)).isSome = (terminal b).isSome := by
  cases b with
  | subtype s t =>
    cases s <;> first | rfl | simp_all [Apply.mapBound,Ty.subst,terminal,Option.isSome_map]
  | accepts s d =>
    cases s <;> first | rfl | simp_all [Apply.mapBound,Ty.subst,terminal,close_written_rename,Option.isSome_map]

private theorem call_isSome_map {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n)) :
    (readCallArc (Apply.mapBound f b)).isSome = (readCallArc b).isSome := by
  cases b with
  | subtype => rfl
  | accepts s d =>
    cases s with
    | param i =>
      cases d with
      | arrow a r =>
        cases r with
        | param j =>
          simp only [Apply.mapBound,Ty.subst,readCallArc,close_written_rename]
          have agree (x : Option MonoTy) :
              (x.map (fun d => (f i,d,f j))).isSome = (x.map (fun d => (i,d,j))).isSome := by
            cases x <;> rfl
          exact agree (CloseWrittenType.close a)
        | _ => rfl
      | _ => rfl
    | _ => rfl

private theorem covers_joint_rename_aux {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n))
    (ceiling : ∀ t : Ty (Fin n) .producer,
      ProjectionGraph.SignedPaths.closedCeilingDemand (t.subst (fun _ i => .param (f i))) =
        ProjectionGraph.SignedPaths.closedCeilingDemand t) :
    coversJointBound (Apply.mapBound f b) = coversJointBound b := by
  simp only [coversJointBound,decode_isSome_map,terminal_isSome_map f b ceiling,call_isSome_map]

/-- Renaming slots, including adjoining fresh slots, cannot change whether
an old row is recognized by the canonical graph language. -/
theorem covers_joint_rename {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n)) :
    coversJointBound (Apply.mapBound f b) = coversJointBound b :=
  covers_joint_rename_aux f b (ProjectionGraph.SignedPaths.closed_ceiling_rename f)

theorem covers_named_demand {n : Nat} (i j : Fin n) :
    coversJointBound (.accepts (.param i) (.param j)) = true := by
  rfl

theorem covers_closed_call {n : Nat} (i j : Fin n) (arg : Ty (Fin n) .producer)
    (closed : (CloseWrittenType.close arg).isSome = true) :
    coversJointBound (.accepts (.param i) (.arrow arg (.param j))) = true := by
  cases read : CloseWrittenType.close arg with
  | none => simp [read] at closed
  | some result =>
    change coversJointBound (.accepts (.param i) (.arrow (p := .demand) arg (.param j))) = true
    have seen : CloseWrittenType.close (p := Polarity.demand.flip) arg = some result := read
    simp [coversJointBound,readCallArc,seen]

/-- Decode the same field, alias, terminal and closed-input call rows
used by the necessary scan. For these rows the scan is also sufficient. -/
def canonicalOutputGrammar (s : Scheme) : Bool := s.bounds.all coversJointBound

def checkCanonicalOutputs (s : Scheme) : Option Bool :=
  if canonicalOutputGrammar s then some (groundCallScan s) else none

theorem canonical_output_grammar_decides (s : Scheme) (covers : canonicalOutputGrammar s = true) :
    checkCanonicalOutputs s = some (groundCallScan s) := by
  simp [checkCanonicalOutputs,covers]

theorem check_canonical_outputs_exact (m : DemandRealization) (s : Scheme) (b : Bool)
    (answer : checkCanonicalOutputs s = some b) : b = true ↔ ∃ t, s.Instance t := by
  unfold checkCanonicalOutputs at answer
  split at answer
  · rename_i covers
    have value := Option.some.inj answer
    subst b
    constructor
    · intro yes
      simp only [groundCallScan,Vector.getElem_ofFn] at yes
      obtain ⟨a,compatible,rows,terms,calls⟩ := canonical_joint_supply m
        (s.bounds.filterMap decode) (s.bounds.filterMap terminal) (s.bounds.filterMap readCallArc) yes
      refine ⟨s.body.subst a,a,compatible,?_,rfl⟩
      intro b mem
      have known := List.all_eq_true.mp covers b mem
      have modeled : Apply.Holds a b := by
        cases parsed : decode b with
        | some r => exact (decode_exact b r parsed a).mpr (rows r (List.mem_filterMap.mpr ⟨b,mem,parsed⟩))
        | none =>
          cases found : terminal b with
          | some pair =>
            exact (terminal_exact b pair.1 pair.2 found a).mpr
              (terms pair (List.mem_filterMap.mpr ⟨b,mem,found⟩))
          | none =>
            cases called : readCallArc b with
            | none => simp [coversJointBound,parsed,found,called] at known
            | some triple =>
              exact (read_call_exact b _ _ _ called a).mpr
                (calls triple (List.mem_filterMap.mpr ⟨b,mem,called⟩))
      cases b <;> exact modeled
    · intro model
      by_cases yes : groundCallScan s = true
      · exact yes
      · exact False.elim (ground_call_scan_refutes s (Bool.eq_false_iff.mpr yes) model)
  · contradiction

#print axioms check_canonical_outputs_exact

/-- The mixed record language consists of the same rows the previous
checked proposal could read. This check has no proposal fallback: the
closed-producer scan is a complete decision whenever each row is read. -/
def checkCanonicalMixed (s : Scheme) : Option Bool :=
  if coversEveryBound s then
    let rows := s.bounds.filterMap decode
    let terms := s.bounds.filterMap terminal
    some (mixedScan rows terms (terminalCutoff (ingress rows)))
  else none

theorem check_canonical_mixed_exact (m : DemandRealization) (s : Scheme) (b : Bool)
    (answer : checkCanonicalMixed s = some b) : b = true ↔ ∃ t, s.Instance t := by
  unfold checkCanonicalMixed at answer
  split at answer
  · rename_i covers
    have value := Option.some.inj answer
    subst b
    constructor
    · intro yes
      obtain ⟨a,compatible,rows,terminalRows⟩ :=
        canonical_mixed_supply m (s.bounds.filterMap decode) (s.bounds.filterMap terminal) yes
      refine ⟨s.body.subst a,a,compatible,?_,rfl⟩
      intro b mem
      have read := List.all_eq_true.mp covers b mem
      have modeled : Apply.Holds a b := by
        cases parsed : decode b with
        | some row => exact (decode_exact b row parsed a).mpr (rows row (List.mem_filterMap.mpr ⟨b,mem,parsed⟩))
        | none =>
          cases found : terminal b with
          | none => simp [parsed,found] at read
          | some pair =>
            exact (terminal_exact b pair.1 pair.2 found a).mpr
              (terminalRows pair (List.mem_filterMap.mpr ⟨b,mem,found⟩))
      cases b <;> exact modeled
    · intro model
      by_cases yes : mixedScan (s.bounds.filterMap decode) (s.bounds.filterMap terminal)
          (terminalCutoff (ingress (s.bounds.filterMap decode))) = true
      · exact yes
      · exact False.elim (mixed_rejects s _ (Bool.eq_false_iff.mpr yes) model)
  · contradiction

#print axioms check_canonical_mixed_exact

/-- The new common decision treats every formerly readable record
packet as a particular case, with the same definite verdict. -/
theorem canonical_outputs_extend_mixed (m : DemandRealization) (s : Scheme) (b : Bool)
    (prior : checkCanonicalMixed s = some b) : checkCanonicalOutputs s = some b := by
  have covered : coversEveryBound s = true := by
    unfold checkCanonicalMixed at prior
    split at prior
    · assumption
    · contradiction
  have full : canonicalOutputGrammar s = true := by
    rw [canonicalOutputGrammar,List.all_eq_true]
    intro bound mem
    have read := List.all_eq_true.mp covered bound mem
    change ((decode bound).isSome || (terminal bound).isSome) = true at read
    simp [coversJointBound,read]
  have got := canonical_output_grammar_decides s full
  have agrees := (check_canonical_outputs_exact m s _ got).trans
    ((check_canonical_mixed_exact m s b prior).symm)
  rw [got,Bool.eq_iff_iff.mpr agrees]

#print axioms canonical_outputs_extend_mixed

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

/-- The original asserted argument syntax, without repacking the named slots
or weakening comparisons at negative positions. -/
structure CallArgument (n : Nat) where
  written : Ty (Fin n) .producer

private def CallArgument.value {n : Nat} (a : Assignment n) (arg : CallArgument n) : MonoTy :=
  arg.written.subst a

private theorem CallArgument.subst_written {n : Nat} (a : Assignment n) (arg : CallArgument n) :
    arg.written.subst a = arg.value a := rfl

def CallArgument.isOpen {n : Nat} (arg : CallArgument n) : Bool :=
  (CloseWrittenType.close arg.written).isNone

def CallArgument.hasOpenArrow {n : Nat} (arg : CallArgument n) : Bool :=
  match arg.written with
  | .arrow _ _ => arg.isOpen
  | _ => false

section

set_option linter.unusedSimpArgs false

/-- One closed side is an invariant, independent of the polarity. -/
inductive ArgCheck (n : Nat) where
  | ground (source : MonoTy) (need : Demand)
  | upper (i : Fin n) (need : Demand)
  | lower (i : Fin n) (source : MonoTy)

abbrev ComparisonPlan (n : Nat) := Option (List (ArgCheck n))

private def andPlan {n : Nat} (l r : ComparisonPlan n) : ComparisonPlan n := do
  let l ← l
  let r ← r
  return l ++ r

open SharedRecordCertificate (readField read_walks_with_subst)

mutual
private def comparePos {n : Nat} : Nat → Ty (Fin n) .producer → Demand → ComparisonPlan n
  | 0, _, _ => none
  | _+1, .never, _ => some []
  | _+1, .param i, need => some [.upper i need]
  | k+1, .union l r, d => andPlan (comparePos k l d) (comparePos k r d)
  | _+1, _, .any => some []
  | k+1, v, .inter l r => andPlan (comparePos k v l) (comparePos k v r)
  | k+1, .arrow need value, .arrow domain codomain =>
    andPlan (compareNeg k domain need) (comparePos k value codomain)
  | k+1, .record available, .record needed => comparePosFields k available needed []
  | _+1, .arrow .., _ => none
  | _+1, .record _, _ => none
  | _+1, v, d => (CloseWrittenType.close v).map (fun c => [.ground c d])
termination_by structural cap => cap

private def compareNeg {n : Nat} : Nat → MonoTy → Ty (Fin n) .demand → ComparisonPlan n
  | 0, _, _ => none
  | _+1, value, .param i => some [.lower i value]
  | _+1, _, .any => some []
  | k+1, v, .inter l r => andPlan (compareNeg k v l) (compareNeg k v r)
  | _+1, .never, _ => some []
  | k+1, .union l r, d => andPlan (compareNeg k l d) (compareNeg k r d)
  | k+1, .arrow need value, .arrow domain codomain =>
    andPlan (comparePos k domain need) (compareNeg k value codomain)
  | k+1, .record available, .record needed => compareNegFields k available needed []
  | _+1, _, .arrow .. => none
  | _+1, _, .record _ => none
  | _+1, v, d => (CloseWrittenType.close d).map (fun c => [.ground v c])
termination_by structural cap => cap

private def comparePosFields {n : Nat} :
    Nat → RecordTy (Fin n) .producer → RecordTy Empty .demand → List Nat → ComparisonPlan n
  | 0, _, _, _ => none
  | _+1, _, .nil, _ => some []
  | k+1, fs, .cons l d ds, seen =>
    if l ∈ seen then comparePosFields k fs ds seen
    else
      match readField fs l with
      | none => none
      | some v => andPlan (comparePos k v d) (comparePosFields k fs ds (l::seen))
termination_by structural cap => cap

private def compareNegFields {n : Nat} :
    Nat → RecordTy Empty .producer → RecordTy (Fin n) .demand → List Nat → ComparisonPlan n
  | 0, _, _, _ => none
  | _+1, _, .nil, _ => some []
  | k+1, fs, .cons l d ds, seen =>
    if l ∈ seen then compareNegFields k fs ds seen
    else
      match readField fs l with
      | none => none
      | some v => andPlan (compareNeg k v d) (compareNegFields k fs ds (l::seen))
termination_by structural cap => cap
end

def generalCompile {n : Nat} (s : Ty (Fin n) .producer) (d : Demand) : ComparisonPlan n :=
  comparePos (GroundCheck.nodeCount s + GroundCheck.nodeCount d + 1) s d


def generalCompileDemand {n : Nat} (s : MonoTy) (d : Ty (Fin n) .demand) : ComparisonPlan n :=
  compareNeg (GroundCheck.nodeCount s + GroundCheck.nodeCount d + 1) s d

def ArgCheck.Holds {n : Nat} (a : Lexical.Assignment n) : ArgCheck n → Prop
  | .ground x d => Accepts CastTable.empty x d
  | .upper i d => Accepts CastTable.empty (a .producer i) d
  | .lower i x => Accepts CastTable.empty x (a .demand i)

def PlanOK {n : Nat} (a : Lexical.Assignment n) (p : ComparisonPlan n) : Prop :=
  ∃ xs, p = some xs ∧ ∀ c ∈ xs, c.Holds a

private theorem empty_plan {n : Nat} (a : Lexical.Assignment n) : PlanOK a (some []) := by
  exact ⟨[],rfl,fun _ no => False.elim (List.not_mem_nil no)⟩

private theorem single_plan {n : Nat} (a : Lexical.Assignment n) (c : ArgCheck n) :
    PlanOK a (some [c]) ↔ c.Holds a := by
  simp [PlanOK]

private theorem plan_append {n : Nat} (a : Lexical.Assignment n) (l r : ComparisonPlan n) :
    PlanOK a (andPlan l r) ↔ PlanOK a l ∧ PlanOK a r := by
  cases l <;> cases r <;> simp [PlanOK,andPlan]
  constructor
  · intro chosen
    exact ⟨fun x mem => chosen x (.inl mem),fun x mem => chosen x (.inr mem)⟩
  · rintro ⟨u,v⟩ x (here | later)
    · exact u x here
    · exact v x later

private def RowOK {α β : Type} (src : RecordTy α .producer) (target : RecordTy β .demand)
    (value : Ty α .producer → MonoTy) (need : Ty β .demand → Demand) (seen : List Nat) : Prop :=
  ∀ l d, readField target l = some d → l ∉ seen →
    ∃ v, readField src l = some v ∧ Accepts CastTable.empty (value v) (need d)

theorem readField_closed {p : Polarity} (fields : RecordTy Empty p) (label : Nat) :
    readField fields label = CastExtension.fieldAt fields label := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => readField fs label = CastExtension.fieldAt fs label)
    (t := fields)
  case nil => intros; rfl
  case cons =>
    intro p l ty tail _ ih
    by_cases eq : l = label
    · simp [readField,CastExtension.fieldAt,eq]
    · simp [readField,CastExtension.fieldAt,eq,ih]
  all_goals intros; trivial

private theorem rows_pos_exact {n : Nat} (a : Lexical.Assignment n)
    (src : RecordTy (Fin n) .producer) (ds : RecordTy Empty .demand) :
    RowOK src ds (Ty.subst a) id [] ↔
      Accepts CastTable.empty (.record (src.subst a)) (.record ds) := by
  rw [RecordOrder.record_acceptance]
  simp only [RowOK,readField_closed,List.not_mem_nil,not_false_eq_true,true_implies,id_eq]
  constructor
  · intro each l d h
    obtain ⟨v,read,ok⟩ := each l d h
    exact ⟨v.subst a,by simp [read_walks_with_subst,read],ok⟩
  · intro all l d h
    obtain ⟨v,read,ok⟩ := all l d h
    cases got : readField src l with
    | none => simp [read_walks_with_subst,got] at read
    | some w =>
      have same : w.subst a = v := by simpa [read_walks_with_subst,got] using read
      exact ⟨w,rfl,same ▸ ok⟩

private theorem rows_neg_exact {n : Nat} (a : Lexical.Assignment n)
    (src : RecordTy Empty .producer) (ds : RecordTy (Fin n) .demand) :
    RowOK src ds id (Ty.subst a) [] ↔
      Accepts CastTable.empty (.record src) (.record (ds.subst a)) := by
  rw [RecordOrder.record_acceptance]
  simp only [RowOK,readField_closed,List.not_mem_nil,not_false_eq_true,true_implies,id_eq]
  constructor
  · intro each l d h
    cases got : readField ds l with
    | none => simp [read_walks_with_subst,got] at h
    | some w =>
      have same : w.subst a = d := by simpa [read_walks_with_subst,got] using h
      rw [← same]
      exact each l w got
  · intro all l d h
    exact all l (d.subst a) (by simp [read_walks_with_subst,h])

private theorem row_step {α β : Type} (fs : RecordTy α .producer)
    (ds : RecordTy β .demand) (value : Ty α .producer → MonoTy) (need : Ty β .demand → Demand)
    (l : Nat) (d : Ty β .demand) (seen : List Nat) :
    RowOK fs (.cons l d ds) value need seen ↔
      (l ∉ seen → ∃ v, readField fs l = some v ∧ Accepts CastTable.empty (value v) (need d)) ∧
        RowOK fs ds value need (l::seen) := by
  constructor
  · intro each
    refine ⟨fun h => each l d (by simp [readField]) h,?_⟩
    intro k q hit fresh
    have diff : l ≠ k := fun eq => fresh (eq ▸ List.mem_cons_self)
    exact each k q (by simpa [readField,diff] using hit)
      (fun old => fresh (List.mem_cons_of_mem _ old))
  · rintro ⟨head,tail⟩ k q hit fresh
    by_cases same : l = k
    · subst k
      have eq : d = q := by simpa [readField] using hit
      subst q
      exact head fresh
    · exact tail k q (by simpa [readField,same] using hit)
        (by simp [Ne.symm same,fresh])

private theorem skip_seen {α β : Type} (fs : RecordTy α .producer)
    (ds : RecordTy β .demand) (v : Ty α .producer → MonoTy) (d : Ty β .demand → Demand)
    (l : Nat) (seen : List Nat) (already : l ∈ seen) :
    RowOK fs ds v d seen ↔ RowOK fs ds v d (l::seen) := by
  constructor
  · intro h k q hit fresh
    exact h k q hit (fun mem => fresh (List.mem_cons_of_mem _ mem))
  · intro h k q hit fresh
    apply h k q hit
    simp only [List.mem_cons, not_or]
    exact ⟨fun eq => fresh (eq ▸ already),fresh⟩

private theorem lookup_count {α : Type} {p : Polarity} (fs : RecordTy α p)
    (key : Nat) (v : Ty α p) (h : readField fs key = some v) :
    GroundCheck.nodeCount v < GroundCheck.fieldCount fs := by
  revert key v h
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => ∀ key v, readField fs key = some v →
      GroundCheck.nodeCount v < GroundCheck.fieldCount fs) (t := fs)
  case nil => intro p key v h; simp [readField] at h
  case cons =>
    intro p label field tail _ ih key v h
    by_cases eq : label = key
    · have same : field = v := by simpa [readField,eq] using h
      subst v
      simp only [GroundCheck.fieldCount]
      omega
    · have next := ih key v (by simpa [readField,eq] using h)
      simp only [GroundCheck.fieldCount]
      omega
  all_goals intros; trivial

private theorem no_plan {n : Nat} (a : Lexical.Assignment n) : ¬ PlanOK a none := by
  simp [PlanOK]

private theorem no_compilation {n : Nat} (a : Lexical.Assignment n) (s : MonoTy) (d : Demand)
    (impossible : ¬ Accepts CastTable.empty s d) :
    PlanOK a none ↔ Accepts CastTable.empty s d :=
  ⟨fun h => False.elim (no_plan a h),fun h => False.elim (impossible h)⟩

mutual
  private theorem positive_exact {n : Nat} (a : Lexical.Assignment n) (fuel : Nat)
      (s : Ty (Fin n) .producer) (d : Demand)
      (large : GroundCheck.nodeCount s + GroundCheck.nodeCount d < fuel) :
      PlanOK a (comparePos fuel s d) ↔ Accepts CastTable.empty (s.subst a) d := by
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases s with
      | param i => rw [comparePos,single_plan]; rfl
      | never =>
        rw [comparePos]
        exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => empty_plan a⟩
      | union l r =>
        simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
        rw [comparePos,plan_append,positive_exact a fuel l d (by omega),
          positive_exact a fuel r d (by omega)]
        exact (Order.accepts_union_iff _ _ _ _).symm
      | arrow dom result =>
        change Ty (Fin n) .demand at dom
        cases d with
        | param z => exact nomatch z
        | any =>
          simp only [comparePos] <;> try (intros; contradiction)
          exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => empty_plan a⟩
        | inter l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [comparePos,plan_append,positive_exact a fuel (.arrow dom result) l (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega),
            positive_exact a fuel (.arrow dom result) r (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega)] <;> try (intros; contradiction)
          exact (Order.accepts_inter_iff _ _ _ _).symm
        | arrow input output =>
          change MonoTy at input
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          change PlanOK a (andPlan (compareNeg fuel input dom) (comparePos fuel result output)) ↔ _
          rw [plan_append,negative_exact a fuel input dom (by omega),
            positive_exact a fuel result output (by omega)]
          exact (GraphDemandStructure.arrow_acceptance _ _ _ _).symm
        | int => exact no_compilation a _ _ (fun h => h 0 .int (Or.inl rfl))
        | bool => exact no_compilation a _ _ (fun h => h 0 .bool (Or.inl rfl))
        | unit => exact no_compilation a _ _ (fun h => h 0 .unit (Or.inl rfl))
        | never => exact no_compilation a _ _ (fun h => h 0 .int True.intro)
        | nominal f => exact no_compilation a _ _ (fun h => h 0 (.nominal f) (Or.inl rfl))
        | record fs => exact no_compilation a _ _ (fun h => h 0 .records True.intro)
      | record source =>
        cases d with
        | param z => exact nomatch z
        | any =>
          simp only [comparePos] <;> try (intros; contradiction)
          exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => empty_plan a⟩
        | inter l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [comparePos,plan_append,
            positive_exact a fuel (.record source) l (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega),
            positive_exact a fuel (.record source) r (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega)] <;> try (intros; contradiction)
          exact (Order.accepts_inter_iff _ _ _ _).symm
        | record ds =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [comparePos,positive_fields_exact a fuel source ds [] (by omega)]
          exact rows_pos_exact a source ds
        | int => exact no_compilation a _ _ (fun h => h 0 .int (Or.inl rfl))
        | bool => exact no_compilation a _ _ (fun h => h 0 .bool (Or.inl rfl))
        | unit => exact no_compilation a _ _ (fun h => h 0 .unit (Or.inl rfl))
        | never => exact no_compilation a _ _ (fun h => h 0 .int True.intro)
        | nominal f => exact no_compilation a _ _ (fun h => h 0 (.nominal f) (Or.inl rfl))
        | arrow input output =>
          exact no_compilation a _ _ (fun h =>
            h 0 (.call .never .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 output⟩)
      | int | bool | unit | nominal | any =>
        cases d with
        | param z => exact nomatch z
        | any =>
          simp only [comparePos] <;> try (intros; contradiction)
          exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => empty_plan a⟩
        | inter l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          simp only [comparePos,plan_append]
          have left (x : Ty (Fin n) .producer) (w : GroundCheck.nodeCount x = 1) :=
            positive_exact a fuel x l (by omega)
          have right (x : Ty (Fin n) .producer) (w : GroundCheck.nodeCount x = 1) :=
            positive_exact a fuel x r (by omega)
          rw [left _ rfl,right _ rfl]
          exact (Order.accepts_inter_iff _ _ _ _).symm
        | _ =>
          simp only [comparePos,CloseWrittenType.close,Option.map_some,single_plan,
            ArgCheck.Holds,Ty.subst]
  termination_by fuel

  private theorem negative_exact {n : Nat} (a : Lexical.Assignment n) (fuel : Nat)
      (s : MonoTy) (d : Ty (Fin n) .demand)
      (large : GroundCheck.nodeCount s + GroundCheck.nodeCount d < fuel) :
      PlanOK a (compareNeg fuel s d) ↔ Accepts CastTable.empty s (d.subst a) := by
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases d with
      | param i => rw [compareNeg,single_plan]; rfl
      | any =>
        rw [compareNeg]
        exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => empty_plan a⟩
      | inter l r =>
        simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
        rw [compareNeg,plan_append,negative_exact a fuel s l (by omega),
          negative_exact a fuel s r (by omega)]
        exact (Order.accepts_inter_iff _ _ _ _).symm
      | arrow dom result =>
        change Ty (Fin n) .producer at dom
        cases s with
        | param z => exact nomatch z
        | never =>
          simp only [compareNeg] <;> try (intros; contradiction)
          exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => empty_plan a⟩
        | union l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [compareNeg,plan_append,
            negative_exact a fuel l (.arrow dom result) (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega),
            negative_exact a fuel r (.arrow dom result) (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega)] <;> try (intros; contradiction)
          exact (Order.accepts_union_iff _ _ _ _).symm
        | arrow input output =>
          change Demand at input
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          change PlanOK a (andPlan (comparePos fuel dom input) (compareNeg fuel output result)) ↔ _
          rw [plan_append,positive_exact a fuel dom input (by omega),
            negative_exact a fuel output result (by omega)]
          exact (GraphDemandStructure.arrow_acceptance _ _ _ _).symm
        | int | bool | unit | nominal | record | any =>
          exact no_compilation a _ _ (fun h =>
            h 0 (.call .never .trivial) ⟨True.intro,CastExtension.triv CastTable.empty 0 (result.subst a)⟩)
      | record target =>
        cases s with
        | param z => exact nomatch z
        | never =>
          simp only [compareNeg] <;> try (intros; contradiction)
          exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => empty_plan a⟩
        | union l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [compareNeg,plan_append,
            negative_exact a fuel l (.record target) (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega),
            negative_exact a fuel r (.record target) (by simp only [GroundCheck.nodeCount,Polarity.flip]; omega)] <;> try (intros; contradiction)
          exact (Order.accepts_union_iff _ _ _ _).symm
        | record fs =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          rw [compareNeg,negative_fields_exact a fuel fs target [] (by omega)]
          exact rows_neg_exact a fs target
        | int | bool | unit | nominal | arrow | any =>
          exact no_compilation a _ _ (fun h => h 0 .records True.intro)
      | int | bool | unit | nominal | never =>
        cases s with
        | param z => exact nomatch z
        | never =>
          simp only [compareNeg] <;> try (intros; contradiction)
          exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => empty_plan a⟩
        | union l r =>
          simp only [GroundCheck.nodeCount,Polarity.flip] at large ⊢
          simp only [compareNeg,plan_append]
          have left (x : Ty (Fin n) .demand) (w : GroundCheck.nodeCount x = 1) :=
            negative_exact a fuel l x (by omega)
          have right (x : Ty (Fin n) .demand) (w : GroundCheck.nodeCount x = 1) :=
            negative_exact a fuel r x (by omega)
          rw [left _ rfl,right _ rfl]
          exact (Order.accepts_union_iff _ _ _ _).symm
        | _ =>
          simp only [compareNeg,CloseWrittenType.close,Option.map_some,single_plan,
            ArgCheck.Holds,Ty.subst]
  termination_by fuel

  private theorem positive_fields_exact {n : Nat} (a : Lexical.Assignment n) (fuel : Nat)
      (src : RecordTy (Fin n) .producer) (ds : RecordTy Empty .demand) (seen : List Nat)
      (large : GroundCheck.fieldCount src + GroundCheck.fieldCount ds < fuel) :
      PlanOK a (comparePosFields fuel src ds seen) ↔ RowOK src ds (Ty.subst a) id seen := by
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases ds with
      | nil => simp [comparePosFields,RowOK,readField,PlanOK]
      | cons l d ds =>
        simp only [GroundCheck.fieldCount] at large
        rw [comparePosFields,row_step]
        by_cases old : l ∈ seen
        · rw [ite_eq_left old,positive_fields_exact a fuel src ds seen (by omega),
            skip_seen src ds (Ty.subst a) id l seen old]
          simp [old]
        · rw [ite_eq_right old]
          cases h : readField src l with
          | none => simp [h,old,PlanOK]
          | some t =>
            have smaller := lookup_count src l t h
            rw [plan_append,positive_exact a fuel t d (by omega),
              positive_fields_exact a fuel src ds (l::seen) (by omega)]
            simp [h,old]
  termination_by fuel

  private theorem negative_fields_exact {n : Nat} (a : Lexical.Assignment n) (fuel : Nat)
      (src : RecordTy Empty .producer) (ds : RecordTy (Fin n) .demand) (seen : List Nat)
      (large : GroundCheck.fieldCount src + GroundCheck.fieldCount ds < fuel) :
      PlanOK a (compareNegFields fuel src ds seen) ↔ RowOK src ds id (Ty.subst a) seen := by
    cases fuel with
    | zero => omega
    | succ fuel =>
      cases ds with
      | nil => simp [compareNegFields,RowOK,readField,PlanOK]
      | cons l d ds =>
        simp only [GroundCheck.fieldCount] at large
        rw [compareNegFields,row_step]
        by_cases old : l ∈ seen
        · rw [ite_eq_left old,negative_fields_exact a fuel src ds seen (by omega),
            skip_seen src ds id (Ty.subst a) l seen old]
          simp [old]
        · rw [ite_eq_right old]
          cases h : readField src l with
          | none => simp [h,old,PlanOK]
          | some t =>
            have smaller := lookup_count src l t h
            rw [plan_append,negative_exact a fuel t d (by omega),
              negative_fields_exact a fuel src ds (l::seen) (by omega)]
            simp [h,old]
  termination_by fuel
end

theorem general_compile_exact {n : Nat} (a : Lexical.Assignment n)
    (s : Ty (Fin n) .producer) (d : Demand) :
    PlanOK a (generalCompile s d) ↔ Accepts CastTable.empty (s.subst a) d :=
  positive_exact a _ _ _ (Nat.lt_succ_self _)

theorem general_compile_demand_exact {n : Nat} (a : Lexical.Assignment n)
    (s : MonoTy) (d : Ty (Fin n) .demand) :
    PlanOK a (generalCompileDemand s d) ↔ Accepts CastTable.empty s (d.subst a) :=
  negative_exact a _ _ _ (Nat.lt_succ_self _)

#print axioms general_compile_demand_exact

#print axioms general_compile_exact
mutual
def sourceSubterms : {p : Polarity} → Ty Empty p → List MonoTy
  | .producer, t@(.arrow d r) => t :: (sourceSubterms d ++ sourceSubterms r)
  | .producer, t@(.union l r) => t :: (sourceSubterms l ++ sourceSubterms r)
  | .producer, t@(.record fields) => t :: fieldSubterms fields
  | .producer, t => [t]
  | .demand, .arrow d r => sourceSubterms d ++ sourceSubterms r
  | .demand, .record fields => fieldSubterms fields
  | .demand, .inter l r => sourceSubterms l ++ sourceSubterms r
  | .demand, _ => []
termination_by structural _ t => t

def fieldSubterms : {p : Polarity} → RecordTy Empty p → List MonoTy
  | _, .nil => []
  | _, .cons _ x rest => sourceSubterms x ++ fieldSubterms rest
termination_by structural _ row => row
end

theorem subterm_self (t : MonoTy) : t ∈ sourceSubterms t := by
  cases t <;> simp [sourceSubterms]

theorem adopt_field {p : Polarity} (fs : RecordTy Empty p) (label : Nat)
    (out : Ty Empty p) (h : readField fs label = some out) :
    sourceSubterms out ⊆ fieldSubterms fs := by
  revert label out h
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs =>
      ∀ label, ∀ out : Ty Empty p, readField fs label = some out → sourceSubterms out ⊆ fieldSubterms fs)
    (t := fs)
  case nil => intro p label out h; simp [readField] at h
  case cons =>
    intro p l t tail _ ih label out h
    by_cases e : l = label
    · have eq : t = out := by simpa [readField,e] using h
      subst out
      exact fun _ ok => List.mem_append_left _ ok
    · have there := ih label out (by simpa [readField,e] using h)
      exact fun _ ok => List.mem_append_right _ (there ok)
  all_goals intros; trivial

theorem subterms_transitive {p : Polarity} (x : Ty Empty p) :
    ∀ y ∈ sourceSubterms x, sourceSubterms y ⊆ sourceSubterms x := by
  apply Ty.rec (motive_1 := fun _ t => ∀ y ∈ sourceSubterms t, sourceSubterms y ⊆ sourceSubterms t)
    (motive_2 := fun _ fs => ∀ y ∈ fieldSubterms fs, sourceSubterms y ⊆ fieldSubterms fs) (t := x)
  case param => intro p i; exact nomatch i
  case arrow =>
    intro p d r hd hr y sees
    cases p
    · rcases List.mem_cons.mp sees with rfl | sub
      · exact fun _ yes => yes
      · rcases List.mem_append.mp sub with left | right
        · exact fun _ atY => List.mem_cons_of_mem _ (List.mem_append_left _ (hd y left atY))
        · exact fun _ atY => List.mem_cons_of_mem _ (List.mem_append_right _ (hr y right atY))
    · rcases List.mem_append.mp sees with left | right
      · exact fun _ atY => List.mem_append_left _ (hd y left atY)
      · exact fun _ atY => List.mem_append_right _ (hr y right atY)
  case union =>
    intro l r hl hr y sees
    rcases List.mem_cons.mp sees with rfl | sub
    · exact fun _ yes => yes
    · rcases List.mem_append.mp sub with left | right
      · exact fun _ atY => List.mem_cons_of_mem _ (List.mem_append_left _ (hl y left atY))
      · exact fun _ atY => List.mem_cons_of_mem _ (List.mem_append_right _ (hr y right atY))
  case record =>
    intro p fs hf y sees
    cases p
    · rcases List.mem_cons.mp sees with rfl | sub
      · exact fun _ yes => yes
      · exact fun _ yes => List.mem_cons_of_mem _ (hf y sub yes)
    · exact hf y sees
  case inter =>
    intro l r hl hr y sees
    rcases List.mem_append.mp sees with left | right
    · exact fun _ atY => List.mem_append_left _ (hl y left atY)
    · exact fun _ atY => List.mem_append_right _ (hr y right atY)
  case nil => intro p y h; exact False.elim (List.not_mem_nil h)
  case cons =>
    intro p l x rest hx hr y sees
    rcases List.mem_append.mp sees with left | right
    · exact fun _ atY => List.mem_append_left _ (hx y left atY)
    · exact fun _ atY => List.mem_append_right _ (hr y right atY)
  case nominal | int | bool | unit | any | never =>
    intro p
    cases p <;> simp [sourceSubterms]

def LowerOK {n : Nat} (p : ComparisonPlan n) (allowed : List MonoTy) : Prop :=
  ∀ i t, ArgCheck.lower i t ∈ p.getD [] → t ∈ allowed

private theorem lower_mono {n : Nat} (p : ComparisonPlan n) (small big : List MonoTy)
    (source : LowerOK p small) (within : small ⊆ big) : LowerOK p big :=
  fun i t h => within (source i t h)

private theorem lower_join {n : Nat} (p q : ComparisonPlan n) (allowed : List MonoTy)
    (l : LowerOK p allowed) (r : LowerOK q allowed) : LowerOK (andPlan p q) allowed := by
  cases p <;> cases q <;> simp [LowerOK,andPlan] at *
  intro i t h
  exact h.elim (l i t) (r i t)

private theorem lower_ground_left {n : Nat} (c : Option MonoTy) (d : Demand) (allowed : List MonoTy) :
    LowerOK (c.map (fun x => [ArgCheck.ground (n:=n) x d])) allowed := by
  cases c <;> simp [LowerOK]

private theorem lower_ground_right {n : Nat} (v : MonoTy) (c : Option Demand) (allowed : List MonoTy) :
    LowerOK (c.map (fun x => [ArgCheck.ground (n:=n) v x])) allowed := by
  cases c <;> simp [LowerOK]

private theorem allow_left {n : Nat} {p : ComparisonPlan n} {l r : List MonoTy} (h : LowerOK p l) :
    LowerOK p (l++r) := lower_mono _ _ _ h (fun _ yes => List.mem_append_left _ yes)

private theorem allow_right {n : Nat} {p : ComparisonPlan n} {l r : List MonoTy} (h : LowerOK p r) :
    LowerOK p (l++r) := lower_mono _ _ _ h (fun _ yes => List.mem_append_right _ yes)

private theorem allow_cons {n : Nat} {p : ComparisonPlan n} {r : List MonoTy} (t : MonoTy) (h : LowerOK p r) :
    LowerOK p (t::r) := lower_mono _ _ _ h (fun _ yes => List.mem_cons_of_mem _ yes)

mutual
  private theorem positive_uses {n : Nat} (fuel : Nat) (s : Ty (Fin n) .producer) (d : Demand) :
      LowerOK (comparePos fuel s d) (sourceSubterms d) := by
    cases fuel with
    | zero => simp [comparePos,LowerOK]
    | succ fuel =>
      cases s with
      | param | never => simp [comparePos,LowerOK]
      | union l r =>
        exact lower_join _ _ _ (positive_uses fuel l d) (positive_uses fuel r d)
      | arrow input out =>
        cases d with
        | param z => exact nomatch z
        | inter l r =>
          change LowerOK (andPlan (comparePos fuel (.arrow input out) l)
            (comparePos fuel (.arrow input out) r)) _
          exact lower_join _ _ _ (allow_left (positive_uses fuel (.arrow input out) l))
            (allow_right (positive_uses fuel (.arrow input out) r))
        | arrow arg expected =>
          change LowerOK (andPlan (compareNeg fuel arg input) (comparePos fuel out expected)) _
          exact lower_join _ _ _ (allow_left (negative_uses fuel arg input))
            (allow_right (positive_uses fuel out expected))
        | _ => simp [comparePos,LowerOK]
      | record fs =>
        cases d with
        | param z => exact nomatch z
        | inter l r =>
          change LowerOK (andPlan (comparePos fuel (.record fs) l)
            (comparePos fuel (.record fs) r)) _
          exact lower_join _ _ _ (allow_left (positive_uses fuel (.record fs) l))
            (allow_right (positive_uses fuel (.record fs) r))
        | record ds => exact positive_fields_uses fuel fs ds []
        | _ => simp [comparePos,LowerOK]
      | int | bool | unit | nominal | any =>
        cases d with
        | param z => exact nomatch z
        | inter l r =>
          simp only [comparePos]
          apply lower_join
          · exact allow_left (positive_uses fuel _ l)
          · exact allow_right (positive_uses fuel _ r)
        | _ => simp [comparePos,LowerOK,CloseWrittenType.close]
  termination_by fuel

  private theorem negative_uses {n : Nat} (fuel : Nat) (s : MonoTy) (d : Ty (Fin n) .demand) :
      LowerOK (compareNeg fuel s d) (sourceSubterms s) := by
    cases fuel with
    | zero => simp [compareNeg,LowerOK]
    | succ fuel =>
      cases d with
      | param i =>
        intro j t h
        have e : ArgCheck.lower j t = .lower i s := List.mem_singleton.mp h
        cases e
        exact subterm_self s
      | any => simp [compareNeg,LowerOK]
      | inter l r => exact lower_join _ _ _ (negative_uses fuel s l) (negative_uses fuel s r)
      | arrow input out =>
        cases s with
        | param z => exact nomatch z
        | union l r =>
          change LowerOK (andPlan (compareNeg fuel l (.arrow input out))
            (compareNeg fuel r (.arrow input out))) _
          exact lower_join _ _ _ (allow_cons _ (allow_left (negative_uses fuel l (.arrow input out))))
            (allow_cons _ (allow_right (negative_uses fuel r (.arrow input out))))
        | arrow arg expected =>
          change LowerOK (andPlan (comparePos fuel input arg) (compareNeg fuel expected out)) _
          exact lower_join _ _ _ (allow_cons _ (allow_left (positive_uses fuel input arg)))
            (allow_cons _ (allow_right (negative_uses fuel expected out)))
        | _ => simp [compareNeg,LowerOK]
      | record ds =>
        cases s with
        | param z => exact nomatch z
        | union l r =>
          change LowerOK (andPlan (compareNeg fuel l (.record ds))
            (compareNeg fuel r (.record ds))) _
          exact lower_join _ _ _ (allow_cons _ (allow_left (negative_uses fuel l (.record ds))))
            (allow_cons _ (allow_right (negative_uses fuel r (.record ds))))
        | record fs => exact allow_cons _ (negative_fields_uses fuel fs ds [])
        | _ => simp [compareNeg,LowerOK]
      | int | bool | unit | nominal | never =>
        cases s with
        | param z => exact nomatch z
        | union l r =>
          simp only [compareNeg]
          apply lower_join
          · exact allow_cons _ (allow_left (negative_uses fuel l _))
          · exact allow_cons _ (allow_right (negative_uses fuel r _))
        | _ => simp [compareNeg,LowerOK,CloseWrittenType.close]
  termination_by fuel

  private theorem positive_fields_uses {n : Nat} (fuel : Nat) (src : RecordTy (Fin n) .producer)
      (ds : RecordTy Empty .demand) (seen : List Nat) :
      LowerOK (comparePosFields fuel src ds seen) (fieldSubterms ds) := by
    cases fuel with
    | zero => simp [comparePosFields,LowerOK]
    | succ fuel =>
      cases ds with
      | nil => simp [comparePosFields,LowerOK]
      | cons l d rest =>
        rw [comparePosFields]
        by_cases old : l ∈ seen
        · rw [ite_eq_left old]
          exact allow_right (positive_fields_uses fuel src rest seen)
        · rw [ite_eq_right old]
          cases h : readField src l with
          | none => simp [LowerOK]
          | some value =>
            exact lower_join _ _ _ (allow_left (positive_uses fuel value d))
              (allow_right (positive_fields_uses fuel src rest (l::seen)))
  termination_by fuel

  private theorem negative_fields_uses {n : Nat} (fuel : Nat) (src : RecordTy Empty .producer)
      (ds : RecordTy (Fin n) .demand) (seen : List Nat) :
      LowerOK (compareNegFields fuel src ds seen) (fieldSubterms src) := by
    cases fuel with
    | zero => simp [compareNegFields,LowerOK]
    | succ fuel =>
      cases ds with
      | nil => simp [compareNegFields,LowerOK]
      | cons l d rest =>
        rw [compareNegFields]
        by_cases old : l ∈ seen
        · rw [ite_eq_left old]
          exact negative_fields_uses fuel src rest seen
        · rw [ite_eq_right old]
          cases h : readField src l with
          | none => simp [LowerOK]
          | some value =>
            exact lower_join _ _ _ (lower_mono _ _ _ (negative_uses fuel value d) (adopt_field src l value h))
              (negative_fields_uses fuel src rest (l::seen))
  termination_by fuel
end

theorem general_compile_finite {n : Nat} (s : Ty (Fin n) .producer) (d : Demand) :
    LowerOK (generalCompile s d) (sourceSubterms d) := positive_uses _ _ _

#print axioms general_compile_finite

end

private abbrev compileArg {n : Nat} (arg : CallArgument n) (d : Demand) :
    Option (List (ArgCheck n)) := generalCompile arg.written d

private def AllPlan {n : Nat} (test : ArgCheck n → Prop) (p : Option (List (ArgCheck n))) : Prop :=
  ∃ ps, p = some ps ∧ ∀ c ∈ ps, test c

private theorem compile_arg_exact {n : Nat} (a : Assignment n) (arg : CallArgument n) (d : Demand) :
    AllPlan (ArgCheck.Holds a) (compileArg arg d) ↔ Accepts CastTable.empty (arg.value a) d :=
  general_compile_exact a arg.written d

/-- A slot's producer arrivals and demand arrivals need not be equal.
A demand arrival always also reaches the producer of the same slot. -/
abbrev Port (n : Nat) := Fin n × Bool
abbrev Trace (n : Nat) := Port n → List MonoTy

def pos {n : Nat} (i : Fin n) : Port n := (i, false)
def neg {n : Nat} (i : Fin n) : Port n := (i, true)

private def modelAt {n : Nat} (trace : Trace n) : Assignment n :=
  fun p i => match p with
    | .producer => (chosen (trace (pos i))).ty .producer
    | .demand => (chosen (trace (neg i))).ty .demand

private theorem model_compatible {n : Nat} (trace : Trace n)
    (promoted : ∀ i, trace (neg i) ⊆ trace (pos i)) : Intro.Compatible (modelAt trace) := by
  intro i casts k q lower
  have passes : Accepts CastTable.empty ((chosen (trace (neg i))).ty .producer)
      ((chosen (trace (pos i))).ty .demand) :=
    (chosen_accepts _ _).mpr (fun t seen => lower_into_mirror t _ (promoted i seen))
  exact ((chosen (trace (neg i))).paired casts k q).mp
    (CastExtension.empty_accepts_extends _ _ passes casts k q
      (((chosen (trace (pos i))).paired casts k q).mp lower))

private theorem arrow_views (D P : ClosedCallDomain) (c : CastTable) (k : Nat) (q : Probe) :
    q.holdsAt c k (.arrow (D.ty .demand) (P.ty .producer) : MonoTy) ↔
      q.holdsAt c k (.arrow (D.ty .producer) (P.ty .demand) : Demand) := by
  cases k <;> cases q <;> try rfl
  case zero.call arg q =>
    exact and_congr Iff.rfl (P.paired c 0 q)
  case succ.call k arg q =>
    apply and_congr
    · constructor
      · intro h t fit
        exact h t ((D.paired CastTable.empty k t).mp fit)
      · intro h t fit
        exact h t ((D.paired CastTable.empty k t).mpr fit)
    · exact P.paired c (k+1) q

private def followsSubtype (inputs returns : List MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | _, .never => True
  | _, .union l r => followsSubtype inputs returns l ∧ followsSubtype inputs returns r
  | .producer, .arrow d v => (∀ t ∈ inputs, Accepts CastTable.empty t d) ∧ v ∈ returns
  | _, _ => False
termination_by structural _ t => t

private theorem authored_subcall_accepted (inputs returns : List MonoTy) (source : MonoTy)
    (seen : followsSubtype inputs returns source) :
    Accepts CastTable.empty source
      (.arrow ((chosen inputs).ty .producer) ((chosen returns).ty .demand)) := by
  have run : ∀ fuel (s : MonoTy), GroundCheck.nodeCount s < fuel → followsSubtype inputs returns s →
      Accepts CastTable.empty s (.arrow ((chosen inputs).ty .producer) ((chosen returns).ty .demand)) := by
    intro fuel
    induction fuel with
    | zero => intro _ empty; omega
    | succ fuel previous =>
      intro s size belongs
      cases s with
      | never => exact Order.never_accepts_all_demands _ _
      | union l r =>
        have len : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < fuel+1 := size
        exact (Order.accepts_union_iff _ _ _ _).mpr
          ⟨previous l (by omega) belongs.1,previous r (by omega) belongs.2⟩
      | arrow d v =>
        exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr
          ⟨(chosen_accepts inputs d).mpr belongs.1,lower_into_mirror v returns belongs.2⟩
      | _ => contradiction
  exact run (GroundCheck.nodeCount source+1) source (by omega) seen


private def ArgCheck.seen {n : Nat} (trace : Trace n) : ArgCheck n → Prop
  | .ground t d => Accepts CastTable.empty t d
  | .upper i d => ∀ t ∈ trace (pos i), Accepts CastTable.empty t d
  | .lower i t => t ∈ trace (neg i)

private theorem ArgCheck.seen_holds {n : Nat} (trace : Trace n)
    (c : ArgCheck n) (h : c.seen trace) : c.Holds (modelAt trace) := by
  cases c with
  | ground => exact h
  | upper => exact (chosen_accepts _ _).mpr h
  | lower => exact lower_into_mirror _ _ h

private def ArgCheck.lowerPoint {n : Nat} : ArgCheck n → Option (Fin n × MonoTy)
  | .lower i t => some (i,t)
  | _ => none

private def lowerPoints {n : Nat} (arg : CallArgument n) (d : Demand) : List (Fin n × MonoTy) :=
  ((compileArg arg d).getD []).filterMap ArgCheck.lowerPoint

private theorem lower_points_iff {n : Nat} (arg : CallArgument n) (d : Demand) (pt : Fin n × MonoTy) :
    pt ∈ lowerPoints arg d ↔ ∃ cs, compileArg arg d = some cs ∧ ArgCheck.lower pt.1 pt.2 ∈ cs := by
  cases got : compileArg arg d with
  | none => simp [lowerPoints,got]
  | some cs =>
    simp only [lowerPoints,got,Option.getD_some,List.mem_filterMap,Option.some.injEq,exists_eq_left']
    constructor
    · rintro ⟨c,has,found⟩
      cases c <;> try contradiction
      rename_i i t
      have eq : (i,t) = pt := Option.some.inj found
      subst pt
      exact has
    · intro yes
      exact ⟨.lower pt.1 pt.2,yes,by cases pt <;> rfl⟩

private def followsCall {n : Nat} (trace : Trace n) (arg : CallArgument n)
    (next : List MonoTy) : {p : Polarity} → Ty Empty p → Prop
  | _, .never => True
  | _, .union a b => followsCall trace arg next a ∧ followsCall trace arg next b
  | .producer, .arrow input output => AllPlan (ArgCheck.seen trace) (compileArg arg input) ∧ output ∈ next
  | _, _ => False
termination_by structural _ source => source

private theorem authored_call_accepted {n : Nat} (trace : Trace n)
    (arg : CallArgument n) (next : List MonoTy) (s : MonoTy)
    (follow : followsCall trace arg next s) :
    Accepts CastTable.empty s (.arrow (arg.value (modelAt trace)) ((chosen next).ty .demand)) := by
  have loop : ∀ cap (x : MonoTy), GroundCheck.nodeCount x < cap → followsCall trace arg next x →
      Accepts CastTable.empty x (.arrow (arg.value (modelAt trace)) ((chosen next).ty .demand)) := by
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
        obtain ⟨⟨plan,found,seen⟩,returns⟩ := ok
        refine (GraphDemandStructure.arrow_acceptance input out _ _).mpr
          ⟨(compile_arg_exact _ _ _).mp ⟨plan,found,?_⟩,lower_into_mirror out next returns⟩
        exact fun c present => c.seen_holds trace (seen c present)
      | _ => contradiction
  exact loop (GroundCheck.nodeCount s+1) s (by omega) follow

inductive Edge (n : Nat) where
  | seed (i : Fin n) (ty : MonoTy) (sign : Bool)
  | relay (i j : Fin n) (sign : Bool)
  | field (i : Fin n) (name : Nat) (j : Fin n)
  | call (i : Fin n) (input : CallArgument n) (output : Fin n)
  | subCall (i input output : Fin n)
  | limit (i : Fin n) (need : Demand)

def Edge.bound {n : Nat} : Edge n → Bound (Fin n)
  | .seed i t true => .accepts (MonomorphicCtor.liftClosed t) (.param i)
  | .seed i t false => .subtype (MonomorphicCtor.liftClosed t) (.param i)
  | .relay i j true => .accepts (.param i) (.param j)
  | .relay i j false => .subtype (.param i) (.param j)
  | .field i label j => .subtype (.param i) (.record (.cons label (.param j) .nil))
  | .call i input output => .accepts (.param i) (.arrow input.written (.param output))
  | .subCall i k j => .subtype (.param i) (.arrow (.param k) (.param j))
  | .limit i need => .accepts (.param i) (MonomorphicCtor.liftClosed need)

def Edge.Checked {n : Nat} (trace : Trace n) : Edge n → Prop
  | .seed i t sign => t ∈ trace (i,sign)
  | .relay i j sign => ∀ t ∈ trace (pos i), t ∈ trace (j,sign)
  | .field i label j => ∀ t ∈ trace (pos i), followsField label (trace (pos j)) t
  | .call i input output => ∀ t ∈ trace (pos i), followsCall trace input (trace (neg output)) t
  | .subCall i k j => ∀ t ∈ trace (pos i), followsSubtype (trace (neg k)) (trace (pos j)) t
  | .limit i need => ∀ t ∈ trace (pos i), Accepts CastTable.empty t need

private theorem trace_check_holds {n : Nat} (trace : Trace n)
    (edge : Edge n) (checked : edge.Checked trace) : Apply.Holds (modelAt trace) edge.bound := by
  cases edge with
  | seed i t sign =>
    cases sign
    · change Subtype ((MonomorphicCtor.liftClosed t).subst (modelAt trace)) ((chosen (trace (pos i))).ty .producer)
      rw [MonomorphicCtor.subst_lift_closed]
      exact subtype_from_paired _ _ _ (ClosedCallDomain.paired _) (lower_into_mirror t _ checked)
    · change Accepts CastTable.empty ((MonomorphicCtor.liftClosed t).subst (modelAt trace))
        ((chosen (trace (neg i))).ty .demand)
      rw [MonomorphicCtor.subst_lift_closed]
      exact lower_into_mirror t _ checked
  | relay i j sign =>
    have forward : Accepts CastTable.empty ((chosen (trace (pos i))).ty .producer)
        ((chosen (trace (j,sign))).ty .demand) :=
      (chosen_accepts _ _).mpr (fun type belongs => lower_into_mirror type _ (checked type belongs))
    cases sign
    · exact subtype_from_paired _ _ _ (ClosedCallDomain.paired _) forward
    · exact forward
  | field i label j =>
    change Subtype ((chosen (trace (pos i))).ty .producer)
      (.record (.cons label ((chosen (trace (pos j))).ty .producer) .nil))
    exact subtype_from_paired _ _ _ (field_pair label _) ((chosen_accepts _ _).mpr
      (fun type belongs => authored_field_accepted label _ type (checked type belongs)))
  | call i input output =>
    change Accepts CastTable.empty ((chosen (trace (pos i))).ty .producer)
      (.arrow (input.written.subst (modelAt trace)) ((chosen (trace (neg output))).ty .demand))
    rw [input.subst_written]
    exact (chosen_accepts _ _).mpr
      (fun type belongs => authored_call_accepted trace input _ type (checked type belongs))
  | subCall i k j =>
    change Subtype ((chosen (trace (pos i))).ty .producer)
      (.arrow ((chosen (trace (neg k))).ty .demand) ((chosen (trace (pos j))).ty .producer))
    exact subtype_from_paired _ _ _ (arrow_views _ _) ((chosen_accepts _ _).mpr
      (fun type belongs => authored_subcall_accepted _ _ type (checked type belongs)))
  | limit i need =>
    change Accepts CastTable.empty ((chosen (trace (pos i))).ty .producer)
      ((MonomorphicCtor.liftClosed need).subst (modelAt trace))
    rw [MonomorphicCtor.subst_lift_closed]
    exact (chosen_accepts _ _).mpr checked

theorem checked_trace_realizes_original {n : Nat} (edges : List (Edge n))
    (trace : Trace n) (promoted : ∀ i, trace (neg i) ⊆ trace (pos i))
    (checked : ∀ e ∈ edges, e.Checked trace) (body : Ty (Fin n) .producer) :
    ∃ t, (⟨n,edges.map Edge.bound,body⟩ : Scheme).Instance t := by
  refine ⟨body.subst (modelAt trace),modelAt trace,model_compatible trace promoted,?_,rfl⟩
  intro b authored
  obtain ⟨edge,here,rfl⟩ := List.mem_map.mp authored
  have validated := trace_check_holds trace edge (checked edge here)
  cases edge with
  | seed _ _ sign | relay _ _ sign => cases sign <;> exact validated
  | _ => exact validated


/-- A signed point carries an authored closed lower. Lifting a demand
arrival to a producer uses compatibility; the converse is not a rule. -/
inductive Reached {n : Nat} (edges : List (Edge n)) : Port n → MonoTy → Prop where
  | seed {i t sign} : Edge.seed i t sign ∈ edges → Reached edges (i,sign) t
  | promote {i t} : Reached edges (neg i) t → Reached edges (pos i) t
  | relay {i j t sign} : Edge.relay i j sign ∈ edges → Reached edges (pos i) t → Reached edges (j,sign) t
  | left {f a b} : Reached edges f (.union a b) → Reached edges f a
  | right {f a b} : Reached edges f (.union a b) → Reached edges f b
  | field {i j label row out} :
    Edge.field i label j ∈ edges → Reached edges (pos i) (.record row) →
    CastExtension.fieldAt row label = some out → Reached edges (pos j) out
  | result {i input output d r} :
    Edge.call i input output ∈ edges → Reached edges (pos i) (.arrow d r) → Reached edges (neg output) r
  | domain {i arg j d r k t} :
    Edge.call i arg j ∈ edges → Reached edges (pos i) (.arrow d r) →
      (k,t) ∈ lowerPoints arg d → Reached edges (neg k) t
  | subresult {i k output d r} :
    Edge.subCall i k output ∈ edges → Reached edges (pos i) (.arrow d r) → Reached edges (pos output) r

private def Pulls {n : Nat} (a : Assignment n) (s : MonoTy) (i : Fin n) : Prop :=
  ∀ d, Accepts CastTable.empty (a .producer i) d → Accepts CastTable.empty s d

private def Arrives {n : Nat} (a : Assignment n) (f : Port n) (s : MonoTy) : Prop :=
  match f with
  | (i,false) => Subtype s (a .producer i)
  | (i,true) => Accepts CastTable.empty s (a .demand i)

private theorem wrap_demand (c : CastTable) (l : Nat) (x : MonoTy) (need : Demand)
    (passes : Accepts c x need) :
    Accepts c (.record (.cons l x .nil)) (.record (.cons l need .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro f expected known
  by_cases same : l = f
  · subst f
    have sameType : need = expected := by simpa [CastExtension.fieldAt] using known
    subst expected
    exact ⟨x,by simp [CastExtension.fieldAt],passes⟩
  · simp [CastExtension.fieldAt,same] at known

private theorem reach_valid {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (f : Port n) (s : MonoTy) (reach : Reached edges f s) : Arrives a f s := by
  induction reach with
  | @seed i t sign h =>
    have modeled := all _ h
    cases sign
    · change Subtype ((MonomorphicCtor.liftClosed t).subst a) (a .producer i) at modeled
      rw [MonomorphicCtor.subst_lift_closed] at modeled
      exact modeled
    · change Accepts CastTable.empty ((MonomorphicCtor.liftClosed t).subst a) (a .demand i) at modeled
      rw [MonomorphicCtor.subst_lift_closed] at modeled
      exact modeled
  | @promote i t _ step =>
    apply FunctionOrder.subtype_of_probes
    intro c k q observed
    exact CastExtension.empty_accepts_extends _ _ step c k q (good i c k q observed)
  | @relay i j t sign h _ step =>
    have modeled := all _ h
    cases sign
    · intro c d observed
      exact step c d (modeled c d observed)
    · exact step CastTable.empty _ modeled
  | @left f a₁ b₁ _ step =>
    obtain ⟨i,sign⟩ := f
    cases sign
    · intro c d observed
      exact ((Order.accepts_union_iff _ _ _ _).mp (step c d observed)).1
    · exact ((Order.accepts_union_iff _ _ _ _).mp step).1
  | @right f a₁ b₁ _ step =>
    obtain ⟨i,sign⟩ := f
    cases sign
    · intro c d observed
      exact ((Order.accepts_union_iff _ _ _ _).mp (step c d observed)).2
    · exact ((Order.accepts_union_iff _ _ _ _).mp step).2
  | field h _ read step =>
    rename_i label row value origin
    intro c d observed
    have lower := all _ h c _ (wrap_demand c label _ d observed)
    have passes := step c _ lower
    obtain ⟨out,seen,goodOut⟩ := (RecordOrder.record_acceptance _ _ _).mp passes label
      d (by simp [CastExtension.fieldAt])
    rw [read] at seen
    cases seen
    exact goodOut
  | @result i input j dom r h _ step =>
    have authored := all _ h
    change Accepts CastTable.empty (a .producer i)
      (.arrow (input.written.subst a) (a .demand j)) at authored
    rw [input.subst_written] at authored
    exact ((GraphDemandStructure.arrow_acceptance dom r _ _).mp (step CastTable.empty _ authored)).2
  | @domain i arg j d r k t h _ present step =>
    have authored := all _ h
    change Accepts CastTable.empty (a .producer i)
      (.arrow (arg.written.subst a) (a .demand j)) at authored
    rw [arg.subst_written] at authored
    have input := ((GraphDemandStructure.arrow_acceptance d r _ _).mp (step CastTable.empty _ authored)).1
    obtain ⟨cs,parsed,valid⟩ := (compile_arg_exact a arg d).mpr input
    obtain ⟨other,found,member⟩ := (lower_points_iff arg d (k,t)).mp present
    have eq := Option.some.inj (parsed.symm.trans found)
    subst other
    exact valid (.lower k t) member
  | @subresult i k j d r h _ step =>
    have authored := all _ h
    change Subtype (a .producer i) (.arrow (a .demand k) (a .producer j)) at authored
    exact FunctionOrder.sub_arrow_result (fun c need obs => step c need (authored c need obs))

private theorem reach_pulls {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i : Fin n) (s : MonoTy) (reach : Reached edges (pos i) s) : Pulls a s i :=
  (reach_valid edges a good all (pos i) s reach) CastTable.empty


private theorem trace_field_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i j : Fin n) (label : Nat) (authored : Edge.field i label j ∈ edges)
    (trace : Trace n)
    (complete : ∀ f t, Reached edges f t → t ∈ trace f)
    (s : MonoTy) (reaches : Reached edges (pos i) s) :
    followsField label (trace (pos j)) s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges (pos i) t →
      followsField label (trace (pos j)) t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have pull := reach_pulls edges a good all i t has
      have base := all _ authored CastTable.empty _ (wrap_demand CastTable.empty label (a .producer j) .any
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
        exact ⟨out,complete (pos j) out (.field authored has found),found⟩
      | param name => exact nomatch name
      | _ => exact False.elim (demands 0 .records True.intro)
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

private theorem trace_call_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i : Fin n) (arg : CallArgument n) (j : Fin n) (authored : Edge.call i arg j ∈ edges)
    (trace : Trace n) (closed : ∀ f t, Reached edges f t ↔ t ∈ trace f)
    (s : MonoTy) (reaches : Reached edges (pos i) s) :
    followsCall trace arg (trace (neg j)) s := by
  have bound := all _ authored
  change Accepts CastTable.empty (a .producer i)
    (.arrow (arg.written.subst a) (a .demand j)) at bound
  rw [arg.subst_written] at bound
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges (pos i) t →
      followsCall trace arg (trace (neg j)) t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have demands := reach_pulls edges a good all i t has _ bound
      cases t with
      | never => exact True.intro
      | union l r =>
        have small : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < cap+1 := size
        exact ⟨step l (by omega) (.left has),step r (by omega) (.right has)⟩
      | arrow d r =>
        have input := ((GraphDemandStructure.arrow_acceptance d r _ _).mp demands).1
        obtain ⟨plan,read,holds⟩ := (compile_arg_exact a arg d).mpr input
        refine ⟨⟨plan,read,?_⟩,(closed (neg j) r).mp (.result authored has)⟩
        intro c member
        cases c with
        | ground => exact holds _ member
        | upper k need =>
          intro src arrives
          exact reach_pulls edges a good all k src ((closed (pos k) src).mpr arrives) need (holds _ member)
        | lower k src =>
          exact (closed (neg k) src).mp (.domain authored has
            ((lower_points_iff arg d (k,src)).mpr ⟨plan,read,member⟩))
      | param name => exact nomatch name
      | _ =>
        have bad := demands 0 (.call .never .trivial)
          ⟨True.intro,CastExtension.triv CastTable.empty 0 (a .demand j)⟩
        exact False.elim bad
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

private theorem trace_subcall_necessary {n : Nat} (edges : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ edges, Apply.Holds a e.bound)
    (i k j : Fin n) (authored : Edge.subCall i k j ∈ edges)
    (trace : Trace n) (closed : ∀ f t, Reached edges f t ↔ t ∈ trace f)
    (s : MonoTy) (reaches : Reached edges (pos i) s) :
    followsSubtype (trace (neg k)) (trace (pos j)) s := by
  have bound := all _ authored
  change Subtype (a .producer i) (.arrow (a .demand k) (a .producer j)) at bound
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap → Reached edges (pos i) t →
      followsSubtype (trace (neg k)) (trace (pos j)) t := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap step =>
      intro t size has
      have pull := reach_pulls edges a good all i t has
      cases t with
      | never => exact True.intro
      | union l r =>
        have small : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < cap+1 := size
        exact ⟨step l (by omega) (.left has),step r (by omega) (.right has)⟩
      | arrow d r =>
        refine ⟨?_,(closed (pos j) r).mp (.subresult authored has)⟩
        intro given arrived
        have fit : Accepts CastTable.empty given (a .demand k) :=
          reach_valid edges a good all (neg k) given ((closed _ _).mpr arrived)
        have ready : Accepts CastTable.empty (a .producer i) (.arrow given .any) :=
          bound CastTable.empty _ (FunctionOrder.arrow_accepts_intro _ _ _ _ _ fit (FunctionOrder.acceptsAny _ _))
        exact ((GraphDemandStructure.arrow_acceptance d r _ _).mp (pull _ ready)).1
      | param name => exact nomatch name
      | _ =>
        have ready : Accepts CastTable.empty (a .producer i) (.arrow .never .any) :=
          bound CastTable.empty _ (FunctionOrder.arrow_accepts_intro _ _ _ _ _
            (Order.never_accepts_all_demands _ _) (FunctionOrder.acceptsAny _ _))
        exact False.elim (pull _ ready 0 (.call .never .trivial) ⟨True.intro,True.intro⟩)
  exact loop (GroundCheck.nodeCount s+1) s (by omega) reaches

/-- Finite traces preserve both polarities needed by the original bounds.
The check is exact for every packet of these edges, not just examples. -/
theorem exact_of_derivative_closure {n : Nat} (edges : List (Edge n))
    (trace : Trace n) (closed : ∀ f t, Reached edges f t ↔ t ∈ trace f)
    (body : Ty (Fin n) .producer) :
    (∀ e ∈ edges, e.Checked trace) ↔
      ∃ t, (⟨n,edges.map Edge.bound,body⟩ : Scheme).Instance t := by
  have promoted : ∀ i, trace (neg i) ⊆ trace (pos i) :=
    fun i _ arrives => (closed _ _).mp (.promote ((closed _ _).mpr arrives))
  refine ⟨fun pass => checked_trace_realizes_original edges trace promoted pass body,?_⟩
  rintro ⟨_,a,good,written,_⟩
  have typed (e : Edge n) (inGraph : e ∈ edges) : Apply.Holds a e.bound := by
    have h := written e.bound (List.mem_map.mpr ⟨e,inGraph,rfl⟩)
    cases e with
    | seed _ _ sign | relay _ _ sign => cases sign <;> exact h
    | _ => exact h
  intro e authored
  cases e with
  | seed i ty sign => exact (closed (i,sign) ty).mp (.seed authored)
  | relay i j sign =>
    exact fun src has => (closed (j,sign) src).mp (.relay authored ((closed (pos i) src).mpr has))
  | field i label j =>
    exact fun src has => trace_field_necessary edges a good typed i j label authored trace
      (fun f t => (closed f t).mp) src ((closed (pos i) src).mpr has)
  | call i input j =>
    exact fun src has => trace_call_necessary edges a good typed i input j authored trace closed
      src ((closed (pos i) src).mpr has)
  | subCall i k j =>
    exact fun src has => trace_subcall_necessary edges a good typed i k j authored trace closed
      src ((closed (pos i) src).mpr has)
  | limit i need =>
    have wanted := typed _ authored
    change Accepts CastTable.empty (a .producer i) ((MonomorphicCtor.liftClosed need).subst a) at wanted
    rw [MonomorphicCtor.subst_lift_closed] at wanted
    exact fun src has => reach_pulls edges a good typed i src ((closed (pos i) src).mpr has) need wanted


private def containsPoint {α : Type} [DecidableEq α] (seen : List α) (a : α) : Bool :=
  seen.any (fun b => decide (b=a))

private theorem containsPoint_iff {α : Type} [DecidableEq α] (seen : List α) (a : α) :
    containsPoint seen a = true ↔ a ∈ seen := by
  simp [containsPoint,List.any_eq_true]

private abbrev closePending {α : Type} [DecidableEq α] :=
  FiniteLowerGraph.ExplicitClosure.run (@containsPoint α _)

private theorem pending_keeps {α : Type} [DecidableEq α]
    (pending : List (α × α)) (seen : List α) : seen ⊆ closePending pending seen :=
  FiniteLowerGraph.ExplicitClosure.keeps _ _ _

private theorem pending_sound {α : Type} [DecidableEq α]
    (pending : List (α × α)) (seen : List α) (fact : α → Prop)
    (starts : ∀ x ∈ seen, fact x)
    (moves : ∀ e ∈ pending, fact e.1 → fact e.2) :
    ∀ x ∈ closePending pending seen, fact x :=
  FiniteLowerGraph.ExplicitClosure.sound _ containsPoint_iff _ _ _ starts moves

private theorem pending_closed {α : Type} [DecidableEq α]
    (pending : List (α × α)) (seen : List α) :
    ∀ e ∈ pending, e.1 ∈ closePending pending seen → e.2 ∈ closePending pending seen :=
  FiniteLowerGraph.ExplicitClosure.closed _ containsPoint_iff _ _

private theorem lower_point_written {n : Nat} (arg : CallArgument n) (d : Demand)
    (pt : Fin n × MonoTy) (seen : pt ∈ lowerPoints arg d) : pt.2 ∈ sourceSubterms d := by
  obtain ⟨ps,h,present⟩ := (lower_points_iff arg d pt).mp seen
  exact general_compile_finite arg.written d pt.1 pt.2 (by simpa [compileArg,h] using present)

private abbrev Point (n : Nat) := Port n × MonoTy
private abbrev Change (n : Nat) := Point n × Point n

private def seedPoints {n : Nat} (edges : List (Edge n)) : List (Point n) :=
  edges.filterMap (fun e => match e with | .seed i t sign => some ((i,sign),t) | _ => none)

private theorem seed_points_iff {n : Nat} (edges : List (Edge n)) (i : Fin n) (sign : Bool) (t : MonoTy) :
    ((i,sign),t) ∈ seedPoints edges ↔ Edge.seed i t sign ∈ edges := by
  simp only [seedPoints,List.mem_filterMap]
  constructor
  · rintro ⟨e,written,found⟩
    cases e <;> try contradiction
    rename_i j v mode
    have same : ((j,mode),v) = ((i,sign),t) := Option.some.inj found
    cases same
    exact written
  · intro written
    exact ⟨.seed i t sign,written,rfl⟩

private def sourceCodes {n : Nat} (edges : List (Edge n)) : List MonoTy :=
  ((seedPoints edges).flatMap (fun e => sourceSubterms e.2)).eraseDups

private theorem source_codes_closed {n : Nat} (edges : List (Edge n))
    (t : MonoTy) (known : t ∈ sourceCodes edges) (v : MonoTy) (sub : v ∈ sourceSubterms t) :
    v ∈ sourceCodes edges := by
  obtain ⟨p,seeded,here⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp known)
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨p,seeded,subterms_transitive p.2 t here sub⟩)

private theorem reached_type_in_pool {n : Nat} (edges : List (Edge n)) (i : Port n) (t : MonoTy)
    (here : Reached edges i t) : t ∈ sourceCodes edges := by
  induction here with
  | seed written =>
    exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨(_, _),(seed_points_iff _ _ _ _).mpr written,subterm_self _⟩)
  | promote _ ih | relay _ _ ih => exact ih
  | left _ ih =>
    exact source_codes_closed edges _ ih _ (List.mem_cons_of_mem _ (List.mem_append_left _ (subterm_self _)))
  | right _ ih =>
    exact source_codes_closed edges _ ih _ (List.mem_cons_of_mem _ (List.mem_append_right _ (subterm_self _)))
  | field _ _ known ih =>
    apply source_codes_closed edges _ ih _
    exact List.mem_cons_of_mem _ (adopt_field _ _ _ (by simpa only [readField_closed] using known) (subterm_self _))
  | result _ _ ih | subresult _ _ ih =>
    exact source_codes_closed edges _ ih _ (List.mem_cons_of_mem _ (List.mem_append_right _ (subterm_self _)))
  | domain _ _ belongs ih =>
    exact source_codes_closed edges _ ih _ (List.mem_cons_of_mem _ (List.mem_append_left _ (lower_point_written _ _ _ belongs)))

private def writtenTransitions {n : Nat} (source : MonoTy) : Edge n → List (Change n)
  | .relay i j sign => [((pos i,source),((j,sign),source))]
  | .field i label j =>
    match source with
    | .record row =>
      match CastExtension.fieldAt row label with
      | some v => [((pos i,source),(pos j,v))]
      | none => []
    | _ => []
  | .call i arg j =>
    match source with
    | .arrow need out =>
      ((pos i,source),(neg j,out)) ::
        (lowerPoints arg need).map (fun (k,t) => ((pos i,source),(neg k,t)))
    | _ => []
  | .subCall i _ j =>
    match source with
    | .arrow _ out => [((pos i,source),(pos j,out))]
    | _ => []
  | .seed .. | .limit .. => []

private def branchTransitions {n : Nat} (i : Port n) (source : MonoTy) : List (Change n) :=
  match source with
  | .union a b => [((i,source),(i,a)),((i,source),(i,b))]
  | _ => []

private def localTransitions {n : Nat} (i : Fin n) (source : MonoTy) : List (Change n) :=
  ((neg i,source),(pos i,source)) :: (branchTransitions (pos i) source ++ branchTransitions (neg i) source)

private def graphTransitions {n : Nat} (edges : List (Edge n)) : List (Change n) :=
  (sourceCodes edges).flatMap (fun t => edges.flatMap (writtenTransitions t) ++
    (List.finRange n).flatMap (fun i => localTransitions i t))

private theorem written_transition_sound {n : Nat} (edges : List (Edge n)) (e : Edge n)
    (written : e ∈ edges) (source : MonoTy) (pair : Change n)
    (found : pair ∈ writtenTransitions source e) :
    Reached edges pair.1.1 pair.1.2 → Reached edges pair.2.1 pair.2.2 := by
  cases e with
  | relay i j sign =>
    have eq : pair = ((pos i,source),((j,sign),source)) := List.mem_singleton.mp found
    subst pair
    exact Reached.relay written
  | field i label j =>
    cases source <;> try contradiction
    rename_i row
    cases get : CastExtension.fieldAt row label with
    | none => simp [writtenTransitions,get] at found
    | some value =>
      have eq : pair = ((pos i,.record row),(pos j,value)) := by simpa [writtenTransitions,get] using found
      subst pair
      exact fun h => Reached.field written h get
  | call i arg j =>
    cases source <;> try contradiction
    rename_i d o
    rcases List.mem_cons.mp found with same | later
    · subst pair
      exact Reached.result written
    · obtain ⟨⟨k,t⟩,has,rfl⟩ := List.mem_map.mp later
      exact fun atSource => Reached.domain written atSource has
  | subCall i k j =>
    cases source <;> try contradiction
    rename_i d o
    have eq : pair = ((pos i,.arrow d o),(pos j,o)) := List.mem_singleton.mp found
    subst pair
    exact Reached.subresult written
  | seed | limit => contradiction

private theorem branch_transition_sound {n : Nat} (edges : List (Edge n)) (pair : Change n)
    (slot : Port n) (src : MonoTy) (branch : pair ∈ branchTransitions slot src) :
    Reached edges pair.1.1 pair.1.2 → Reached edges pair.2.1 pair.2.2 := by
  cases src <;> try contradiction
  rename_i a b
  have cases : pair = ((slot,.union a b),(slot,a)) ∨ pair = ((slot,.union a b),(slot,b)) := by
    simpa [branchTransitions] using branch
  rcases cases with rfl | rfl
  · exact Reached.left
  · exact Reached.right

private theorem graph_transition_sound {n : Nat} (edges : List (Edge n)) (pair : Change n)
    (seen : pair ∈ graphTransitions edges) :
    Reached edges pair.1.1 pair.1.2 → Reached edges pair.2.1 pair.2.2 := by
  obtain ⟨source,pool,chosen⟩ := List.mem_flatMap.mp seen
  rcases List.mem_append.mp chosen with original | branches
  · obtain ⟨e,authored,read⟩ := List.mem_flatMap.mp original
    exact written_transition_sound edges e authored source pair read
  · obtain ⟨slot,listed,branch⟩ := List.mem_flatMap.mp branches
    rcases List.mem_cons.mp branch with same | arms
    · subst pair
      exact Reached.promote
    · rcases List.mem_append.mp arms with posMove | negMove
      · exact branch_transition_sound edges pair (pos slot) source posMove
      · exact branch_transition_sound edges pair (neg slot) source negMove

private def saturatedPoints {n : Nat} (edges : List (Edge n)) : List (Point n) :=
  let arcs := graphTransitions edges
  closePending arcs (seedPoints edges)

private theorem saturated_points_iff {n : Nat} (edges : List (Edge n)) (i : Port n) (t : MonoTy) :
    (i,t) ∈ saturatedPoints edges ↔ Reached edges i t := by
  constructor
  · intro inTrace
    apply pending_sound _ _ (fun pt : Point n => Reached edges pt.1 pt.2) _ _ (i,t) inTrace
    · rintro ⟨⟨f,sign⟩,source⟩ used
      exact .seed ((seed_points_iff edges f sign source).mp used)
    · exact graph_transition_sound edges
  · have writtenMove (s : MonoTy) (e : Edge n) (used : e ∈ edges) (pair : Change n)
        (inPool : s ∈ sourceCodes edges) (next : pair ∈ writtenTransitions s e)
        (arrives : pair.1 ∈ saturatedPoints edges) :
        pair.2 ∈ saturatedPoints edges := by
      apply pending_closed _ _ pair
      · exact List.mem_flatMap.mpr ⟨s,inPool,List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,used,next⟩)⟩
      · exact arrives
    have slotMove (s : MonoTy) (slot : Fin n) (pair : Change n)
        (inPool : s ∈ sourceCodes edges) (next : pair ∈ localTransitions slot s)
        (arrives : pair.1 ∈ saturatedPoints edges) :
        pair.2 ∈ saturatedPoints edges := by
      apply pending_closed _ _ pair
      · exact List.mem_flatMap.mpr ⟨s,inPool,List.mem_append_right _
          (List.mem_flatMap.mpr ⟨slot,by simp,next⟩)⟩
      · exact arrives
    have armMove (s : MonoTy) (slot : Port n) (pair : Change n)
        (inPool : s ∈ sourceCodes edges) (next : pair ∈ branchTransitions slot s)
        (arrives : pair.1 ∈ saturatedPoints edges) :
        pair.2 ∈ saturatedPoints edges := by
      obtain ⟨slot,sign⟩ := slot
      apply slotMove s slot pair inPool _ arrives
      apply List.mem_cons_of_mem
      cases sign
      · exact List.mem_append_left _ next
      · exact List.mem_append_right _ next
    intro reached
    induction reached with
    | seed e =>
      exact pending_keeps _ _ ((seed_points_iff _ _ _ _).mpr e)
    | promote previous ih =>
      exact slotMove _ _ (_,_) (reached_type_in_pool _ _ _ previous) List.mem_cons_self ih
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
    | result e previous ih | subresult e previous ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous) List.mem_cons_self ih
    | domain e previous present ih =>
      exact writtenMove _ _ e (_,_) (reached_type_in_pool _ _ _ previous)
        (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨_,present,rfl⟩)) ih

private def arrivalsAt {n : Nat} (points : List (Point n)) (i : Port n) : List MonoTy :=
  points.filterMap (fun (slot,t) => if slot = i then some t else none)

def finiteTrace {n : Nat} (edges : List (Edge n)) (i : Port n) : List MonoTy :=
  arrivalsAt (saturatedPoints edges) i

theorem finite_trace_exact {n : Nat} (edges : List (Edge n)) (i : Port n) (s : MonoTy) :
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

private def ArgCheck.check {n : Nat} (trace : Trace n) : ArgCheck n → Bool
  | .ground t d => GroundCheck.accepts t d
  | .upper i d => (trace (pos i)).all (fun t => GroundCheck.accepts t d)
  | .lower i t => containsPoint (trace (neg i)) t

private theorem ArgCheck.check_iff {n : Nat} (trace : Trace n) (c : ArgCheck n) :
    c.check trace = true ↔ c.seen trace := by
  cases c <;> simp [ArgCheck.check,ArgCheck.seen,GroundCheck.accepts_iff,List.all_eq_true,containsPoint_iff]

private def checkCall {n : Nat} (trace : Trace n) (arg : CallArgument n)
    (next : List MonoTy) : {p : Polarity} → Ty Empty p → Bool
  | _,.never => true
  | _,.union a b => checkCall trace arg next a && checkCall trace arg next b
  | .producer,.arrow d r =>
    ((compileArg arg d).any (fun cs => cs.all (ArgCheck.check trace))) && containsPoint next r
  | _,_ => false
termination_by structural _ source => source

private theorem check_call_exact {n : Nat} (trace : Trace n) (arg : CallArgument n)
    (next : List MonoTy) (s : MonoTy) :
    checkCall trace arg next s = true ↔ followsCall trace arg next s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap →
      (checkCall trace arg next t = true ↔ followsCall trace arg next t) := by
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
        cases h : compileArg arg d <;>
          simp [checkCall,followsCall,h,AllPlan,List.all_eq_true,containsPoint_iff,ArgCheck.check_iff]
      | param name => exact nomatch name
      | _ => simp [checkCall,followsCall]
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private def checkSubtype (inputs returns : List MonoTy) : {p : Polarity} → Ty Empty p → Bool
  | _, .never => true
  | _, .union l r => checkSubtype inputs returns l && checkSubtype inputs returns r
  | .producer, .arrow d v =>
    (inputs.all (fun t => GroundCheck.accepts t d)) && containsPoint returns v
  | _, _ => false
termination_by structural _ t => t

private theorem check_subtype_exact (inputs returns : List MonoTy) (s : MonoTy) :
    checkSubtype inputs returns s = true ↔ followsSubtype inputs returns s := by
  have loop : ∀ cap (t : MonoTy), GroundCheck.nodeCount t < cap →
      (checkSubtype inputs returns t = true ↔ followsSubtype inputs returns t) := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap ih =>
      intro t small
      cases t with
      | union a b =>
        have len : 1 + GroundCheck.nodeCount a + GroundCheck.nodeCount b < cap+1 := small
        simp only [checkSubtype,followsSubtype,Bool.and_eq_true_iff,ih a (by omega),ih b (by omega)]
      | arrow d r =>
        simp [checkSubtype,followsSubtype,List.all_eq_true,containsPoint_iff]
        intro _
        exact ⟨fun acc t h => (GroundCheck.accepts_iff t d).mp (acc t h),
          fun acc t h => (GroundCheck.accepts_iff t d).mpr (acc t h)⟩
      | param name => exact nomatch name
      | _ => simp [checkSubtype,followsSubtype]
  exact loop (GroundCheck.nodeCount s+1) s (by omega)

private def Edge.check {n : Nat} (trace : Trace n) : Edge n → Bool
  | .seed i t sign => containsPoint (trace (i,sign)) t
  | .relay i j sign => (trace (pos i)).all (containsPoint (trace (j,sign)))
  | .field i l j => (trace (pos i)).all (checkField l (trace (pos j)))
  | .call i arg j => (trace (pos i)).all (checkCall trace arg (trace (neg j)))
  | .subCall i k j => (trace (pos i)).all (checkSubtype (trace (neg k)) (trace (pos j)))
  | .limit i need => (trace (pos i)).all (fun t => GroundCheck.accepts t need)

private theorem edge_check_exact {n : Nat} (trace : Trace n) (e : Edge n) :
    e.check trace = true ↔ e.Checked trace := by
  cases e <;> simp [Edge.check,Edge.Checked,List.all_eq_true,containsPoint_iff,check_field_exact,
    check_call_exact,check_subtype_exact,GroundCheck.accepts_iff]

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

private def parseEdge {n : Nat} : Bound (Fin n) → Option (Edge n)
  | .subtype (.param i) (.param j) => some (.relay i j false)
  | .accepts (.param i) (.param j) => some (.relay i j true)
  | .subtype (.param i) (.arrow (.param k) (.param j)) => some (.subCall i k j)
  | .subtype (.param i) (.record (.cons label (.param j) .nil)) => some (.field i label j)
  | .accepts (.param i) (.arrow arg (.param j)) => some (.call i ⟨arg⟩ j)
  | .subtype source (.param i) => (CloseWrittenType.close source).map (fun t => .seed i t false)
  | .accepts source (.param i) => (CloseWrittenType.close source).map (fun t => .seed i t true)
  | .accepts (.param i) need => (CloseWrittenType.close need).map (fun t => .limit i t)
  | _ => none

private theorem parse_edge_exact {n : Nat} (b : Bound (Fin n)) (e : Edge n)
    (read : parseEdge b = some e) (a : Assignment n) :
    Apply.Holds a e.bound ↔ Apply.Holds a b := by
  unfold parseEdge at read
  split at read
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
  · cases (Option.some.inj read); rfl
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
  · rename_i i need _ _
    cases h : CloseWrittenType.close need with
    | none => simp [h] at read
    | some t =>
      have eq : Edge.limit i t = e := by simpa [h] using read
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


/-- Whether the existing native parser accepts this authored row, without
running the graph test. -/
def nativeBound {n : Nat} (b : Bound (Fin n)) : Bool := (parseEdge b).isSome

theorem native_named_acceptance {n : Nat} (i j : Fin n) :
    nativeBound (.accepts (.param i) (.param j)) = true := rfl

theorem native_named_call {n : Nat} (i j : Fin n) (arg : Ty (Fin n) .producer) :
    nativeBound (.accepts (.param i) (.arrow arg (.param j))) = true := rfl


theorem native_named_field {n : Nat} (i j : Fin n) (label : Nat) :
    nativeBound (.subtype (.param i) (.record (.cons label (.param j) .nil))) = true := rfl

theorem native_closed_limit {n : Nat} (i : Fin n) (need : Ty (Fin n) .demand)
    (closed : (CloseWrittenType.close need).isSome = true) :
    nativeBound (.accepts (.param i) need) = true := by
  cases need with
  | param j => exact native_named_acceptance i j
  | arrow a r =>
    cases r <;> simp_all [nativeBound,parseEdge,Option.isSome_map]
  | _ => simp_all [nativeBound,parseEdge,Option.isSome_map]


private theorem close_native_rows_rename {A B : Type} (f : A → B) {p : Polarity}
    (rs : RecordTy A p) :
    CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i))) = CloseWrittenType.closeRows rs := by
  have h := FiniteRecordNetwork.close_written_rename f (.record rs)
  change (CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i)))).map Ty.record =
    (CloseWrittenType.closeRows rs).map Ty.record at h
  cases x : CloseWrittenType.closeRows (rs.subst (fun _ i => .param (f i))) <;>
    cases y : CloseWrittenType.closeRows rs <;> simp_all

set_option linter.unusedSimpArgs false in
theorem native_bound_rename {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n)) :
    nativeBound (Apply.mapBound f b) = nativeBound b := by
  cases b with
  | subtype src dst =>
    cases src <;> cases dst <;>
      first | rfl | simp_all [nativeBound,parseEdge,Apply.mapBound,Ty.subst,
        CloseWrittenType.close,FiniteRecordNetwork.close_written_rename,close_native_rows_rename,
        Option.isSome_bind,Option.isSome_map]
    case param.arrow a x y =>
      cases x <;> cases y <;> rfl
    case param.record i row =>
      cases row with
      | nil => rfl
      | cons l a row =>
        cases row <;> cases a <;> rfl
  | accepts src dst =>
    cases src <;> cases dst <;>
      first | rfl | simp_all [nativeBound,parseEdge,Apply.mapBound,Ty.subst,
        CloseWrittenType.close,FiniteRecordNetwork.close_written_rename,close_native_rows_rename,
        Option.isSome_bind,Option.isSome_map]
    case param.arrow i a r =>
      cases r <;> simp_all [nativeBound,parseEdge,Apply.mapBound,Ty.subst,
        CloseWrittenType.close,FiniteRecordNetwork.close_written_rename,close_native_rows_rename,
        Option.isSome_bind,Option.isSome_map]

private theorem native_bounds_iff {n : Nat} (rows : List (Bound (Fin n))) :
    (rows.mapM parseEdge).isSome = true ↔ ∀ b ∈ rows, nativeBound b = true := by
  induction rows with
  | nil => simp
  | cons b rs ih =>
    cases seen : parseEdge b with
    | none => simp [List.mapM_cons,seen,nativeBound]
    | some e =>
      cases later : rs.mapM parseEdge <;>
        simpa [List.mapM_cons,seen,later,nativeBound] using ih

theorem read_packet_iff_native_bounds (s : Scheme) :
    (readPacket s).isSome = true ↔ ∀ b ∈ s.bounds, nativeBound b = true :=
  native_bounds_iff s.bounds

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

/-- Pinning is a simultaneous, polarity-preserving substitution. It is
only used to certify an existing model, never to reject the original. -/
private def pinType {n : Nat} (picked : Fin n → Option ClosedCallDomain)
    (p : Polarity) (i : Fin n) : Ty (Fin n) p :=
  match picked i with
  | none => .param i
  | some d => MonomorphicCtor.liftClosed (d.ty p)

private def rewriteBound {n : Nat} (picked : Fin n → Option ClosedCallDomain) :
    Bound (Fin n) → Bound (Fin n)
  | .subtype s t => .subtype (s.subst (pinType picked)) (t.subst (pinType picked))
  | .accepts s t => .accepts (s.subst (pinType picked)) (t.subst (pinType picked))

private def pinScheme (s : Scheme) (picked : Fin s.parameters → Option ClosedCallDomain) : Scheme :=
  ⟨s.parameters,s.bounds.map (rewriteBound picked),s.body.subst (pinType picked)⟩

private theorem pinned_instance_lifts (s : Scheme)
    (picked : Fin s.parameters → Option ClosedCallDomain) (t : MonoTy)
    (inst : (pinScheme s picked).Instance t) : s.Instance t := by
  obtain ⟨a,coherent,kept,out⟩ := inst
  change Assignment s.parameters at a
  let restored : Assignment s.parameters := fun p i => (pinType picked p i).subst a
  have both : Intro.Compatible restored := by
    intro i c k q seen
    unfold restored pinType at seen ⊢
    cases existing : picked i with
    | none => exact coherent i c k q (by simpa only [existing,Ty.subst] using seen)
    | some d =>
      simp only [existing] at seen ⊢
      rw [MonomorphicCtor.subst_lift_closed] at seen ⊢
      exact (d.paired c k q).mp seen
  refine ⟨restored,both,?_,?_⟩
  · intro b authored
    have h := kept (rewriteBound picked b) (List.mem_map.mpr ⟨b,authored,rfl⟩)
    cases b with
    | subtype x y =>
      change Subtype ((x.subst (pinType picked)).subst a) ((y.subst (pinType picked)).subst a) at h
      rw [Intro.subst_comp,Intro.subst_comp] at h
      exact h
    | accepts x y =>
      change Accepts CastTable.empty ((x.subst (pinType picked)).subst a)
        ((y.subst (pinType picked)).subst a) at h
      rw [Intro.subst_comp,Intro.subst_comp] at h
      exact h
  · change (s.body.subst (pinType picked)).subst a = t at out
    rw [Intro.subst_comp] at out
    exact out


/-- Only a demand's outer intersection splits. A variable inside an arrow
or record is not a demand on the whole argument. -/
private def copyDemandSlots {n : Nat} : Ty (Fin n) .demand → List (Fin n)
  | .param slot => [slot]
  | .inter left right => copyDemandSlots left ++ copyDemandSlots right
  | _ => []

private theorem demand_slot_necessary {n : Nat} (a : Assignment n) (c : CastTable)
    (raw : Ty (Fin n) .demand) (t : MonoTy) (q : Fin n)
    (wanted : q ∈ copyDemandSlots raw) (provided : Accepts c t (raw.subst a)) :
    Accepts c t (a .demand q) := by
  generalize count : sizeOf raw = m
  induction m using Nat.strongRecOn generalizing raw with
  | ind m ih =>
    cases raw with
    | param slot =>
      have equal : q = slot := List.mem_singleton.mp (by simpa only [copyDemandSlots] using wanted)
      subst slot
      exact provided
    | inter left right =>
      have options : q ∈ copyDemandSlots left ∨ q ∈ copyDemandSlots right :=
        List.mem_append.mp (by simpa only [copyDemandSlots] using wanted)
      have both := (Order.accepts_inter_iff _ _ _ _).mp provided
      rcases options with here | here
      · have smaller : sizeOf left < m := by rw [← count]; simp <;> omega
        exact ih (sizeOf left) smaller left here both.1 rfl
      · have smaller : sizeOf right < m := by rw [← count]; simp <;> omega
        exact ih (sizeOf right) smaller right here both.2 rfl
    | _ => simp [copyDemandSlots] at wanted


/- Recognition inspects the written leaves, retaining variable numbers
rather than inventing a position-to-position substitution. -/
mutual
private def authoredSlots {n : Nat} (inlets : Bool) (raw : Ty (Fin n) .producer) :
    List (Fin n) :=
  match raw with
  | .param q => if inlets then [] else [q]
  | .arrow input output =>
    (if inlets then copyDemandSlots input else []) ++ authoredSlots inlets output
  | .union left right => authoredSlots inlets left ++ authoredSlots inlets right
  | .record row => authoredRowSlots inlets row
  | _ => []
termination_by sizeOf raw
decreasing_by all_goals simp_wf <;> omega

private def authoredRowSlots {n : Nat} (inlets : Bool) (row : RecordTy (Fin n) .producer) :
    List (Fin n) :=
  match row with
  | .nil => []
  | .cons _ field tail => authoredSlots inlets field ++ authoredRowSlots inlets tail
termination_by sizeOf row
decreasing_by all_goals simp_wf <;> omega
end

private def writtenField {α : Type} {p : Polarity} (label : Nat) : RecordTy α p →
    Option (Ty α p)
  | .nil => none
  | .cons found value tail =>
    if found = label then some value else writtenField label tail

private theorem written_field_subst {n : Nat} (a : Assignment n) {p : Polarity}
    (label : Nat) (row : RecordTy (Fin n) p) (v : Ty (Fin n) p)
    (selected : writtenField label row = some v) :
    CastExtension.fieldAt (row.subst a) label = some (v.subst a) := by
  revert v
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun mode row => ∀ v : Ty (Fin n) mode,
      writtenField label row = some v →
      CastExtension.fieldAt (row.subst a) label = some (v.subst a)) (t := row)
  all_goals try (intros; exact True.intro)
  case nil => intro mode v selected; simp [writtenField] at selected
  case cons =>
    intro mode key value tail _ ih v selected
    by_cases equal : key = label
    · have e : value = v := by simpa [writtenField,equal] using selected
      subst v
      simp [RecordTy.subst,CastExtension.fieldAt,equal]
    · have hit : writtenField label tail = some v := by
        simpa [writtenField,equal] using selected
      simpa [RecordTy.subst,CastExtension.fieldAt,equal] using ih v hit



private def writtenKeys {n : Nat} : RecordTy (Fin n) .producer → List Nat
  | .nil => []
  | .cons key _ tail => key :: writtenKeys tail

private def visibleFields {n : Nat} (row : RecordTy (Fin n) .producer) :
    List (Nat × Ty (Fin n) .producer) :=
  (writtenKeys row).eraseDups.filterMap (fun key =>
    (writtenField key row).map (fun v => (key,v)))

private theorem visible_field_lookup {n : Nat} (row : RecordTy (Fin n) .producer)
    (label : Nat) (value : Ty (Fin n) .producer) (member : (label,value) ∈ visibleFields row) :
    writtenField label row = some value := by
  obtain ⟨key,_,seen⟩ := List.mem_filterMap.mp member
  cases lookup : writtenField key row with
  | none => simp [lookup] at seen
  | some found =>
    have eq : (key,found) = (label,value) := by simpa [lookup] using seen
    cases eq
    exact lookup

mutual
private def copyHeight {n : Nat} (raw : Ty (Fin n) .producer) : Nat :=
  match raw with
  | .arrow _ output => copyHeight output + 1
  | .union left right => max (copyHeight left) (copyHeight right) + 1
  | .record row => copyRowHeight row + 1
  | _ => 1
termination_by sizeOf raw
decreasing_by all_goals simp_wf <;> omega

private def copyRowHeight {n : Nat} (row : RecordTy (Fin n) .producer) : Nat :=
  match row with
  | .nil => 0
  | .cons _ value tail => max (copyHeight value) (copyRowHeight tail)
termination_by sizeOf row
decreasing_by all_goals simp_wf <;> omega
end

/-- Keep the exact symbolic producer. It can be passed unchanged to
a callback even when the closure is inside a record or a union. -/
private structure CopyOrigin (n : Nat) where
  home : Fin n
  producer : Ty (Fin n) .producer

private def copyBinders {n : Nat} (seed : CopyOrigin n) : List (Fin n) :=
  authoredSlots true seed.producer

private def copyShapeAligned {n : Nat} (raw : Ty (Fin n) .producer) : Bool :=
  let slots := (authoredSlots true raw).map Fin.val
  let leaves := (authoredSlots false raw).map Fin.val
  let visitsNestedArrow := match raw with
    | .arrow _ output => !(authoredSlots true output).isEmpty
    | _ => false
  !slots.isEmpty && ((slots == leaves) ||
    (visitsNestedArrow && (slots.mergeSort Nat.ble == leaves.mergeSort Nat.ble)))

private def copyCandidate {n : Nat} (raw : Ty (Fin n) .producer) : Bool :=
  !(authoredSlots false raw).isEmpty

private def copySeed {n : Nat} : Bound (Fin n) → Option (CopyOrigin n)
  | .accepts producer (.param home) =>
    if copyCandidate producer then some ⟨home,producer⟩ else none
  | _ => none

private def leftAssociatedControl : Bound (Fin 4) :=
  .accepts (.arrow (.inter (.inter (.param 0) (.param 1)) (.param 2))
    (.record (.cons 7 (.param 0) (.cons 8 (.param 1) (.cons 9 (.param 2) .nil)))))
    (.param 3)

#guard (copySeed leftAssociatedControl).map (fun seed => (copyBinders seed).map Fin.val) == some [0,1,2]

private def partialPinGraph {n : Nat} :
    List (Bound (Fin n)) → Option (List (Edge n) × List (CopyOrigin n))
  | [] => some ([],[])
  | b :: bs => do
    let (es,seeds) ← partialPinGraph bs
    match parseEdge b with
    | some e => some (e::es,seeds)
    | none => (copySeed b).map (fun seed => (es,seed::seeds))

private def relayOnly {n : Nat} (edges : List (Edge n)) : List (Port n × Port n) :=
  (List.finRange n).map (fun i => (neg i,pos i)) ++
    edges.filterMap (fun e => match e with
      | .relay i j sign => some (pos i,(j,sign))
      | _ => none)

private def singleFieldTargets {n : Nat} (es : List (Edge n)) (origin : Port n) (written : Nat) :
    List (Fin n) :=
  let aliases := relayOnly es
  let cone := closePending aliases [origin]
  es.filterMap (fun e => match e with
    | .field origin label next =>
      if label = written then
        if containsPoint cone (pos origin) then some next else none
      else none
    | _ => none)


private def duplicateRecordControl : RecordTy (Fin 3) .producer :=
  .cons 7 (.param 0) (.cons 7 (.param 1) .nil)

#guard ((visibleFields duplicateRecordControl).map Prod.fst) == [7]
example : writtenField 7 duplicateRecordControl = some (.param 0) := by rfl

/-- Only an authored application in the current relay cone can consume
an arrow layer. Keep its actual argument and actual returned value. -/
private def copyCallSites {n : Nat} (es : List (Edge n)) (origin : Port n) :
    List (Fin n × Fin n) :=
  let aliases := relayOnly es
  let cone := closePending aliases [origin]
  es.filterMap (fun e => match e with
    | .subCall caller input output =>
      if containsPoint cone (pos caller) then some (input,output) else none
    | _ => none)


/-- Replay a symbolic producer along real graph edges. Calls and field
reads may alternate; the written type decreases at each continuation. -/
private def copyFollow {n : Nat} (es : List (Edge n)) :
    Nat → Ty (Fin n) .producer → Port n → List (Port n × Port n)
  | 0, _, _ => []
  | steps+1, .arrow demand result, origin =>
    (copyCallSites es origin).flatMap (fun (input,output) =>
      (copyDemandSlots demand).map (fun q => (neg input,neg q)) ++
        copyFollow es steps result (pos output))
  | steps+1, .union left right, origin =>
    copyFollow es steps left origin ++ copyFollow es steps right origin
  | steps+1, .record row, origin =>
    (visibleFields row).flatMap (fun (label,field) =>
      (singleFieldTargets es origin label).flatMap (fun dst =>
        copyFollow es steps field (pos dst)))
  | _+1, .param q, (out,false) => [(pos q,pos out)]
  | _+1, _, _ => []

/-- A nonidentical output slot is eligible only if a real source
projection takes it from an argument slot of this authored producer. -/
private def projectedCopySlot {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) (out : Fin n) : Bool :=
  es.any (fun e => match e with
    | .field inlet _ target =>
      target.val == out.val && (copyBinders seed).any (fun i => i.val == inlet.val)
    | _ => false)

/-- A written application of one of the input slots can supply an
output leaf. This only enables a sound transport rule; it does not
identify the result slot with the receiver or its argument. -/
private def callbackResultSlot {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) (out : Fin n) : Bool :=
  es.any (fun e => match e with
    | .subCall receiver _ target =>
      target.val == out.val && (copyBinders seed).any (fun i => i.val == receiver.val)
    | _ => false)

private def materializedSlot {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) (slot : Fin n) : Bool :=
  projectedCopySlot es seed slot || callbackResultSlot es seed slot

private def eligibleCopy {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) : Bool :=
  let raw := seed.producer
  let leaves := authoredSlots false raw
  copyShapeAligned raw || ((leaves.any (materializedSlot es seed)) &&
    leaves.all (fun q => (copyBinders seed).any (fun i => i.val == q.val) || materializedSlot es seed q))

private def copyPressure {n : Nat} (es : List (Edge n)) (copySeeds : List (CopyOrigin n)) :
    List (Port n × Port n) :=
  copySeeds.flatMap (fun seed =>
    let raw := seed.producer
    if eligibleCopy es seed then copyFollow es (copyHeight raw) raw (neg seed.home) else [])

private def copyValue {n : Nat} (a : Assignment n) (seed : CopyOrigin n) : MonoTy :=
  seed.producer.subst a

private theorem copy_seed_valid {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (seed : CopyOrigin n) (read : copySeed b = some seed) (valid : Apply.Holds a b) :
    Accepts CastTable.empty (copyValue a seed) (a .demand seed.home) := by
  unfold copySeed at read
  split at read
  · rename_i producer home
    split at read
    · have same := Option.some.inj read
      subst seed
      exact valid
    · contradiction
  · contradiction

private theorem partial_graph_valid {n : Nat} (rows : List (Bound (Fin n))) (a : Assignment n)
    (closed : ∀ b ∈ rows, Apply.Holds a b) (es : List (Edge n)) (cs : List (CopyOrigin n))
    (prepared : partialPinGraph rows = some (es,cs)) :
    (∀ e ∈ es, Apply.Holds a e.bound) ∧
    ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home) := by
  induction rows generalizing es cs with
  | nil =>
    have eq : (([],[]) : List (Edge n) × List (CopyOrigin n)) = (es,cs) := Option.some.inj prepared
    cases eq
    simp
  | cons b bs ih =>
    have tail : ∀ row ∈ bs, Apply.Holds a row :=
      fun row h => closed row (List.mem_cons_of_mem _ h)
    cases got : partialPinGraph bs with
    | none => simp [partialPinGraph,got] at prepared
    | some data =>
      obtain ⟨prior,copies⟩ := data
      obtain ⟨typed,source⟩ := ih tail prior copies got
      cases parse : parseEdge b with
      | some e =>
        have eq : (e::prior,copies) = (es,cs) := by simpa [partialPinGraph,got,parse] using prepared
        cases eq
        refine ⟨?_,source⟩
        intro edge present
        refine (List.mem_cons.mp present).elim ?_ (typed edge)
        intro h
        subst edge
        exact (parse_edge_exact _ _ parse a).mpr (closed _ List.mem_cons_self)
      | none =>
        cases copy : copySeed b with
        | none => simp [partialPinGraph,got,parse,copy] at prepared
        | some seed =>
          have eq : (prior,seed::copies) = (es,cs) := by
            simpa [partialPinGraph,got,parse,copy] using prepared
          cases eq
          refine ⟨typed,?_⟩
          intro item present
          refine (List.mem_cons.mp present).elim ?_ (source item)
          intro h
          subst item
          exact copy_seed_valid a b seed copy (closed _ List.mem_cons_self)

/-- Stronger than the ordinary producer-arrival invariant: a symbolic
copy used as a lower can be projected at all cast tables. -/
private abbrev Carries {n : Nat} (a : Assignment n) (lower : MonoTy) (f : Port n) : Prop :=
  Arrives a f lower

private theorem relay_only_sound {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ es, Apply.Holds a e.bound) (lower : MonoTy)
    (pair : Port n × Port n) (used : pair ∈ relayOnly es) :
    Carries a lower pair.1 → Carries a lower pair.2 := by
  rcases List.mem_append.mp used with lifts | aliases
  · obtain ⟨i,_,rfl⟩ := List.mem_map.mp lifts
    intro fit
    apply FunctionOrder.subtype_of_probes
    intro c k q obs
    exact CastExtension.empty_accepts_extends _ _ fit c k q (good i c k q obs)
  · obtain ⟨row,existing,found⟩ := List.mem_filterMap.mp aliases
    cases row <;> try contradiction
    rename_i i j sign
    have same : (pos i,(j,sign)) = pair := Option.some.inj found
    subst pair
    have h := all _ existing
    cases sign
    · intro small c wanted holds
      exact small c wanted (h c wanted holds)
    · intro small
      exact small CastTable.empty _ h

/-- Transport the same lower along any chain of authored aliases,
including compatible demand-to-producer promotions. -/
private theorem relay_cone_valid {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ es, Apply.Holds a e.bound) (lower : MonoTy)
    (source target : Port n) (first : Carries a lower source)
    (inCone : target ∈ closePending (relayOnly es) [source]) :
    Carries a lower target := by
  apply pending_sound _ _ (Carries a lower) _ _ _ inCone
  · intro point started
    have equal : point = source := List.mem_singleton.mp started
    subst point
    exact first
  · exact relay_only_sound es a good all lower

/-- Cancellation reads the first visible field of the full authored row.
The comparison is at every cast table. -/
private theorem written_field_cancel (row : RecordTy Empty .producer) (label : Nat)
    (x y : MonoTy) (selected : CastExtension.fieldAt row label = some x)
    (fit : Subtype (.record row) (.record (.cons label y .nil))) : Subtype x y := by
  intro c d needed
  have result := fit c _ (wrap_demand c label y d needed)
  obtain ⟨value,found,holds⟩ := (RecordOrder.record_acceptance _ _ _).mp result
    label d (by simp [CastExtension.fieldAt])
  rw [selected] at found
  cases found
  exact holds

private theorem written_target_valid {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ es, Apply.Holds a e.bound)
    (label : Nat) (origin : Port n) (next : Fin n) (row : RecordTy Empty .producer) (value : MonoTy)
    (visible : CastExtension.fieldAt row label = some value)
    (lower : Carries a (.record row) origin)
    (written : next ∈ singleFieldTargets es origin label) : Subtype value (a .producer next) := by
  obtain ⟨row,authored,hit⟩ := List.mem_filterMap.mp written
  cases row <;> try contradiction
  rename_i atSlot field dst
  by_cases sameLabel : field = label
  · subst field
    by_cases reached : containsPoint
        (closePending (relayOnly es) [origin]) (pos atSlot) = true
    · have eq : dst = next := by simpa [reached] using hit
      subst dst
      have moves : Subtype (.record row) (a .producer atSlot) :=
        relay_cone_valid es a good all _ origin (pos atSlot) lower
          ((containsPoint_iff _ _).mp reached)
      have projection : Subtype (a .producer atSlot)
          (.record (.cons label (a .producer next) .nil)) := all _ authored
      exact written_field_cancel row label _ _ visible (fun c d h => moves c d (projection c d h))
    · simp [reached] at hit
  · simp [sameLabel] at hit


private theorem copied_call_subtype {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ es, Apply.Holds a e.bound)
    (point : Port n) (input output : Fin n) (d : Demand) (r : MonoTy)
    (lower : Carries a (.arrow d r) point)
    (found : (input,output) ∈ copyCallSites es point) :
    Subtype (.arrow d r) (.arrow (a .demand input) (a .producer output)) := by
  obtain ⟨row,written,hit⟩ := List.mem_filterMap.mp found
  cases row <;> try contradiction
  rename_i caller arg out
  by_cases reached : containsPoint
      (closePending (relayOnly es) [point]) (pos caller) = true
  · have eq : (arg,out) = (input,output) := by simpa [reached] using hit
    cases eq
    have atCaller := relay_cone_valid es a good all (.arrow d r) point (pos caller) lower
      ((containsPoint_iff _ _).mp reached)
    have used : Subtype (a .producer caller) (.arrow (a .demand _) (a .producer _)) := all _ written
    exact fun c test holds => atCaller c test (used c test holds)
  · simp [reached] at hit

private theorem copy_union_both {n : Nat} (a : Assignment n) (origin : Port n)
    (l r : MonoTy) (lower : Carries a (.union l r) origin) :
    Carries a l origin ∧ Carries a r origin := by
  obtain ⟨place,dir⟩ := origin
  cases dir with
  | true => exact (Order.accepts_union_iff _ _ _ _).mp lower
  | false =>
    exact ⟨fun c q holds => ((Order.accepts_union_iff _ _ _ _).mp (lower c q holds)).1,
      fun c q holds => ((Order.accepts_union_iff _ _ _ _).mp (lower c q holds)).2⟩


/-- Retain the semantic lower at each producer step of the matched walk.
This covers any interleaving of variable transport, calls and projections. -/
private theorem copy_follow_valid {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (all : ∀ e ∈ es, Apply.Holds a e.bound)
    (fuel : Nat) (raw : Ty (Fin n) .producer) (origin : Port n)
    (lower : Carries a (raw.subst a) origin)
    (arc : Port n × Port n) (found : arc ∈ copyFollow es fuel raw origin)
    (t : MonoTy) : Arrives a arc.1 t → Arrives a arc.2 t := by
  induction fuel generalizing raw origin with
  | zero => simp [copyFollow] at found
  | succ steps ih =>
    cases raw with
    | arrow demand result =>
      obtain ⟨⟨input,output⟩,site,more⟩ := List.mem_flatMap.mp
        (by simpa only [copyFollow] using found)
      have compared := copied_call_subtype es a good all origin input output
        (demand.subst a) (result.subst a) lower site
      rcases List.mem_append.mp more with incoming | outgoing
      · obtain ⟨q,member,rfl⟩ := List.mem_map.mp incoming
        intro arrival
        exact demand_slot_necessary a CastTable.empty demand t q member
          (FunctionOrder.sub_arrow_accepts_argument compared arrival)
      · exact ih result (pos output) (FunctionOrder.sub_arrow_result compared) outgoing
    | union left right =>
      have separated : arc ∈ copyFollow es steps left origin ∨ arc ∈ copyFollow es steps right origin :=
        List.mem_append.mp (by simpa only [copyFollow] using found)
      have both := copy_union_both a origin (left.subst a) (right.subst a) lower
      exact separated.elim (fun first => ih left origin both.1 first)
        (fun second => ih right origin both.2 second)
    | record row =>
      obtain ⟨⟨label,value⟩,visible,lanes⟩ := List.mem_flatMap.mp
        (by simpa only [copyFollow] using found)
      obtain ⟨dst,actual,more⟩ := List.mem_flatMap.mp lanes
      have selected := written_field_subst a label row value (visible_field_lookup row label value visible)
      have next := written_target_valid es a good all label origin dst (row.subst a)
        (value.subst a) selected lower actual
      exact ih value (pos dst) next more
    | param q =>
      obtain ⟨out,dir⟩ := origin
      cases dir with
      | true => simp [copyFollow] at found
      | false =>
        have eq : arc = (pos q,pos out) := List.mem_singleton.mp (by simpa only [copyFollow] using found)
        subst arc
        exact fun h c d seen => h c d (lower c d seen)
    | _ => simp [copyFollow] at found

private theorem copy_pressure_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (all : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (arc : Port n × Port n) (arrived : arc ∈ copyPressure es cs)
    (t : MonoTy) : Arrives a arc.1 t → Arrives a arc.2 t := by
  obtain ⟨seed,present,steps⟩ := List.mem_flatMap.mp arrived
  by_cases eligible : eligibleCopy es seed = true
  · exact copy_follow_valid es a good all (copyHeight seed.producer)
      seed.producer (neg seed.home) (copies _ present) arc
      (by simpa [eligible] using steps) t
  · simp [eligible] at steps

#print axioms written_field_cancel
#print axioms demand_slot_necessary
#print axioms copy_follow_valid
#print axioms copy_pressure_valid

private def callbackArgument {n : Nat} (seed : CopyOrigin n) : CallArgument n :=
  ⟨seed.producer⟩

private def admittedArgument {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) (slot : Fin n) : Bool :=
  let aliases := relayOnly es
  containsPoint (closePending aliases [neg seed.home]) (neg slot)

private def suppliedToCall {n : Nat} (es : List (Edge n)) (seed : CopyOrigin n) : List (Fin n × Fin n) :=
  es.filterMap (fun edge => match edge with
    | .subCall fn arg _ => if admittedArgument es seed arg then some (fn,arg) else none
    | _ => none)

private def callbackTransitions {n : Nat} (es : List (Edge n)) (copies : List (CopyOrigin n)) : List (Change n) :=
  copies.flatMap (fun seed =>
    (suppliedToCall es seed).flatMap (fun (fn,_) =>
      (sourceCodes es).flatMap (fun src => match src with
        | .arrow demand output =>
          (lowerPoints (callbackArgument seed) demand).map
            (fun (i,t) => ((pos fn,.arrow demand output),(neg i,t)))
        | _ => [])))

private theorem actual_callback_requirement {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (seed : CopyOrigin n) (original : Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (fn arg : Fin n) (used : (fn,arg) ∈ suppliedToCall es seed)
    (input : Demand) (output : MonoTy) (callee : Subtype (.arrow input output) (a .producer fn)) :
    Accepts CastTable.empty ((callbackArgument seed).value a) input := by
  obtain ⟨edge,present,hit⟩ := List.mem_filterMap.mp used
  cases edge <;> try contradiction
  rename_i realFn realArg result
  by_cases moved : admittedArgument es seed realArg = true
  · have same : (realFn,realArg) = (fn,arg) := by simpa [moved] using hit
    cases same
    have expected : Subtype (a .producer fn) (.arrow (a .demand arg) (a .producer result)) :=
      typed _ present
    have reached : neg arg ∈ closePending (relayOnly es) [neg seed.home] :=
      (containsPoint_iff _ _).mp moved
    have known : Accepts CastTable.empty ((callbackArgument seed).value a) (a .demand arg) :=
      relay_cone_valid es a good typed (copyValue a seed) (neg seed.home) (neg arg) original reached
    exact FunctionOrder.sub_arrow_accepts_argument (fun c d pass => callee c d (expected c d pass)) known
  · simp [moved] at hit

private theorem callback_transition_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (arc : Change n) (selected : arc ∈ callbackTransitions es cs) :
    Arrives a arc.1.1 arc.1.2 → Arrives a arc.2.1 arc.2.2 := by
  obtain ⟨seed,there,routes⟩ := List.mem_flatMap.mp selected
  obtain ⟨⟨fn,arg⟩,used,candidates⟩ := List.mem_flatMap.mp routes
  obtain ⟨src,_sourceKnown,arcs⟩ := List.mem_flatMap.mp candidates
  cases src <;> try contradiction
  rename_i input output
  obtain ⟨⟨slot,lower⟩,emitted,rfl⟩ := List.mem_map.mp arcs
  intro callee
  have demand := actual_callback_requirement es a good typed seed (copies seed there) fn arg used
    input output callee
  obtain ⟨plan,built,belongs⟩ := (lower_points_iff _ _ _).mp emitted
  obtain ⟨actual,eq,checks⟩ := (compile_arg_exact a (callbackArgument seed) input).mpr demand
  have same := Option.some.inj (built.symm.trans eq)
  subst actual
  exact checks (.lower slot lower) belongs

#print axioms callback_transition_valid

private def hintedTransitions {n : Nat} (es : List (Edge n)) (copies : List (CopyOrigin n)) : List (Change n) :=
  let flow := copyPressure es copies
  let proposals := (sourceCodes es).flatMap (fun t => flow.map (fun (i,j) => ((i,t),(j,t))))
  graphTransitions es ++ proposals ++ callbackTransitions es copies

private def hintedPoints {n : Nat} (es : List (Edge n)) (copies : List (CopyOrigin n)) : List (Point n) :=
  let arcs := hintedTransitions es copies
  closePending arcs (seedPoints es)

private theorem source_codes_mono {n : Nat} (es more : List (Edge n)) (le : es ⊆ more) :
    sourceCodes es ⊆ sourceCodes more := by
  intro t here
  obtain ⟨⟨⟨i,sign⟩,lower⟩,present,sub⟩ := List.mem_flatMap.mp (List.mem_eraseDups.mp here)
  exact List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨_,(seed_points_iff _ _ _ _).mpr
    (le ((seed_points_iff _ _ _ _).mp present)),sub⟩)

private theorem graph_transitions_mono {n : Nat} (es more : List (Edge n)) (le : es ⊆ more) :
    graphTransitions es ⊆ graphTransitions more := by
  intro arc inGraph
  obtain ⟨t,inPool,defined⟩ := List.mem_flatMap.mp inGraph
  refine List.mem_flatMap.mpr ⟨t,source_codes_mono es more le inPool,?_⟩
  rcases List.mem_append.mp defined with written | localArcs
  · obtain ⟨e,used,move⟩ := List.mem_flatMap.mp written
    exact List.mem_append_left _ (List.mem_flatMap.mpr ⟨e,le used,move⟩)
  · exact List.mem_append_right _ localArcs

private theorem standard_arc_valid {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (arc : Change n) (fromGraph : arc ∈ graphTransitions es) :
    Arrives a arc.1.1 arc.1.2 → Arrives a arc.2.1 arc.2.2 := by
  obtain ⟨⟨⟨i,sign⟩,src⟩,dest⟩ := arc
  intro incoming
  let seed := Edge.seed i src sign
  have readable : Apply.Holds a seed.bound := by
    cases sign
    · change Subtype ((MonomorphicCtor.liftClosed src).subst a) (a .producer i)
      rw [MonomorphicCtor.subst_lift_closed]
      exact incoming
    · change Accepts CastTable.empty ((MonomorphicCtor.liftClosed src).subst a) (a .demand i)
      rw [MonomorphicCtor.subst_lift_closed]
      exact incoming
  have preserves : ∀ e ∈ seed::es, Apply.Holds a e.bound := by
    intro e has
    exact (List.mem_cons.mp has).elim (fun h => h ▸ readable) (typed e)
  have included : (((i,sign),src),dest) ∈ graphTransitions (seed::es) :=
    graph_transitions_mono es _ (fun _ h => List.mem_cons_of_mem _ h) fromGraph
  exact reach_valid _ a good preserves _ _
    (graph_transition_sound _ _ included (.seed List.mem_cons_self))

private theorem hinted_arc_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (arc : Change n) (written : arc ∈ hintedTransitions es cs) :
    Arrives a arc.1.1 arc.1.2 → Arrives a arc.2.1 arc.2.2 := by
  intro yes
  rcases List.mem_append.mp written with prior | viaCallback
  · rcases List.mem_append.mp prior with ordinary | additional
    · exact standard_arc_valid es a good typed arc ordinary yes
    · obtain ⟨v,_,source⟩ := List.mem_flatMap.mp additional
      obtain ⟨⟨i,j⟩,moved,rfl⟩ := List.mem_map.mp source
      exact copy_pressure_valid es cs a good typed copies (i,j) moved v yes
  · exact callback_transition_valid es cs a good typed copies arc viaCallback yes


private theorem hinted_points_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (point : Point n) (inTrace : point ∈ hintedPoints es cs) :
    Arrives a point.1 point.2 := by
  apply pending_sound _ _ (fun p : Point n => Arrives a p.1 p.2) _ _ _ inTrace
  · rintro ⟨⟨i,sign⟩,t⟩ written
    exact reach_valid es a good typed _ _ (.seed ((seed_points_iff es i sign t).mp written))
  · exact hinted_arc_valid es cs a good typed copies

private theorem point_of_trace {n : Nat} (points : List (Point n)) (i : Port n) (t : MonoTy)
    (seen : t ∈ arrivalsAt points i) : (i,t) ∈ points := by
  obtain ⟨⟨slot,prior⟩,listed,found⟩ := List.mem_filterMap.mp seen
  by_cases same : slot = i
  · subst slot
    have eq : prior = t := by simpa using found
    subst prior
    exact listed
  · simp [same] at found

private def checkSubtypeInputs (inputs : List MonoTy) : {p : Polarity} → Ty Empty p → Bool
  | _, .never => true
  | _, .union l r => checkSubtypeInputs inputs l && checkSubtypeInputs inputs r
  | .producer, .arrow d _ => inputs.all (fun t => GroundCheck.accepts t d)
  | _, _ => false
termination_by structural _ t => t

private theorem subcall_inputs_necessary (inputs : List MonoTy) (src : MonoTy)
    (need : Demand) (out : MonoTy) (caller : Subtype src (.arrow need out))
    (arguments : ∀ t ∈ inputs, Accepts CastTable.empty t need) :
    checkSubtypeInputs inputs src = true := by
  have go : ∀ cap (s : MonoTy), GroundCheck.nodeCount s < cap →
      Subtype s (.arrow need out) → checkSubtypeInputs inputs s = true := by
    intro cap
    induction cap with
    | zero => intro _ bad; omega
    | succ cap ih =>
      intro s size subtype
      cases s with
      | never => rfl
      | union l r =>
        have small : 1+GroundCheck.nodeCount l+GroundCheck.nodeCount r < cap+1 := size
        have left : Subtype l (.arrow need out) := fun c d seen =>
          ((Order.accepts_union_iff _ _ _ _).mp (subtype c d seen)).1
        have right : Subtype r (.arrow need out) := fun c d seen =>
          ((Order.accepts_union_iff _ _ _ _).mp (subtype c d seen)).2
        simp only [checkSubtypeInputs,ih l (by omega) left,ih r (by omega) right,Bool.and_self]
      | arrow d r =>
        apply List.all_eq_true.mpr
        intro t seen
        exact (GroundCheck.accepts_iff _ _).mpr
          (FunctionOrder.sub_arrow_accepts_argument subtype (arguments t seen))
      | param nothing => exact nomatch nothing
      | _ =>
        have valid : Accepts CastTable.empty (.arrow need out) (.arrow .never .any) :=
          FunctionOrder.arrow_accepts_intro _ _ _ _ _
            (Order.never_accepts_all_demands _ _) (FunctionOrder.acceptsAny _ _)
        exact False.elim (subtype CastTable.empty _ valid 0 (.call .never .trivial) ⟨True.intro,True.intro⟩)
  exact go (GroundCheck.nodeCount src+1) src (by omega) caller

private def necessaryPressure {n : Nat} (points : List (Point n)) : Edge n → Bool
  | .limit i need => (arrivalsAt points (pos i)).all (fun t => GroundCheck.accepts t need)
  | .subCall i k _ => (arrivalsAt points (pos i)).all (checkSubtypeInputs (arrivalsAt points (neg k)))
  | _ => true

private theorem verified_trace_pressure {n : Nat} (a : Assignment n) (es : List (Edge n))
    (points : List (Point n)) (valid : ∀ e ∈ es, Apply.Holds a e.bound)
    (arrivals : ∀ i t, t ∈ arrivalsAt points i → Arrives a i t) :
    es.all (necessaryPressure points) = true := by
  apply List.all_eq_true.mpr
  intro edge present
  cases edge with
  | limit i d =>
    have required := valid _ present
    change Accepts CastTable.empty (a .producer i) ((MonomorphicCtor.liftClosed d).subst a) at required
    rw [MonomorphicCtor.subst_lift_closed] at required
    apply List.all_eq_true.mpr
    intro t inList
    exact (GroundCheck.accepts_iff _ _).mpr (arrivals (pos i) t inList CastTable.empty _ required)
  | subCall i k j =>
    have required := valid _ present
    change Subtype (a .producer i) (.arrow (a .demand k) (a .producer j)) at required
    apply List.all_eq_true.mpr
    intro t inList
    exact subcall_inputs_necessary _ t (a .demand k) (a .producer j)
      (fun c d approved => arrivals (pos i) t inList c d (required c d approved))
      (fun x used => arrivals (neg k) x used)
  | _ => rfl

private theorem assignment_passes_pressure {n : Nat} (a : Assignment n) (es : List (Edge n))
    (cs : List (CopyOrigin n)) (good : Intro.Compatible a)
    (valid : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home)) :
    es.all (necessaryPressure (hintedPoints es cs)) = true := by
  have arrivals (i : Port n) (t : MonoTy)
      (seen : t ∈ arrivalsAt (hintedPoints es cs) i) : Arrives a i t :=
    hinted_points_valid es cs a good valid copies (i,t) (point_of_trace _ _ _ seen)
  exact verified_trace_pressure a es (hintedPoints es cs) valid arrivals

private theorem model_passes_pressure (s : Scheme) (es : List (Edge s.parameters))
    (cs : List (CopyOrigin s.parameters))
    (read : partialPinGraph s.bounds = some (es,cs)) (model : ∃ t, s.Instance t) :
    es.all (necessaryPressure (hintedPoints es cs)) = true := by
  obtain ⟨_,a,good,kept,_⟩ := model
  have raw (b : Bound (Fin s.parameters)) (written : b ∈ s.bounds) : Apply.Holds a b := by
    cases b <;> exact kept _ written
  obtain ⟨valid,copies⟩ := partial_graph_valid s.bounds a raw es cs read
  exact assignment_passes_pressure a es cs good valid copies

#print axioms model_passes_pressure


private def callbackCheck {n : Nat} (points : List (Point n)) : ArgCheck n → Bool
  | .ground term demand => GroundCheck.accepts term demand
  | .upper slot demand =>
      (arrivalsAt points (pos slot)).all (fun t => GroundCheck.accepts t demand)
  | .lower _ _ => true

private def callbackPressure {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (points : List (Point n)) : Bool :=
  cs.all (fun seed =>
    (suppliedToCall es seed).all (fun (f,_) =>
      (arrivalsAt points (pos f)).all (fun closed =>
        match closed with
        | .arrow demand _ =>
          match compileArg (callbackArgument seed) demand with
          | some plan => plan.all (callbackCheck points)
          | none => true
        | _ => true)))

/-- A closed callback's written demands on a symbolic argument may
refute a model only when a concrete necessary lower violates them. -/
private theorem verified_trace_callback {n : Nat} (a : Assignment n) (es : List (Edge n))
    (cs : List (CopyOrigin n)) (points : List (Point n)) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (arriving : ∀ i t, t ∈ arrivalsAt points i → Arrives a i t) :
    callbackPressure es cs points = true := by
  unfold callbackPressure
  apply List.all_eq_true.mpr
  intro seed present
  apply List.all_eq_true.mpr
  rintro ⟨fn,arg⟩ used
  apply List.all_eq_true.mpr
  intro callee carried
  cases callee with
  | arrow need value =>
    cases built : compileArg (callbackArgument seed) need with
    | none => simp [built]
    | some plan =>
      have exactNeed := actual_callback_requirement es a good typed seed (copies seed present)
        fn arg used need value (arriving (pos fn) (.arrow need value) carried)
      obtain ⟨actual,known,checks⟩ := (compile_arg_exact a (callbackArgument seed) need).mpr exactNeed
      have same := Option.some.inj (built.symm.trans known)
      subst actual
      simp only [built,List.all_eq_true]
      intro check included
      have holds := checks check included
      cases check with
      | ground x d => exact (GroundCheck.accepts_iff _ _).mpr holds
      | lower i t => rfl
      | upper i d =>
        apply List.all_eq_true.mpr
        intro t found
        exact (GroundCheck.accepts_iff _ _).mpr (arriving (pos i) t found CastTable.empty d holds)
  | _ => rfl

private theorem assignment_passes_callback_pressure {n : Nat} (a : Assignment n) (es : List (Edge n))
    (cs : List (CopyOrigin n)) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home)) :
    callbackPressure es cs (hintedPoints es cs) = true := by
  let points := hintedPoints es cs
  have arriving (i : Port n) (t : MonoTy)
      (seen : t ∈ arrivalsAt points i) : Arrives a i t :=
    hinted_points_valid es cs a good typed copies (i,t) (point_of_trace _ _ _ seen)
  exact verified_trace_callback a es cs points good typed copies arriving

private theorem model_passes_callback_pressure (s : Scheme) (es : List (Edge s.parameters))
    (cs : List (CopyOrigin s.parameters))
    (parsed : partialPinGraph s.bounds = some (es,cs)) (model : ∃ t, s.Instance t) :
    callbackPressure es cs (hintedPoints es cs) = true := by
  obtain ⟨_,a,good,kept,_⟩ := model
  have raw (b : Bound (Fin s.parameters)) (written : b ∈ s.bounds) : Apply.Holds a b := by
    cases b <;> exact kept _ written
  obtain ⟨typed,copies⟩ := partial_graph_valid s.bounds a raw es cs parsed
  exact assignment_passes_callback_pressure a es cs good typed copies

private def allCopyPressures {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (points : List (Point n)) : Bool :=
  es.all (necessaryPressure points) && callbackPressure es cs points

private theorem all_pressures_hold_in_models (s : Scheme) (es : List (Edge s.parameters))
    (cs : List (CopyOrigin s.parameters))
    (parsed : partialPinGraph s.bounds = some (es,cs)) (model : ∃ t, s.Instance t) :
    allCopyPressures es cs (hintedPoints es cs) = true :=
  Bool.and_eq_true_iff.mpr
    ⟨model_passes_pressure _ _ _ parsed model,model_passes_callback_pressure _ _ _ parsed model⟩

#print axioms model_passes_callback_pressure

private def basePins {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n)) (points : List (Point n)) :
    Fin n → Option ClosedCallDomain :=
  fun i =>
    if cs.any (fun seed =>
      let raw := seed.producer
      !copyShapeAligned raw && eligibleCopy es seed && materializedSlot es seed i &&
        (authoredSlots false raw).any (fun q => q.val == i.val)) then
      some (chosen (arrivalsAt points (neg i) ++ arrivalsAt points (pos i)))
    else if cs.any (fun seed => (copyBinders seed).any (fun binder => binder.val == i.val)) then
      some (chosen (arrivalsAt points (neg i)))
    else none


/-- Reify every symbolic lower admitted to this actual argument, not
only the first. Joining supported forms preserves both sides of a case.
The independently checked instantiated packet still certifies a witness. -/
private def choosePins {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n)) (points : List (Point n)) :
    Fin n → Option ClosedCallDomain :=
  let picked := basePins es cs points
  fun i => match picked i with
    | some ready => some ready
    | none =>
      let forms := cs.filterMap (fun seed =>
        if seed.home.val == i.val && !(suppliedToCall es seed).isEmpty then
          let raw := (callbackArgument seed).written
          CloseWrittenType.close (raw.subst (pinType picked))
        else none)
      match forms with
      | [] => none
      | available =>
        some (chosen ((available ++ arrivalsAt points (neg i) ++ arrivalsAt points (pos i)).eraseDups))

/-- Substitution can turn an actual projection into an entirely closed
width comparison. Erase it only after checking the first written field. -/
private def checkedWidthPair : MonoTy → MonoTy → Bool
  | .record fields, .record (.cons label value .nil) =>
    decide (CastExtension.fieldAt fields label = some value)
  | _,_ => false

private theorem checked_width_pair_subtype (source target : MonoTy)
    (checked : checkedWidthPair source target = true) : Subtype source target := by
  cases source with
  | record fields =>
    cases target with
    | record row =>
      cases row with
      | nil => simp [checkedWidthPair] at checked
      | cons label value tail =>
        cases tail with
        | nil =>
          exact RecordOrder.singletonProjection fields label value (of_decide_eq_true checked)
        | cons => simp [checkedWidthPair] at checked
    | _ => simp [checkedWidthPair] at checked
  | _ => simp [checkedWidthPair] at checked

private def checkedClosedRow {n : Nat} : Bound (Fin n) → Bool
  | .subtype source target =>
    match CloseWrittenType.close source, CloseWrittenType.close target with
    | some left, some right => checkedWidthPair left right || SubtypeWitness.check left right
    | _,_ => false
  | .accepts source target =>
    match CloseWrittenType.close source, CloseWrittenType.close target with
    | some left, some right => GroundCheck.accepts left right
    | _,_ => false

private theorem checked_closed_row_holds {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (checked : checkedClosedRow b = true) : Apply.Holds a b := by
  cases b with
  | accepts source target =>
    cases src : CloseWrittenType.close source with
    | none => simp [checkedClosedRow,src] at checked
    | some left =>
      cases dst : CloseWrittenType.close target with
      | none => simp [checkedClosedRow,src,dst] at checked
      | some right =>
        change Accepts CastTable.empty (source.subst a) (target.subst a)
        rw [CloseWrittenType.closed_subst source left src a,CloseWrittenType.closed_subst target right dst a]
        exact (GroundCheck.accepts_iff _ _).mp
          (by simpa only [checkedClosedRow,src,dst] using checked)
  | subtype source target =>
    cases src : CloseWrittenType.close source with
    | none => simp [checkedClosedRow,src] at checked
    | some left =>
      cases dst : CloseWrittenType.close target with
      | none => simp [checkedClosedRow,src,dst] at checked
      | some right =>
        change Subtype (source.subst a) (target.subst a)
        rw [CloseWrittenType.closed_subst source left src a,CloseWrittenType.closed_subst target right dst a]
        rcases Bool.or_eq_true_iff.mp (by simpa only [checkedClosedRow,src,dst] using checked) with narrow | general
        · exact checked_width_pair_subtype left right narrow
        · exact SubtypeWitness.check_sound left right general

private def withoutCertifiedClosedRows (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.filter (fun b => !checkedClosedRow b),s.body⟩

private theorem put_certified_rows_back (s : Scheme) (t : MonoTy)
    (model : (withoutCertifiedClosedRows s).Instance t) : s.Instance t := by
  obtain ⟨a,compatible,kept,output⟩ := model
  change Assignment s.parameters at a
  refine ⟨a,compatible,?_,output⟩
  intro b authored
  by_cases checked : checkedClosedRow b = true
  · cases b <;> exact checked_closed_row_holds a _ checked
  · have stays : b ∈ (withoutCertifiedClosedRows s).bounds := by
      apply List.mem_filter.mpr
      exact ⟨authored,by simp [checked]⟩
    cases b <;> exact kept _ stays

#print axioms put_certified_rows_back

private def copyDecision (s : Scheme) : Option Bool := do
  let (es,cs) ← partialPinGraph s.bounds
  if (copyPressure es cs).isEmpty then none else
    let points := hintedPoints es cs
    if !(allCopyPressures es cs points) then some false
    else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s (choosePins es cs points))) == some true then some true else none

private theorem copy_decision_exact (s : Scheme) (answer : Bool)
    (verified : copyDecision s = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  cases prepared : partialPinGraph s.bounds with
  | none => simp [copyDecision,prepared] at verified
  | some pair =>
    obtain ⟨es,cs⟩ := pair
    have run : (if (copyPressure es cs).isEmpty then none else
        let points := hintedPoints es cs
        if !(allCopyPressures es cs points) then some false
        else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s (choosePins es cs points))) == some true then some true else none)
        = some answer := by
      unfold copyDecision at verified
      rw [prepared] at verified
      exact verified
    by_cases empty : (copyPressure es cs).isEmpty = true
    · rw [ite_eq_left empty] at run
      contradiction
    · rw [ite_eq_right empty] at run
      dsimp only at run
      by_cases observed : allCopyPressures es cs (hintedPoints es cs) = true
      · rw [observed] at run
        simp only [Bool.not_true, Bool.false_eq_true, ite_false] at run
        by_cases exactCheck : decideOpenPacket (withoutCertifiedClosedRows (pinScheme s (choosePins es cs (hintedPoints es cs)))) = some true
        · have same : true = answer := by simpa [exactCheck] using run
          subst answer
          obtain ⟨t,model⟩ := (decide_open_packet_exact _ true exactCheck).mp rfl
          exact ⟨fun _ => ⟨t,pinned_instance_lifts s _ t (put_certified_rows_back _ _ model)⟩,fun _ => rfl⟩
        · rw [ite_eq_right (by simpa only [beq_iff_eq] using exactCheck)] at run
          contradiction
      · have fails : allCopyPressures es cs (hintedPoints es cs) = false := by
          cases h : allCopyPressures es cs (hintedPoints es cs)
          · rfl
          · exact False.elim (observed h)
        have same : false = answer := by simpa [fails] using run
        subst answer
        exact ⟨fun impossible => by contradiction,fun model =>
          False.elim (observed (all_pressures_hold_in_models s es cs prepared model))⟩

#print axioms pinned_instance_lifts
#print axioms copy_decision_exact

/-- The lower bound is on the producer port, never on its other, demand port. -/
private structure RecordOrigin (n : Nat) where
  home : Fin n
  row : RecordTy (Fin n) .producer

private def recordOrigin {n : Nat} : Bound (Fin n) → Option (RecordOrigin n)
  | .subtype (.record row) (.param i) =>
    if copyCandidate (.record row) then some ⟨i,row⟩ else none
  | _ => none

private theorem record_origin_valid {n : Nat} (a : Assignment n) (bounds : List (Bound (Fin n)))
    (all : ∀ b ∈ bounds, Apply.Holds a b) (o : RecordOrigin n)
    (seen : o ∈ bounds.filterMap recordOrigin) :
    Subtype (.record (o.row.subst a)) (a .producer o.home) := by
  obtain ⟨row,found,parsed⟩ := List.mem_filterMap.mp seen
  have holds := all _ found
  unfold recordOrigin at parsed
  split at parsed
  · split at parsed
    · obtain rfl := Option.some.inj parsed
      exact holds
    · contradiction
  · contradiction

private structure FieldPass (n : Nat) where
  root : RecordOrigin n
  selected : Ty (Fin n) .producer
  atField : Fin n
  argument : Fin n

private def FieldPass.asCopy {n : Nat} (x : FieldPass n) : CopyOrigin n :=
  ⟨x.argument,x.selected⟩

private def usedArgument {n : Nat} (es : List (Edge n)) (slot : Fin n) : Bool :=
  es.any (fun e => match e with | .subCall _ k _ => k.val == slot.val | _ => false)

private def writtenPasses {n : Nat} (es : List (Edge n)) (o : RecordOrigin n) : List (FieldPass n) :=
  (visibleFields o.row).flatMap (fun (label,selected) =>
    match selected with
    | .arrow .. =>
      (singleFieldTargets es (pos o.home) label).flatMap (fun dest =>
        es.filterMap (fun e => match e with
          | .relay inputSlot into true =>
            if inputSlot.val == dest.val && usedArgument es into then some ⟨o,selected,dest,into⟩ else none
          | _ => none))
    | _ => [])

private theorem written_pass_valid {n : Nat} (es : List (Edge n)) (a : Assignment n)
    (good : Intro.Compatible a) (original : ∀ e ∈ es, Apply.Holds a e.bound)
    (o : RecordOrigin n) (arrived : Subtype (.record (o.row.subst a)) (a .producer o.home))
    (p : FieldPass n) (seen : p ∈ writtenPasses es o) :
    Accepts CastTable.empty (copyValue a p.asCopy) (a .demand p.argument) := by
  obtain ⟨⟨label,selected⟩,visible,paths⟩ := List.mem_flatMap.mp seen
  cases selected <;> try contradiction
  rename_i input output
  obtain ⟨dest,projected,relays⟩ := List.mem_flatMap.mp paths
  obtain ⟨edge,used,selected⟩ := List.mem_filterMap.mp relays
  cases edge <;> try contradiction
  rename_i inputSlot into polarity
  cases polarity <;> try contradiction
  by_cases yes : (inputSlot.val == dest.val && usedArgument es into) = true
  · have eq : (⟨o,.arrow input output,dest,into⟩ : FieldPass n) = p := by
      simpa only [yes,ite_true,Option.some.injEq] using selected
    subst p
    have same : inputSlot = dest := Fin.ext (beq_iff_eq.mp (Bool.and_eq_true_iff.mp yes).1)
    subst inputSlot
    have labelUsed := written_field_subst a label o.row _ (visible_field_lookup o.row label _ visible)
    have there := written_target_valid es a good original label (pos o.home) dest
      (o.row.subst a) ((Ty.arrow input output).subst a) labelUsed arrived projected
    exact there CastTable.empty _ (original _ used)
  · simp only [yes] at selected
    contradiction

private def projectedPins {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (paths : List (FieldPass n)) (points : List (Point n)) : Fin n → Option ClosedCallDomain :=
  let ordinary := choosePins es cs points
  let base := basePins es cs points
  fun i =>
    match ordinary i with
    | some result => some result
    | none =>
      let forms := paths.filterMap (fun p =>
        if p.root.home.val == i.val then CloseWrittenType.close ((Ty.record p.root.row).subst (pinType base))
        else if p.atField.val == i.val then CloseWrittenType.close (p.selected.subst (pinType base))
        else none)
      match forms with
      | [] => none
      | available =>
        some (chosen ((available ++ arrivalsAt points (neg i) ++ arrivalsAt points (pos i)).eraseDups))

private def projectedDecision (s : Scheme) : Option Bool := do
  let origins := s.bounds.filterMap recordOrigin
  if origins.isEmpty then none else
    let (es,old) ← partialPinGraph (s.bounds.filter (fun b => (recordOrigin b).isNone))
    let paths := origins.flatMap (writtenPasses es)
    if paths.isEmpty then none else
      let cs := old ++ paths.map FieldPass.asCopy
      let points := hintedPoints es cs
      if !(allCopyPressures es cs points) then some false
      else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s (projectedPins es cs paths points))) == some true
        then some true else none

private theorem projected_decision_exact (s : Scheme) (answer : Bool)
    (verified : projectedDecision s = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  let origins := s.bounds.filterMap recordOrigin
  let rows := s.bounds.filter (fun b => (recordOrigin b).isNone)
  change (if origins.isEmpty then none else do
    let (es,old) ← partialPinGraph rows
    let paths := origins.flatMap (writtenPasses es)
    if paths.isEmpty then none else
      let cs := old ++ paths.map FieldPass.asCopy
      let points := hintedPoints es cs
      if !(allCopyPressures es cs points) then some false
      else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s (projectedPins es cs paths points))) == some true
        then some true else none) = some answer at verified
  by_cases present : origins.isEmpty = true
  · simp [present] at verified
  rw [ite_eq_right present] at verified
  cases parse : partialPinGraph rows with
  | none => simp [parse] at verified
  | some graph =>
    obtain ⟨es,old⟩ := graph
    let paths := origins.flatMap (writtenPasses es)
    let cs := old ++ paths.map FieldPass.asCopy
    let points := hintedPoints es cs
    let pin := projectedPins es cs paths points
    rw [parse] at verified
    change (if paths.isEmpty then none else
      if !(allCopyPressures es cs points) then some false
      else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s pin)) == some true
        then some true else none) = some answer at verified
    by_cases pathsExist : paths.isEmpty = true
    · simp [pathsExist] at verified
    rw [ite_eq_right pathsExist] at verified
    have run := verified
    by_cases pressure : allCopyPressures es cs points = true
    · simp only [pressure,Bool.not_true,Bool.false_eq_true,ite_false] at run
      by_cases candidate : decideOpenPacket (withoutCertifiedClosedRows (pinScheme s pin)) = some true
      · have same : true = answer := by simpa [candidate] using run
        subst answer
        obtain ⟨t,witness⟩ := (decide_open_packet_exact _ true candidate).mp rfl
        exact ⟨fun _ => ⟨t,pinned_instance_lifts s pin t (put_certified_rows_back _ _ witness)⟩,fun _ => rfl⟩
      · simp [candidate] at run
    · have fails : allCopyPressures es cs points = false := by
        cases h : allCopyPressures es cs points
        · rfl
        · exact False.elim (pressure h)
      have same : false = answer := by simpa [fails] using run
      subst answer
      refine ⟨fun impossible => by contradiction,?_⟩
      intro model
      obtain ⟨_,a,good,kept,_⟩ := model
      have all (b : Bound (Fin s.parameters)) (used : b ∈ s.bounds) : Apply.Holds a b := by
        cases b <;> exact kept _ used
      obtain ⟨typed,retained⟩ := partial_graph_valid rows a
        (fun b used => all b (List.mem_filter.mp used).1) es old parse
      have copies (seed : CopyOrigin s.parameters) (used : seed ∈ cs) :
          Accepts CastTable.empty (copyValue a seed) (a .demand seed.home) := by
        rcases List.mem_append.mp used with prior | found
        · exact retained _ prior
        obtain ⟨p,there,rfl⟩ := List.mem_map.mp found
        obtain ⟨o,known,passed⟩ := List.mem_flatMap.mp there
        exact written_pass_valid es a good typed o (record_origin_valid a s.bounds all o known) p passed
      have holds : allCopyPressures es cs points = true :=
        Bool.and_eq_true_iff.mpr ⟨assignment_passes_pressure a es cs good typed copies,
          assignment_passes_callback_pressure a es cs good typed copies⟩
      exact False.elim (pressure holds)

#print axioms written_pass_valid
#print axioms projected_decision_exact

/-- A single actual call supplies an authored symbolic value to the formal
slot of another authored function. Neither endpoint is independently guessed. -/
private structure OpenPass (n : Nat) where
  value : CopyOrigin n
  callee : CopyOrigin n
  receiver : Fin n
  argument : Fin n
  result : Fin n
  formal : Fin n
  returned : Fin n

private def OpenPass.asCopy {n : Nat} (p : OpenPass n) : CopyOrigin n :=
  ⟨p.formal,p.value.producer⟩

private def bindingFlow {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n)) :
    List (Port n × Port n) :=
  relayOnly es ++ copyPressure es cs

private def reachedFrom {n : Nat} (edges : List (Port n × Port n)) (c : CopyOrigin n)
    (target : Port n) : Bool :=
  containsPoint (closePending edges [neg c.home]) target

private def symbolicPasses {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n)) :
    List (OpenPass n) :=
  let flow := bindingFlow es cs
  cs.flatMap (fun callee =>
    match callee.producer with
    | .arrow (.param formal) (.param returned) =>
      es.flatMap (fun e => match e with
        | .subCall fn arg out =>
          if reachedFrom flow callee (pos fn) then
            cs.filterMap (fun cargo => match cargo.producer with
              | .arrow .. => if reachedFrom flow cargo (neg arg) then
                  some ⟨cargo,callee,fn,arg,out,formal,returned⟩
                else none
              | _ => none)
          else []
        | _ => [])
    | _ => [])

private theorem reached_from_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (seed : CopyOrigin n) (written : seed ∈ cs) (spot : Port n)
    (moves : reachedFrom (bindingFlow es cs) seed spot = true) :
    Carries a (copyValue a seed) spot := by
  have inTrace := (containsPoint_iff _ _).mp moves
  apply pending_sound _ _ (Carries a (copyValue a seed)) _ _ _ inTrace
  · intro origin there
    obtain rfl := List.mem_singleton.mp there
    exact copies seed written
  · intro edge belongs arrives
    rcases List.mem_append.mp belongs with relay | copied
    · exact relay_only_sound es a good typed (copyValue a seed) edge relay arrives
    · exact copy_pressure_valid es cs a good typed copies edge copied (copyValue a seed) arrives

private theorem symbolic_pass_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (a : Assignment n) (good : Intro.Compatible a)
    (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (p : OpenPass n) (seen : p ∈ symbolicPasses es cs) :
    Accepts CastTable.empty (copyValue a p.asCopy) (a .demand p.formal) ∧
      Subtype (a .producer p.returned) (a .producer p.result) := by
  obtain ⟨callee,written,calls⟩ := List.mem_flatMap.mp seen
  generalize shape : callee.producer = ty at calls
  cases ty <;> try contradiction
  rename_i domain result
  cases domain <;> try contradiction
  rename_i formal
  cases result <;> try contradiction
  rename_i returned
  obtain ⟨e,callUsed,values⟩ := List.mem_flatMap.mp calls
  cases e <;> try contradiction
  rename_i fn arg out
  by_cases carrier : reachedFrom (bindingFlow es cs) callee (pos fn) = true
  · simp only [carrier,ite_true] at values
    obtain ⟨cargo,present,chosen⟩ := List.mem_filterMap.mp values
    generalize cargoShape : cargo.producer = valueTy at chosen
    cases valueTy <;> try contradiction
    by_cases delivered : reachedFrom (bindingFlow es cs) cargo (neg arg) = true
    · have exact : (⟨cargo,callee,fn,arg,out,formal,returned⟩ : OpenPass n) = p := by
        simpa only [delivered,ite_true,Option.some.injEq] using chosen
      subst p
      have fnHas := reached_from_valid es cs a good typed copies callee written (pos fn) carrier
      change Subtype (callee.producer.subst a) (a .producer fn) at fnHas
      rw [shape] at fnHas
      have actual : Subtype (a .producer fn) (.arrow (a .demand arg) (a .producer out)) := typed _ callUsed
      have combined : Subtype (.arrow (a .demand formal) (a .producer returned))
          (.arrow (a .demand arg) (a .producer out)) :=
        fun c d pass => fnHas c d (actual c d pass)
      exact ⟨FunctionOrder.sub_arrow_accepts_argument combined
        (reached_from_valid es cs a good typed copies cargo present (neg arg) delivered),
        FunctionOrder.sub_arrow_result combined⟩
    · simp only [delivered] at chosen
      contradiction
  · simp only [carrier] at values
    contradiction

private def symbolicArcs {n : Nat} (es : List (Edge n)) (installed : List (OpenPass n)) :
    List (Port n × Port n) :=
  installed.flatMap (fun p =>
    (pos p.returned,pos p.result) ::
      copyFollow es (copyHeight p.value.producer) p.value.producer (neg p.formal))

private def symbolPoints {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n)) (ps : List (OpenPass n)) :
    List (Point n) :=
  let ordinary := hintedTransitions es cs
  let added := symbolicArcs es ps
  let arrivals := (sourceCodes es).flatMap (fun t => added.map (fun (i,j) => ((i,t),(j,t))))
  let arcs := ordinary ++ arrivals
  closePending arcs (seedPoints es)

private theorem extended_symbolic_copies {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (ps : List (OpenPass n)) (links : ∀ p ∈ ps, p ∈ symbolicPasses es cs)
    (a : Assignment n) (good : Intro.Compatible a) (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (x : CopyOrigin n) (inExt : x ∈ cs ++ ps.map OpenPass.asCopy) :
    Accepts CastTable.empty (copyValue a x) (a .demand x.home) := by
  rcases List.mem_append.mp inExt with old | new
  · exact copies x old
  · obtain ⟨p,found,rfl⟩ := List.mem_map.mp new
    exact (symbolic_pass_valid es cs a good typed copies p (links p found)).1

private theorem symbolic_arc_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (ps : List (OpenPass n)) (links : ∀ p ∈ ps, p ∈ symbolicPasses es cs)
    (a : Assignment n) (good : Intro.Compatible a) (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (arc : Port n × Port n) (used : arc ∈ symbolicArcs es ps) (t : MonoTy) :
    Arrives a arc.1 t → Arrives a arc.2 t := by
  obtain ⟨p,there,within⟩ := List.mem_flatMap.mp used
  have witnessed := symbolic_pass_valid es cs a good typed copies p (links p there)
  rcases List.mem_cons.mp within with rfl | forward
  · exact fun small c demand accepted => small c demand (witnessed.2 c demand accepted)
  · exact copy_follow_valid es a good typed (copyHeight p.value.producer) p.value.producer
      (neg p.formal) witnessed.1 arc forward t

private theorem symbol_points_valid {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (ps : List (OpenPass n)) (links : ∀ p ∈ ps, p ∈ symbolicPasses es cs)
    (a : Assignment n) (good : Intro.Compatible a) (typed : ∀ e ∈ es, Apply.Holds a e.bound)
    (copies : ∀ seed ∈ cs, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home))
    (point : Point n) (seen : point ∈ symbolPoints es (cs ++ ps.map OpenPass.asCopy) ps) :
    Arrives a point.1 point.2 := by
  apply pending_sound _ _ (fun p : Point n => Arrives a p.1 p.2) _ _ _ seen
  · rintro ⟨⟨i,sign⟩,t⟩ inSeeds
    exact reach_valid es a good typed _ _ (.seed ((seed_points_iff es i sign t).mp inSeeds))
  · intro arc included first
    rcases List.mem_append.mp included with usual | symbolic
    · exact hinted_arc_valid es (cs ++ ps.map OpenPass.asCopy) a good typed
        (extended_symbolic_copies es cs ps links a good typed copies) arc usual first
    · obtain ⟨t,_,inTable⟩ := List.mem_flatMap.mp symbolic
      obtain ⟨⟨i,j⟩,written,rfl⟩ := List.mem_map.mp inTable
      exact symbolic_arc_valid es cs ps links a good typed copies (i,j) written t first

private def formsAt {n : Nat} (points : List (Point n)) (i : Fin n) (types : List MonoTy) :
    Option ClosedCallDomain :=
  match types with
  | [] => none
  | _ => some (chosen ((types ++ arrivalsAt points (neg i) ++ arrivalsAt points (pos i)).eraseDups))

private def symbolicPins {n : Nat} (es : List (Edge n)) (cs : List (CopyOrigin n))
    (paths : List (FieldPass n)) (links : List (OpenPass n)) (points : List (Point n)) :
    Fin n → Option ClosedCallDomain :=
  let base := basePins es cs points
  let inputBase := projectedPins es cs paths points
  let sites := links.flatMap (fun p =>
    match p.value.producer with
    | .arrow _ out => (copyCallSites es (neg p.formal)).map (fun (arg,dest) => (arg,dest,out))
    | _ => [])
  let innerResult : Fin n → List MonoTy := fun i => sites.filterMap (fun (_,dest,out) =>
    if dest.val == i.val then CloseWrittenType.close (out.subst (pinType base)) else none)
  let isInnerInput : Fin n → Bool := fun i => sites.any (fun (arg,_,_) => arg.val == i.val)
  let leaf : Fin n → Option ClosedCallDomain := fun i =>
    (formsAt points i (innerResult i)).orElse (fun _ =>
      if links.any (fun p => p.returned.val == i.val || p.result.val == i.val) || isInnerInput i then
        formsAt points i (arrivalsAt points (pos i) ++ arrivalsAt points (neg i))
      else base i)
  let formal : Fin n → Option ClosedCallDomain := fun i =>
    let types := links.filterMap (fun p => if p.formal.val == i.val then
      CloseWrittenType.close (p.value.producer.subst (pinType leaf)) else none)
    (formsAt points i types).orElse (fun _ => leaf i)
  fun i =>
    let types := links.filterMap (fun p => if p.receiver.val == i.val then
      CloseWrittenType.close (p.callee.producer.subst (pinType formal)) else none)
    (formsAt points i types).orElse (fun _ =>
      if links.any (fun p => p.formal.val == i.val || p.returned.val == i.val || p.result.val == i.val)
        || isInnerInput i || !(innerResult i).isEmpty then
        (formal i).orElse (fun _ => inputBase i)
      else inputBase i)

private structure SymbolicSearch (n : Nat) where
  es : List (Edge n)
  old : List (CopyOrigin n)
  paths : List (FieldPass n)
  links : List (OpenPass n)

private def SymbolicSearch.initial {n : Nat} (g : SymbolicSearch n) : List (CopyOrigin n) :=
  g.old ++ g.paths.map FieldPass.asCopy

private def SymbolicSearch.extended {n : Nat} (g : SymbolicSearch n) : List (CopyOrigin n) :=
  g.initial ++ g.links.map OpenPass.asCopy

/-- Cheap authored gate for the direct version: a symbolic formal/result
arrow arrives, and a record-returning closure is written at a real call's
argument position. Exact binding links are checked only after this gate. -/
private def directOpenMarker {n : Nat} (bounds : List (Bound (Fin n))) : Bool :=
  (bounds.any (fun b => match b with
    | .accepts (.arrow (.param _) (.param _)) (.param _) => true
    | _ => false)) &&
  bounds.any (fun b => match b with
    | .accepts (.arrow _ (.record _)) (.param arg) =>
      bounds.any (fun e => match e with
        | .subtype (.param _) (.arrow (.param atInput) (.param _)) => arg.val == atInput.val
        | _ => false)
    | _ => false)

private def readSymbolic (s : Scheme) : Option (SymbolicSearch s.parameters) := do
  let origins := s.bounds.filterMap recordOrigin
  if origins.isEmpty && !directOpenMarker s.bounds then none else
    let (es,old) ← partialPinGraph (s.bounds.filter (fun b => (recordOrigin b).isNone))
    let paths := origins.flatMap (writtenPasses es)
    let links := symbolicPasses es (old ++ paths.map FieldPass.asCopy)
    if links.isEmpty then none else some ⟨es,old,paths,links⟩

private theorem read_symbolic_valid (s : Scheme) (g : SymbolicSearch s.parameters)
    (read : readSymbolic s = some g) (a : Assignment s.parameters)
    (good : Intro.Compatible a) (all : ∀ b ∈ s.bounds, Apply.Holds a b) :
    (∀ e ∈ g.es, Apply.Holds a e.bound) ∧
      (∀ p ∈ g.links, p ∈ symbolicPasses g.es g.initial) ∧
      ∀ seed ∈ g.initial, Accepts CastTable.empty (copyValue a seed) (a .demand seed.home) := by
  let origins := s.bounds.filterMap recordOrigin
  let base := s.bounds.filter (fun b => (recordOrigin b).isNone)
  change (if origins.isEmpty && !directOpenMarker s.bounds then none else do
    let (es,old) ← partialPinGraph base
    let paths := origins.flatMap (writtenPasses es)
    let links := symbolicPasses es (old ++ paths.map FieldPass.asCopy)
    if links.isEmpty then none else some ⟨es,old,paths,links⟩) = some g at read
  by_cases available : (origins.isEmpty && !directOpenMarker s.bounds) = true
  · simp [available] at read
  rw [ite_eq_right available] at read
  cases parsed : partialPinGraph base with
  | none => simp [parsed] at read
  | some ordinary =>
    obtain ⟨es,old⟩ := ordinary
    let paths := origins.flatMap (writtenPasses es)
    let links := symbolicPasses es (old ++ paths.map FieldPass.asCopy)
    rw [parsed] at read
    change (if links.isEmpty then none else some ⟨es,old,paths,links⟩) = some g at read
    by_cases haveLinks : links.isEmpty = true
    · simp [haveLinks] at read
    rw [ite_eq_right haveLinks] at read
    have eq : (⟨es,old,paths,links⟩ : SymbolicSearch s.parameters) = g := Option.some.inj read
    subst g
    obtain ⟨typed,retained⟩ := partial_graph_valid base a
      (fun b used => all b (List.mem_filter.mp used).1) es old parsed
    refine ⟨typed,fun _ p => p,?_⟩
    intro seed included
    rcases List.mem_append.mp included with before | new
    · exact retained seed before
    · obtain ⟨p,whereAt,rfl⟩ := List.mem_map.mp new
      obtain ⟨o,found,present⟩ := List.mem_flatMap.mp whereAt
      exact written_pass_valid es a good typed o (record_origin_valid a s.bounds all o found) p present

private def SymbolicSearch.points {n : Nat} (g : SymbolicSearch n) : List (Point n) :=
  symbolPoints g.es g.extended g.links

private def SymbolicSearch.pin {n : Nat} (g : SymbolicSearch n) : Fin n → Option ClosedCallDomain :=
  symbolicPins g.es g.extended g.paths g.links g.points

private def symbolicCandidate (s : Scheme) : Option Bool := do
  let g ← readSymbolic s
  if !(allCopyPressures g.es g.extended g.points) then some false
  else if decideOpenPacket (withoutCertifiedClosedRows (pinScheme s g.pin)) == some true then
    some true
  else none

private theorem symbolic_candidate_exact (s : Scheme) (v : Bool) (got : symbolicCandidate s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  cases actual : readSymbolic s with
  | none => simp [symbolicCandidate,actual] at got
  | some g =>
    by_cases necessary : allCopyPressures g.es g.extended g.points = true
    · by_cases passes : decideOpenPacket (withoutCertifiedClosedRows (pinScheme s g.pin)) = some true
      · have same : true = v := by simpa [symbolicCandidate,actual,necessary,passes] using got
        subst v
        obtain ⟨t,witness⟩ := (decide_open_packet_exact _ true passes).mp rfl
        exact ⟨fun _ => ⟨t,pinned_instance_lifts s g.pin t (put_certified_rows_back _ _ witness)⟩,fun _ => rfl⟩
      · simp [symbolicCandidate,actual,necessary,passes] at got
    · have fails : allCopyPressures g.es g.extended g.points = false := by
        cases h : allCopyPressures g.es g.extended g.points
        · rfl
        · exact False.elim (necessary h)
      have same : false = v := by simpa [symbolicCandidate,actual,fails] using got
      subst v
      refine ⟨fun impossible => by contradiction,?_⟩
      rintro ⟨_,a,good,kept,_⟩
      have authored (b : Bound (Fin s.parameters)) (present : b ∈ s.bounds) : Apply.Holds a b := by
        cases b <;> exact kept _ present
      obtain ⟨typed,links,copies⟩ := read_symbolic_valid s g actual a good authored
      have extended := extended_symbolic_copies g.es g.initial g.links links a good typed copies
      have arriving (p : Port s.parameters) (t : MonoTy) (seen : t ∈ arrivalsAt g.points p) :
          Arrives a p t :=
        symbol_points_valid g.es g.initial g.links links a good typed copies (p,t) (point_of_trace _ _ _ seen)
      have each : allCopyPressures g.es g.extended g.points = true :=
        Bool.and_eq_true_iff.mpr ⟨verified_trace_pressure a g.es g.points typed arriving,
          verified_trace_callback a g.es g.extended g.points good typed extended arriving⟩
      exact False.elim (necessary each)


/-- Do not make a residual candidate explore this fallback unless a
symbolic formal/result arrow was actually authored. -/
private def hasOpenCallee {n : Nat} (bounds : List (Bound (Fin n))) : Bool :=
  bounds.any (fun b => match b with
    | .accepts (.arrow (.param _) (.param _)) (.param _) => true
    | _ => false)

private def symbolicDecision (s : Scheme) : Option Bool :=
  if hasOpenCallee s.bounds then symbolicCandidate s else none

private theorem symbolic_decision_exact (s : Scheme) (v : Bool) (got : symbolicDecision s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  by_cases eligible : hasOpenCallee s.bounds = true
  · exact symbolic_candidate_exact s v (by simpa [symbolicDecision,eligible] using got)
  · simp [symbolicDecision,eligible] at got

#print axioms symbol_points_valid
#print axioms symbolic_pass_valid
#print axioms symbolic_decision_exact

private def isOpenCall {n : Nat} : Edge n → Bool
  | .call _ input _ => input.isOpen
  | .subCall .. => true
  | _ => false

/-- The derivative route handles symbolic call arguments and symbolic
subtype arrows. The two views use distinct finite ports of existing
variables rather than adding any variable to the source scheme. -/
def recognized (s : Scheme) : Bool :=
  (readPacket s).any (fun es => es.any isOpenCall)

/-- The exact native grammar keeps precedence. Only an unread residual
can have a symbolic copy seed, so do not rescan an already read graph. -/
def decision (s : Scheme) : Option Bool :=
  match readPacket s with
  | some es => if es.any isOpenCall then some (decideEdges es) else none
  | none => (copyDecision s).orElse (fun _ => (projectedDecision s).orElse (fun _ => symbolicDecision s))

theorem decision_exact (s : Scheme) (v : Bool) (decided : decision s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  cases h : readPacket s with
  | none =>
    cases prior : copyDecision s with
    | some x => exact copy_decision_exact s v (by simpa only [decision,h,prior,Option.orElse_some] using decided)
    | none =>
      cases projected : projectedDecision s with
      | none =>
        exact symbolic_decision_exact s v (by simpa only [decision,h,prior,projected,Option.orElse_none] using decided)
      | some answer =>
        exact projected_decision_exact s v (by simpa only [decision,h,prior,projected,Option.orElse_none,Option.orElse_some] using decided)
  | some es =>
    by_cases eligible : es.any isOpenCall = true
    · have same : decideEdges es = v := by simpa [decision,h,eligible] using decided
      exact decide_open_packet_exact s v (by simp [decideOpenPacket,h,same])
    · simp [decision,h,eligible] at decided

theorem recognized_has_decision (s : Scheme) (seen : recognized s = true) :
    ∃ v, decision s = some v := by
  cases h : readPacket s with
  | none => simp [recognized,h] at seen
  | some es =>
    have eligible : es.any isOpenCall = true := by simpa [recognized,h] using seen
    exact ⟨decideEdges es,by simp [decision,h,eligible]⟩

theorem recognized_model_accepted (s : Scheme) (seen : recognized s = true)
    (actual : ∃ t, s.Instance t) : decision s = some true := by
  obtain ⟨v,decisionAt⟩ := recognized_has_decision s seen
  rw [(decision_exact s v decisionAt).mpr actual] at decisionAt
  exact decisionAt

#print axioms decision
#print axioms decision_exact
#print axioms recognized_model_accepted

end Yulang.Goal.OpenOutputTrace


namespace Yulang.Goal.FiniteRecordNetwork.NeutralMeasure
open CastExtension

mutual
  /-- Only a descent into a record field consumes neutral-builder fuel.
  Intersections are flattened before the descent; arrows are checked as units. -/
  def depth {p : Polarity} : Ty Empty p → Nat
    | .record rows => 1 + rowDepth rows
    | .inter a b => max (depth a) (depth b)
    | _ => 0
  termination_by structural t => t

  private def rowDepth {p : Polarity} : RecordTy Empty p → Nat
    | .nil => 0
    | .cons _ t rest => max (depth t) (rowDepth rest)
  termination_by structural rows => rows
end

private theorem field_depth {p : Polarity} (rs : RecordTy Empty p) (label : Nat)
    (t : Ty Empty p) (seen : fieldAt rs label = some t) : depth t ≤ rowDepth rs := by
  revert label t
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ rows => ∀ label t, fieldAt rows label = some t →
      depth t ≤ rowDepth rows) (t := rs)
  all_goals try (intros; exact True.intro)
  case nil => intro p l t seen; simp [fieldAt] at seen
  case cons =>
    intro p label v tail _ ih l t seen
    by_cases eq : label = l
    · simp [fieldAt,eq] at seen
      subst t
      exact Nat.le_max_left _ _
    · have rest := ih l t (by simpa [fieldAt,eq] using seen)
      exact Nat.le_trans rest (Nat.le_max_right _ _)

private theorem member_flatten_depth (d q : Demand) (mem : q ∈ flattenNeeds d) :
    depth q ≤ depth d := by
  cases dd : d with
  | inter a b =>
    simp only [dd,flattenNeeds,List.mem_append] at mem
    rcases mem with l | r
    · have less := member_flatten_depth a q l
      simp only [depth]
      omega
    · have less := member_flatten_depth b q r
      simp only [depth]
      omega
  | any => simp [dd,flattenNeeds] at mem
  | _ =>
    simp [dd,flattenNeeds] at mem
    subst q
    exact Nat.le_refl _
termination_by sizeOf d
decreasing_by all_goals rw [dd] <;> simp_wf <;> omega

private theorem child_depth (d q : Demand) (label : Nat)
    (seen : fieldNeeds label d = some q) : depth q < depth d := by
  cases d <;> simp [fieldNeeds] at seen
  rename_i fields
  have lt := field_depth fields label q seen
  simp only [depth]
  omega

private theorem fields_congr (a b : Nat → MonoTy) (ls : List Nat)
    (seen : ∀ i ∈ ls, a i = b i) : fields a ls = fields b ls := by
  induction ls with
  | nil => rfl
  | cons key rest ih =>
    change RecordTy.cons key (a key) (fields a rest) =
      RecordTy.cons key (b key) (fields b rest)
    rw [seen key List.mem_cons_self, ih (fun i hi => seen i (List.mem_cons_of_mem _ hi))]

/-- This argument concerns the actual neutral producer used by the old
ground-call fallback. Past the maximum record depth in the demands,
further fuel cannot change its output. -/
theorem buildNeutral_stable (f : Nat) :
    ∀ g (ds : List Demand), 0 < f → 0 < g →
      (∀ d ∈ ds, depth d < f ∧ depth d < g) →
      buildNeutral f ds = buildNeutral g ds := by
  induction f using Nat.strongRecOn with
  | ind f ih =>
    intro g ds posf posg enough
    cases f with
    | zero => omega
    | succ k =>
      cases g with
      | zero => omega
      | succ j =>
        simp only [buildNeutral]
        cases seen : ds.flatMap flattenNeeds with
        | nil => rfl
        | cons d tail =>
          dsimp only
          by_cases records : allRecords (d::tail) = true
          · simp only [ite_eq_left records,Ty.record.injEq]
            apply fields_congr
            intro label _
            have len : ∀ v ∈ d::tail, ∃ old ∈ ds, depth v ≤ depth old := by
              intro v vm
              rw [←seen] at vm
              obtain ⟨old,mem,there⟩ := List.mem_flatMap.mp vm
              exact ⟨old,mem,member_flatten_depth old v there⟩
            have recordDepth : 0 < depth d := by
              cases hd : d <;> simp [hd,allRecords,depth] at records ⊢ <;> omega
            obtain ⟨origin,hm,rel⟩ := len d List.mem_cons_self
            obtain ⟨left,right⟩ := enough origin hm
            apply ih k (by omega) j _ (by omega) (by omega)
            intro q qm
            obtain ⟨v,vm,gets⟩ := List.mem_filterMap.mp qm
            have smaller := child_depth v q label gets
            obtain ⟨parent,pm,above⟩ := len v vm
            obtain ⟨lo,hi⟩ := enough parent pm
            exact ⟨by omega,by omega⟩
          · simp [records]

end Yulang.Goal.FiniteRecordNetwork.NeutralMeasure


namespace Yulang.Goal.FiniteRecordNetwork.GroundHorizon
open NeutralMeasure

private abbrev Scope (n : Nat) := List (Fin n)
private abbrev Arcs (n : Nat) := Fin n → List ((Nat ⊕ MonoTy) × Fin n)
private abbrev Ends (n : Nat) := Fin n → List Demand

private inductive Sketch (n : Nat)
  | atom (ty : MonoTy)
  | record (rows : List (Nat × Scope n))
  | arrow (arg : Demand) (target : Scope n)

private def rowsAt {n : Nat} (f : Scope n → MonoTy) :
    List (Nat × Scope n) → RecordTy Empty .producer
  | [] => .nil
  | (label,scope)::tail => .cons label (f scope) (rowsAt f tail)

private def Sketch.eval {n : Nat} (f : Scope n → MonoTy) : Sketch n → MonoTy
  | .atom t => t
  | .record rows => .record (rowsAt f rows)
  | .arrow d s => .arrow d (f s)

private def fieldsAt {n : Nat} (steps : List (OutputArc n)) (label : Nat) : Scope n :=
  steps.filterMap fun (f,i) => if f = .inl label then some i else none

private def tags {n : Nat} (steps : List (OutputArc n)) : List Nat :=
  (steps.filterMap (fun (e,_) => e.getLeft?)).eraseDups

private def callsAt {n : Nat} (steps : List (OutputArc n)) : List (MonoTy × Fin n) :=
  steps.filterMap (fun (e,i) => e.getRight?.map (fun input => (input,i)))

private def sketchFrom {n : Nat} (steps : List (OutputArc n)) (fields : List Nat)
    (calls : List (MonoTy × Fin n)) : Sketch n :=
  if calls.isEmpty then
    if fields.isEmpty then .atom .any else .record (fields.map (fun l => (l,fieldsAt steps l)))
  else if !fields.isEmpty then .atom .never
  else
    match calls with
    | [] => .atom .any
    | (arg,_)::tail =>
      match commonCallDemand arg (tail.map Prod.fst) with
      | none => .atom .never
      | some demand => .arrow demand (calls.map Prod.snd)

private def sketch {n : Nat} (steps : List (OutputArc n)) : Sketch n :=
  sketchFrom steps (tags steps) (callsAt steps)

private theorem rowsAt_exact {n : Nat} (steps : List (OutputArc n)) (f : Scope n → MonoTy)
    (ls : List Nat) :
    rowsAt f (ls.map fun l => (l,fieldsAt steps l)) =
      ls.foldr (fun l tail => .cons l (f (fieldsAt steps l)) tail) .nil := by
  induction ls with
  | nil => rfl
  | cons l ls ih => simp only [List.map_cons,rowsAt,List.foldr_cons,ih]

private def finish {n : Nat} (k : Nat) (steps : List (OutputArc n))
    (leaves : List Demand) (shape : MonoTy) : MonoTy :=
  if leaves.isEmpty then shape
  else if steps.isEmpty then buildNeutral (k+1) leaves
  else buildNeutral (2*k+4) (PolarView.demandView shape :: leaves)

private def oldShapeFrom {n : Nat} (steps : List (OutputArc n)) (child : Scope n → MonoTy)
    (fields : List Nat) (calls : List (MonoTy × Fin n)) : MonoTy :=
  if calls.isEmpty then
    if fields.isEmpty then .any else
      .record (fields.foldr (fun l tail => .cons l (child (fieldsAt steps l)) tail) .nil)
  else if !fields.isEmpty then .never
  else
    match calls with
    | [] => .any
    | (arg,_)::tail =>
      match commonCallDemand arg (tail.map Prod.fst) with
      | none => .never
      | some demand => .arrow demand (child (calls.map Prod.snd))

private def oldShape {n : Nat} (steps : List (OutputArc n)) (child : Scope n → MonoTy) : MonoTy :=
  oldShapeFrom steps child (tags steps) (callsAt steps)

private theorem sketch_from_exact {n : Nat} (steps : List (OutputArc n)) (child : Scope n → MonoTy)
    (ls : List Nat) (calls : List (MonoTy × Fin n)) :
    oldShapeFrom steps child ls calls = (sketchFrom steps ls calls).eval child := by
  cases ls with
  | nil =>
    cases calls with
    | nil => rfl
    | cons hd tl =>
      rcases hd with ⟨arg,i⟩
      cases proof : commonCallDemand arg (tl.map Prod.fst) <;>
        simp [oldShapeFrom,sketchFrom,Sketch.eval,proof]
  | cons a tail =>
    cases calls with
    | nil =>
      exact congrArg (Ty.record (p := .producer)) (rowsAt_exact steps child (a::tail)).symm
    | cons hd tl => rfl

private theorem sketch_eval_exact {n : Nat} (steps : List (OutputArc n)) (child : Scope n → MonoTy) :
    oldShape steps child = (sketch steps).eval child := sketch_from_exact _ _ _ _

private theorem closedProofTree_split {n : Nat} (e : Arcs n) (l : Ends n) (k : Nat) (s : Scope n) :
    closedProofTree e l (k+1) s =
      finish k (s.flatMap e) (s.flatMap l)
        ((sketch (s.flatMap e)).eval (closedProofTree e l k)) := by
  change finish k (s.flatMap e) (s.flatMap l) (oldShape (s.flatMap e) (closedProofTree e l k)) = _
  rw [sketch_eval_exact]

private structure Certificate {n : Nat} (e : Arcs n) (l : Ends n) (s : Scope n) where
  ty : MonoTy
  cutoff : Nat
  stable : ∀ f, cutoff ≤ f → closedProofTree e l f s = ty

private structure ShapeCert {n : Nat} (e : Arcs n) (l : Ends n) (p : Sketch n) where
  ty : MonoTy
  cutoff : Nat
  stable : ∀ f, cutoff ≤ f → p.eval (closedProofTree e l f) = ty

private structure RowCert {n : Nat} (e : Arcs n) (l : Ends n) (s : List (Nat × Scope n)) where
  row : RecordTy Empty .producer
  cutoff : Nat
  stable : ∀ f, cutoff ≤ f → rowsAt (closedProofTree e l f) s = row

private def rollRows {n : Nat} {e : Arcs n} {l : Ends n}
    (child : ∀ s, Option (Certificate e l s)) :
    (rs : List (Nat × Scope n)) → Option (RowCert e l rs)
  | [] => some ⟨.nil,0,by intros; rfl⟩
  | (label,sub)::rest => do
    let here ← child sub
    let later ← rollRows child rest
    pure ⟨.cons label here.ty later.row, max here.cutoff later.cutoff, by
      intro f ready
      have a : here.cutoff ≤ f := Nat.le_trans (Nat.le_max_left _ _) ready
      have b : later.cutoff ≤ f := Nat.le_trans (Nat.le_max_right _ _) ready
      rw [rowsAt,here.stable _ a,later.stable _ b]⟩

private def rollShape {n : Nat} {e : Arcs n} {l : Ends n}
    (child : ∀ s, Option (Certificate e l s)) :
    (p : Sketch n) → Option (ShapeCert e l p)
  | .atom t => some ⟨t,0,by intros; rfl⟩
  | .record s => do
    let rows ← rollRows child s
    pure ⟨.record rows.row,rows.cutoff,by
      intro f h
      rw [Sketch.eval,rows.stable _ h]⟩
  | .arrow d s => do
    let sub ← child s
    pure ⟨.arrow d sub.ty,sub.cutoff,by
      intro f h
      rw [Sketch.eval,sub.stable _ h]⟩

private def demandCut (ds : List Demand) : Nat := clearance NeutralMeasure.depth ds

private theorem demandCut_pos (ds : List Demand) : 0 < demandCut ds := by
  simp [demandCut,clearance]

private theorem demandCut_member (ds : List Demand) (d : Demand) (h : d ∈ ds) :
    NeutralMeasure.depth d < demandCut ds :=
  below_clearance NeutralMeasure.depth ds d h

private theorem neutralCut_stable (ds : List Demand) (f : Nat) (enough : demandCut ds ≤ f) :
    buildNeutral f ds = buildNeutral (demandCut ds) ds := by
  apply buildNeutral_stable
  · have h := demandCut_pos ds
    omega
  · exact demandCut_pos ds
  · intro d h
    have small := demandCut_member ds d h
    exact ⟨by omega,small⟩

private def closeCertificate {n : Nat} {e : Arcs n} {l : Ends n}
    (s : Scope n) (cs : ShapeCert e l (sketch (s.flatMap e))) : Certificate e l s :=
  let ends := s.flatMap l
  let ds := if (s.flatMap e).isEmpty then ends else PolarView.demandView cs.ty :: ends
  let last := demandCut ds
  let output := if ends.isEmpty then cs.ty else buildNeutral last ds
  let localCut := if (s.flatMap e).isEmpty then last else (last+1)/2
  let cut := if ends.isEmpty then cs.cutoff+1 else max (cs.cutoff+1) localCut
  ⟨output,cut,by
    intro f enough
    have r₁ : cs.cutoff+1 ≤ f := by
      by_cases empty : ends.isEmpty = true
      · simpa [cut,empty] using enough
      · exact Nat.le_trans (Nat.le_max_left _ _) (by simpa [cut,empty] using enough)
    cases f with
    | zero => omega
    | succ k =>
      have sub : cs.cutoff ≤ k := by omega
      have pretty := cs.stable _ sub
      rw [closedProofTree_split,pretty]
      by_cases empty : ends.isEmpty = true
      · simp [output,finish,ends,empty]
      · have comp : max (cs.cutoff+1) localCut ≤ k+1 := by simpa [cut,empty] using enough
        have r₂ := Nat.le_trans (Nat.le_max_right (cs.cutoff+1) localCut) comp
        by_cases terminal : (s.flatMap e).isEmpty = true
        · have ample : demandCut ends ≤ k+1 := by
            simpa [localCut,last,ds,terminal] using r₂
          simpa [output,ds,last,finish,ends,empty,terminal] using neutralCut_stable ends _ ample
        · have ample : demandCut (PolarView.demandView cs.ty::ends) ≤ 2*k+4 := by
            have known : (demandCut (PolarView.demandView cs.ty::ends)+1)/2 ≤ k+1 := by
              simpa [localCut,last,ds,terminal] using r₂
            omega
          simpa [output,ds,last,finish,ends,empty,terminal] using
            neutralCut_stable (PolarView.demandView cs.ty::ends) _ ample⟩

private def emptyCertificate {n : Nat} (e : Arcs n) (l : Ends n) : Certificate e l [] :=
  ⟨.any,1,by
    intro f enough
    cases f with
    | zero => omega
    | succ k => rfl⟩

private def stableAt {n : Nat} (e : Arcs n) (l : Ends n) :
    Nat → (s : Scope n) → Option (Certificate e l s)
  | 0,[] => some (emptyCertificate e l)
  | 0,_::_ => none
  | k+1,s => (rollShape (stableAt e l k) (sketch (s.flatMap e))).map (closeCertificate s)

end Yulang.Goal.FiniteRecordNetwork.GroundHorizon

namespace Yulang.Goal.FiniteRecordNetwork.GroundHorizon

private structure CutOn {n : Nat} (e : Arcs n) (l : Ends n) (is : Scope n) where
  cutoff : Nat
  stable : ∀ i ∈ is, ∀ f g, cutoff ≤ f → cutoff ≤ g →
    closedProofTree e l f [i] = closedProofTree e l g [i]

private def cutMany {n : Nat} (e : Arcs n) (l : Ends n) (pass : Nat) :
    (is : Scope n) → Option (CutOn e l is)
  | [] => some ⟨0, by simp⟩
  | i::tail => do
    let h ← stableAt e l pass [i]
    let t ← cutMany e l pass tail
    pure ⟨max h.cutoff t.cutoff,by
      intro j mem f g hf hg
      rcases List.mem_cons.mp mem with rfl | later
      · exact (h.stable _ (Nat.le_trans (Nat.le_max_left _ _) hf)).trans
           (h.stable _ (Nat.le_trans (Nat.le_max_left _ _) hg)).symm
      · exact t.stable j later f g
          (Nat.le_trans (Nat.le_max_right _ _) hf) (Nat.le_trans (Nat.le_max_right _ _) hg)⟩

private def groundArcs (s : Scheme) : Arcs s.parameters :=
  mixedOutputEdges (s.bounds.filterMap decode) (s.bounds.filterMap readCallArc)

private def groundEnds (s : Scheme) : Ends s.parameters :=
  closedNeeds (s.bounds.filterMap decode) (s.bounds.filterMap terminal)

/-- A stable tail cutoff for the old candidate family, when the written
mixed output paths admit finite bottom-up certificates. -/
def inputCutoff (s : Scheme) : Option Nat :=
  (cutMany (groundArcs s) (groundEnds s) (s.parameters+1) (List.finRange s.parameters)).map CutOn.cutoff

theorem input_cutoff_stable (s : Scheme) (cut : Nat) (ok : inputCutoff s = some cut)
    (f g : Nat) (hf : cut ≤ f) (hg : cut ≤ g) : groundCallWitness s f = groundCallWitness s g := by
  cases actual : cutMany (groundArcs s) (groundEnds s) (s.parameters+1) (List.finRange s.parameters) with
  | none => simp [inputCutoff,actual] at ok
  | some bound =>
    have sameCut : bound.cutoff = cut := by simpa [inputCutoff,actual] using ok
    subst cut
    unfold groundCallWitness
    apply congrArg (verifiesOriginal s)
    funext p i
    have same := bound.stable i (by simp) f g hf hg
    unfold groundArcs groundEnds at same
    cases p with
    | producer => simpa [tryPairedGroundModel] using same
    | demand => simpa [tryPairedGroundModel] using congrArg PolarView.demandView same

private def witnessBelow (s : Scheme) : Nat → Bool
  | 0 => false
  | k+1 => groundCallWitness s k || witnessBelow s k

private theorem witness_below_exact (s : Scheme) (k : Nat) :
    witnessBelow s k = true ↔ ∃ f, f < k ∧ groundCallWitness s f = true := by
  induction k with
  | zero => simp [witnessBelow]
  | succ k ih =>
    rw [witnessBelow,Bool.or_eq_true_iff,ih]
    constructor
    · rintro (last | ⟨f,lt,early⟩)
      · exact ⟨k,by omega,last⟩
      · exact ⟨f,by omega,early⟩
    · rintro ⟨f,lt,hit⟩
      by_cases edge : f = k
      · exact .inl (edge ▸ hit)
      · exact .inr ⟨f,by omega,hit⟩

private def searchDepths (s : Scheme) (start : Nat) : Nat → Bool
  | 0 => false
  | n+1 => groundCallWitness s start || searchDepths s (start+1) n

private theorem search_depths_exact (s : Scheme) (start n : Nat) :
    searchDepths s start n = true ↔
      ∃ f, start ≤ f ∧ f < start+n ∧ groundCallWitness s f = true := by
  induction n generalizing start with
  | zero => simp [searchDepths]; omega
  | succ n ih =>
    rw [searchDepths,Bool.or_eq_true_iff,ih]
    constructor
    · rintro (base | ⟨f,large,small,check⟩)
      · exact ⟨start,by omega,by omega,base⟩
      · exact ⟨f,by omega,by omega,check⟩
    · rintro ⟨f,large,small,check⟩
      by_cases eq : f = start
      · exact .inl (eq ▸ check)
      · exact .inr ⟨f,by omega,by omega,check⟩

private theorem search_through_exact (s : Scheme) (cut : Nat) (cert : inputCutoff s = some cut) :
    searchDepths s 0 (cut+1) = true ↔ ∃ f, groundCallWitness s f = true := by
  constructor
  · intro yes
    obtain ⟨f,_,_,witness⟩ := (search_depths_exact s 0 (cut+1)).mp yes
    exact ⟨f,witness⟩
  · rintro ⟨f,witness⟩
    apply (search_depths_exact s 0 (cut+1)).mpr
    by_cases earlier : f ≤ cut
    · exact ⟨f,by omega,by omega,witness⟩
    · have swap := input_cutoff_stable s cut cert cut f (by omega) (by omega)
      exact ⟨cut,by omega,by omega,swap.trans witness⟩

/-- Once the actual graph supplies an eventual-stability certificate,
search exactly the distinct depth range (with its tail representative).
The arbitrary legacy sweep survives only on graphs not certified here. -/
def inputWitness (s : Scheme) : Bool :=
  match inputCutoff s with
  | some cut => searchDepths s 0 (cut+1)
  | none => ([2,3,4,1] : List Nat).any (groundCallWitness s)

theorem input_witness_without_certificate (s : Scheme) (unsupported : inputCutoff s = none) :
    inputWitness s = ([2,3,4,1] : List Nat).any (groundCallWitness s) := by
  simp [inputWitness,unsupported]

theorem input_witness_exact_family (s : Scheme) (cap : Nat) (existsTail : inputCutoff s = some cap) :
    inputWitness s = true ↔ ∃ f, groundCallWitness s f = true := by
  simpa only [inputWitness,existsTail] using search_through_exact s cap existsTail

theorem input_witness_previous (s : Scheme)
    (old : ([2,3,4,1] : List Nat).any (groundCallWitness s) = true) :
    inputWitness s = true := by
  cases known : inputCutoff s with
  | none => simpa only [inputWitness,known] using old
  | some cut =>
    obtain ⟨f,_,witness⟩ := List.any_eq_true.mp old
    exact (input_witness_exact_family s cut known).mpr ⟨f,witness⟩

theorem input_witness_of_some (s : Scheme) (yes : inputWitness s = true) :
    ∃ f, groundCallWitness s f = true := by
  cases known : inputCutoff s with
  | none =>
    obtain ⟨f,_,witness⟩ := List.any_eq_true.mp (by simpa only [inputWitness,known] using yes)
    exact ⟨f,witness⟩
  | some cut => exact (input_witness_exact_family s cut known).mp yes

theorem input_witness_sound (s : Scheme) (yes : inputWitness s = true) : ∃ t, s.Instance t := by
  obtain ⟨f,check⟩ := input_witness_of_some s yes
  exact ground_call_witness_sound s f check

/-- Both old and new orders answer exactly the same question, even on
uncertified packets. No inference result has to be trusted to compare
the two searches. -/
theorem input_witness_replaces_fixed_prefix (s : Scheme) :
    inputWitness s =
      (([2,3,4,1] : List Nat).any (groundCallWitness s) ||
        (inputCutoff s).any (fun cut => groundCallWitness s cut || witnessBelow s cut)) := by
  cases cutoff : inputCutoff s with
  | none => simp [inputWitness,cutoff]
  | some cut =>
    apply Bool.eq_iff_iff.mpr
    rw [input_witness_exact_family s cut cutoff]
    simp only [Option.any_some,Bool.or_eq_true_iff]
    constructor
    · rintro ⟨f,witness⟩
      by_cases earlier : f < cut
      · exact .inr (.inr ((witness_below_exact s cut).mpr ⟨f,earlier,witness⟩))
      · have swap := input_cutoff_stable s cut cutoff cut f (by omega) (by omega)
        exact .inr (.inl (swap.trans witness))
    · rintro (old | hit | early)
      · obtain ⟨f,_,good⟩ := List.any_eq_true.mp old
        exact ⟨f,good⟩
      · exact ⟨cut,hit⟩
      · exact (witness_below_exact s cut).mp early |>.imp (fun _ h => h.2)

#print axioms input_witness_replaces_fixed_prefix

end Yulang.Goal.FiniteRecordNetwork.GroundHorizon

namespace Yulang.Goal.FiniteRecordNetwork.GroundHorizon

private def Sketch.AllChildren {n : Nat} (p : Sketch n) (q : Scope n → Prop) : Prop :=
  match p with
  | .atom _ => True
  | .record rs => ∀ r ∈ rs, q r.2
  | .arrow _ target => q target

private theorem rollRows_ready {n : Nat} {e : Arcs n} {l : Ends n}
    (child : ∀ s, Option (Certificate e l s)) (rs : List (Nat × Scope n))
    (good : ∀ r ∈ rs, (child r.2).isSome = true) :
    (rollRows child rs).isSome = true := by
  induction rs with
  | nil => rfl
  | cons row tail ih =>
    obtain ⟨label,s⟩ := row
    have hd := good (label,s) List.mem_cons_self
    have tl := ih (fun a ha => good a (List.mem_cons_of_mem _ ha))
    cases ch : child s with
    | none => simp [ch] at hd
    | some x =>
      cases more : rollRows child tail with
      | none => simp [more] at tl
      | some v => simp [rollRows,ch,more]

private theorem rollShape_ready {n : Nat} {e : Arcs n} {l : Ends n}
    (child : ∀ s, Option (Certificate e l s)) (p : Sketch n)
    (good : p.AllChildren (fun s => (child s).isSome = true)) :
    (rollShape child p).isSome = true := by
  cases p with
  | atom => rfl
  | record rs =>
    have ready := rollRows_ready child rs good
    cases built : rollRows child rs with
    | none => simp [built] at ready
    | some j => simp [rollShape,built]
  | arrow d s =>
    cases done : child s with
    | none => simp [Sketch.AllChildren,done] at good
    | some x => simp [rollShape,done]

private theorem fieldTarget {n : Nat} {steps : List (OutputArc n)} {j : Fin n} {label : Nat}
    (belongs : j ∈ fieldsAt steps label) :
    ∃ e ∈ steps, e.2 = j := by
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp belongs
  obtain ⟨arc,i⟩ := p
  by_cases yes : arc = .inl label
  · have eqi : i = j := by simpa [yes] using eq
    exact ⟨(arc,i),mem,eqi⟩
  · simp [yes] at eq

private theorem callTarget {n : Nat} {steps : List (OutputArc n)} {j : Fin n}
    (belongs : j ∈ (steps.filterMap (fun (e,i) => e.getRight?.map (fun v => (v,i)))).map Prod.snd) :
    ∃ e ∈ steps, e.2 = j := by
  obtain ⟨q,qm,ids⟩ := List.mem_map.mp belongs
  obtain ⟨p,mem,eq⟩ := List.mem_filterMap.mp qm
  obtain ⟨arc,i⟩ := p
  cases arc with
  | inl label => simp at eq
  | inr arg =>
    have eqLine : (arg,i) = q := by simpa using eq
    subst q
    exact ⟨(.inr arg,i),mem,ids⟩

private theorem sketch_children {n : Nat} (steps : List (OutputArc n)) :
    (sketch steps).AllChildren (fun s => ∀ i ∈ s, ∃ e ∈ steps, e.2 = i) := by
  unfold sketch sketchFrom
  split
  · split
    · trivial
    · intro r rm i hi
      obtain ⟨label,_,rfl⟩ := List.mem_map.mp rm
      exact fieldTarget hi
  · split
    · trivial
    · split
      · trivial
      · rename_i arg target tail _
        split
        · trivial
        · intro i hi
          exact callTarget (by simpa [callsAt] using hi)

/-- The reified candidate control consumes one allocation rank per recursive
call. A bounded rank on the authored mixed arcs makes the exact cutoff
available; there is no independent maximum candidate size. -/
private theorem stableAt_ranked {n : Nat} (e : Arcs n) (l : Ends n)
    (rank : Fin n → Nat) (fall : ∀ i j, j ∈ e i → rank j.2 < rank i)
    (fuel : Nat) (s : Scope n) (covers : ∀ i ∈ s, rank i < fuel) :
    (stableAt e l fuel s).isSome = true := by
  induction fuel generalizing s with
  | zero =>
    cases s with
    | nil => rfl
    | cons i tail =>
      have zero := covers i List.mem_cons_self
      omega
  | succ k ih =>
    unfold stableAt
    have succeeds := rollShape_ready (stableAt e l k) (sketch (s.flatMap e)) ?_
    · cases read : rollShape (stableAt e l k) (sketch (s.flatMap e)) with
      | none => simp [read] at succeeds
      | some x => rfl
    · have someChildren := sketch_children (s.flatMap e)
      generalize plan : sketch (s.flatMap e) = p at *
      cases p with
      | atom => trivial
      | record rows =>
        intro row rowIn
        apply ih
        intro j jm
        obtain ⟨out,found,eq⟩ := someChildren row rowIn j jm
        obtain ⟨a,here,edge⟩ := List.mem_flatMap.mp found
        have before := fall a out edge
        have bound := covers a here
        rw [eq] at before
        omega
      | arrow arg target =>
        apply ih
        intro j jm
        obtain ⟨out,found,eq⟩ := someChildren j jm
        obtain ⟨a,here,edge⟩ := List.mem_flatMap.mp found
        have before := fall a out edge
        have bound := covers a here
        rw [eq] at before
        omega

private theorem cutMany_ready {n : Nat} (e : Arcs n) (l : Ends n) (fuel : Nat)
    (is : Scope n) (ready : ∀ i ∈ is, (stableAt e l fuel [i]).isSome = true) :
    (cutMany e l fuel is).isSome = true := by
  induction is with
  | nil => rfl
  | cons j rest ih =>
    have h := ready j List.mem_cons_self
    have t := ih (fun i hi => ready i (List.mem_cons_of_mem _ hi))
    cases head : stableAt e l fuel [j] with
    | none => simp [head] at h
    | some x =>
      cases tail : cutMany e l fuel rest with
      | none => simp [tail] at t
      | some y => simp [cutMany,head,tail]

theorem input_cutoff_of_ranked (s : Scheme) (rank : Fin s.parameters → Fin s.parameters)
    (ordered : ∀ i j, j ∈ groundArcs s i → (rank j.2).val < (rank i).val) :
    ∃ bound, inputCutoff s = some bound := by
  have all := cutMany_ready (groundArcs s) (groundEnds s) (s.parameters+1)
    (List.finRange s.parameters) (fun i _ =>
      stableAt_ranked _ _ (fun j => (rank j).val) ordered _ [i] (by
        intro j hj
        have eq : j = i := List.mem_singleton.mp hj
        subst j
        have bound := (rank i).isLt
        omega))
  cases h : cutMany (groundArcs s) (groundEnds s) (s.parameters+1) (List.finRange s.parameters) with
  | none => simp [h] at all
  | some cut => exact ⟨cut.cutoff,by simp [inputCutoff,h]⟩

end Yulang.Goal.FiniteRecordNetwork.GroundHorizon


namespace Yulang.Goal.FiniteRecordNetwork.GroundHorizon

/-- Support contains both signed occurrences and every authored field.
An overlap of opposite polarities still joins the two physical slots. -/
private def authoredIDs {n : Nat} : Bound (Fin n) → List Nat
  | .subtype p q => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q
  | .accepts p q => GraphFreeDemand.keys p ++ GraphFreeDemand.keys q

private def touching {n : Nat} (b : Bound (Fin n)) (bad : List Nat) : Bool :=
  authoredIDs b |>.any (fun j => bad.contains j)

private def hubLinks : List Nat → List (Nat × Nat)
  | [] => []
  | center::tail => tail.flatMap (fun i => [(center,i),(i,center)])

private def authoredLinks (s : Scheme) : List (Nat × Nat) :=
  s.bounds.flatMap (fun row => hubLinks (authoredIDs row))

private def noCert (s : Scheme) (i : Fin s.parameters) : Bool :=
  (stableAt (groundArcs s) (groundEnds s) (s.parameters+1) [i]).isNone

private def seedBad (s : Scheme) : List Nat :=
  ((List.finRange s.parameters).filter (noCert s)).map Fin.val

private def badIDs (s : Scheme) : List Nat :=
  let links := authoredLinks s
  FiniteLowerGraph.ExplicitClosure.counted (fun (seen : List Nat) i => seen.contains i)
    links.length links (seedBad s)

private theorem bad_runs (s : Scheme) :
    badIDs s = FiniteLowerGraph.ExplicitClosure.run
      (fun (seen : List Nat) i => seen.contains i) (authoredLinks s) (seedBad s) := by
  symm
  exact FiniteLowerGraph.ExplicitClosure.eq_counted _ _ _ _ (Nat.le_refl _)

private theorem contains_nat (xs : List Nat) (i : Nat) :
    xs.contains i = true ↔ i ∈ xs := by simp

private theorem bad_closed (s : Scheme) (link : Nat × Nat)
    (edge : link ∈ authoredLinks s) (before : link.1 ∈ badIDs s) :
    link.2 ∈ badIDs s := by
  rw [bad_runs] at before ⊢
  exact FiniteLowerGraph.ExplicitClosure.closed (fun seen i => List.contains seen i)
    contains_nat _ _ link edge before

private theorem bad_contains_uncertified (s : Scheme) (i : Fin s.parameters)
    (h : noCert s i = true) : i.val ∈ badIDs s := by
  rw [bad_runs]
  apply FiniteLowerGraph.ExplicitClosure.keeps
  apply List.mem_map.mpr
  exact ⟨i,List.mem_filter.mpr ⟨by simp,h⟩,rfl⟩

private theorem same_side (s : Scheme) (b : Bound (Fin s.parameters))
    (authored : b ∈ s.bounds) (i j : Nat) (usedI : i ∈ authoredIDs b) (usedJ : j ∈ authoredIDs b)
    (isBad : i ∈ badIDs s) : j ∈ badIDs s := by
  cases found : authoredIDs b with
  | nil => simp [found] at usedI
  | cons center rest =>
    rw [found] at usedI usedJ
    have into (link : Nat × Nat) (seen : link ∈ hubLinks (center::rest)) :
        link ∈ authoredLinks s := List.mem_flatMap.mpr ⟨b,authored,by simpa only [found] using seen⟩
    have atCenter : center ∈ badIDs s := by
      rcases List.mem_cons.mp usedI with rfl | used
      · exact isBad
      · exact bad_closed s (i,center)
          (into _ (List.mem_flatMap.mpr ⟨i,used,by simp⟩)) isBad
    rcases List.mem_cons.mp usedJ with rfl | used
    · exact atCenter
    · exact bad_closed s (center,j)
        (into _ (List.mem_flatMap.mpr ⟨j,used,by simp⟩)) atCenter

private theorem on_selected_side (s : Scheme) (b : Bound (Fin s.parameters)) (row : b ∈ s.bounds)
    (i : Nat) (occurs : i ∈ authoredIDs b) :
    (badIDs s).contains i = touching b (badIDs s) := by
  cases selected : touching b (badIDs s)
  · cases read : (badIDs s).contains i with
    | false => rfl
    | true =>
      have chosen : touching b (badIDs s) = true := List.any_eq_true.mpr ⟨i,occurs,read⟩
      exact False.elim (Bool.false_ne_true (selected.symm.trans chosen))
  · obtain ⟨j,used,bad⟩ := List.any_eq_true.mp selected
    exact (contains_nat _ _).mpr (same_side s b row j i used occurs ((contains_nat _ _).mp bad))

private def goodSlots (s : Scheme) : Scope s.parameters :=
  (List.finRange s.parameters).filter (fun i => !(badIDs s).contains i.val)

private def goodCut (s : Scheme) : Option (CutOn (groundArcs s) (groundEnds s) (goodSlots s)) :=
  cutMany (groundArcs s) (groundEnds s) (s.parameters+1) (goodSlots s)

private theorem good_cut_exists (s : Scheme) : ∃ c, goodCut s = some c := by
  apply Option.isSome_iff_exists.mp
  apply cutMany_ready
  intro i chosen
  have clean : ¬ i.val ∈ badIDs s := by
    intro bad
    have take : ¬ i.val ∈ badIDs s := by simpa using (List.mem_filter.mp chosen).2
    exact take bad
  cases h : stableAt (groundArcs s) (groundEnds s) (s.parameters+1) [i] with
  | none => exact False.elim (clean (bad_contains_uncertified s i (by simp [noCert,h])))
  | some c => rfl

private def chooseDepths (s : Scheme) (depth : Fin s.parameters → Option Nat) :
    Lexical.Assignment s.parameters :=
  let graph := Vector.ofFn (groundArcs s)
  let leaf := Vector.ofFn (groundEnds s)
  let values := Vector.ofFn (fun i => match depth i with
    | none => .any
    | some f => closedProofTree (fun j => graph[j.val]) (fun j => leaf[j.val]) f [i])
  fun p i => match p with
  | .producer => values[i.val]
  | .demand => PolarView.demandView values[i.val]

private theorem chosen_compatible (s : Scheme) (depth : Fin s.parameters → Option Nat) :
    Intro.Compatible (chooseDepths s depth) := by
  intro i
  apply PolarView.demandView_guarantees

private theorem chosen_same_at (s : Scheme) (depth other : Fin s.parameters → Option Nat)
    (i : Fin s.parameters) (same : depth i = other i) (p : Polarity) :
    chooseDepths s depth p i = chooseDepths s other p i := by
  cases p <;> simp [chooseDepths,same]

private theorem chosen_constant (s : Scheme) (f : Nat) :
    chooseDepths s (fun _ => some f) = tryPairedGroundModel s f := by
  funext p i
  cases p <;> rfl

private theorem chosen_stable_at (s : Scheme) (cert : CutOn (groundArcs s) (groundEnds s) (goodSlots s))
    (i : Fin s.parameters) (used : i ∈ goodSlots s) (x y : Nat)
    (hx : cert.cutoff ≤ x) (hy : cert.cutoff ≤ y) (p : Polarity) :
    chooseDepths s (fun _ => some x) p i = chooseDepths s (fun _ => some y) p i := by
  have eq := cert.stable i used x y hx hy
  cases p <;> simp [chooseDepths,eq]

private theorem authored_check_agrees {n : Nat} (a a' : Lexical.Assignment n) (row : Bound (Fin n))
    (same : ∀ i : Fin n, i.val ∈ authoredIDs row → ∀ p, a p i = a' p i) :
    checksAuthored a row = checksAuthored a' row := by
  cases row with
  | subtype left right =>
    simp only [checksAuthored]
    rw [GraphFreeDemand.subs_agree left a a' (fun i h => same i (List.mem_append_left _ h)),
      GraphFreeDemand.subs_agree right a a' (fun i h => same i (List.mem_append_right _ h))]
  | accepts left right =>
    simp only [checksAuthored]
    rw [GraphFreeDemand.subs_agree left a a' (fun i h => same i (List.mem_append_left _ h)),
      GraphFreeDemand.subs_agree right a a' (fun i h => same i (List.mem_append_right _ h))]

private def sideRows (s : Scheme) (bad : List Nat) (side : Bool) :
    List (Bound (Fin s.parameters)) :=
  s.bounds.filter (fun b => touching b bad == side)

private theorem side_row_seen (s : Scheme) (b : Bound (Fin s.parameters)) (side : Bool)
    (h : b ∈ sideRows s (badIDs s) side) :
    b ∈ s.bounds ∧ touching b (badIDs s) = side := by
  simpa [sideRows] using h

private def sideCheck (s : Scheme) (bad : List Nat) (side : Bool) (f : Nat) : Bool :=
  (sideRows s bad side).all (checksAuthored
    (chooseDepths s (fun i => if bad.contains i.val == side then some f else none)))

private theorem all_agrees_on {α : Type} (rows : List α) (a b : α → Bool)
    (same : ∀ item ∈ rows, a item = b item) : rows.all a = rows.all b := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true]
  exact ⟨fun yes item mem => (same item mem).symm.trans (yes item mem),
    fun yes item mem => (same item mem).trans (yes item mem)⟩

private theorem side_check_iff_constant (s : Scheme) (side : Bool) (f : Nat) :
    sideCheck s (badIDs s) side f =
      (sideRows s (badIDs s) side).all (checksAuthored (tryPairedGroundModel s f)) := by
  unfold sideCheck
  apply all_agrees_on
  intro row inSide
  obtain ⟨authored,flag⟩ := side_row_seen s row side inSide
  rw [← chosen_constant]
  apply authored_check_agrees
  intro i mention p
  apply chosen_same_at
  rw [on_selected_side s row authored i.val mention,flag]
  simp

private theorem side_keeps_legacy (s : Scheme) (f : Nat) (chosen : groundCallWitness s f = true)
    (side : Bool) : sideCheck s (badIDs s) side f = true := by
  rw [side_check_iff_constant,List.all_eq_true]
  intro row mem
  have full : verifiesOriginal s (tryPairedGroundModel s f) = true := chosen
  unfold verifiesOriginal at full
  exact List.all_eq_true.mp full row (side_row_seen s row side mem).1

private theorem good_side_stable (s : Scheme) (cert : CutOn (groundArcs s) (groundEnds s) (goodSlots s))
    (x y : Nat) (hx : cert.cutoff ≤ x) (hy : cert.cutoff ≤ y) :
    sideCheck s (badIDs s) false x = sideCheck s (badIDs s) false y := by
  rw [side_check_iff_constant,side_check_iff_constant,← chosen_constant,← chosen_constant]
  apply all_agrees_on
  intro row inSide
  obtain ⟨authored,clear⟩ := side_row_seen s row false inSide
  apply authored_check_agrees
  intro i mention p
  have chosen : i ∈ goodSlots s := by
    apply List.mem_filter.mpr
    refine ⟨by simp,?_⟩
    rw [on_selected_side s row authored i.val mention,clear]
    rfl
  exact chosen_stable_at s cert i chosen x y hx hy p

private def mergeDepths (s : Scheme) (bad : List Nat) (low high : Nat) : Lexical.Assignment s.parameters :=
  chooseDepths s (fun i => some (if bad.contains i.val then low else high))

private theorem merged_checked (s : Scheme) (low high : Nat)
    (left : sideCheck s (badIDs s) true low = true) (right : sideCheck s (badIDs s) false high = true) :
    verifiesOriginal s (mergeDepths s (badIDs s) low high) = true := by
  unfold verifiesOriginal
  apply List.all_eq_true.mpr
  intro row authored
  cases h : touching row (badIDs s) with
  | false =>
    have used : row ∈ sideRows s (badIDs s) false := List.mem_filter.mpr ⟨authored,by simp [h]⟩
    have checked := List.all_eq_true.mp ((side_check_iff_constant s false high).symm ▸ right) row used
    refine (authored_check_agrees _ _ row ?_).trans checked
    intro i occ p
    unfold mergeDepths
    rw [← chosen_constant]
    apply chosen_same_at
    rw [on_selected_side s row authored i.val occ,h]
    rfl
  | true =>
    have used : row ∈ sideRows s (badIDs s) true := List.mem_filter.mpr ⟨authored,by simp [h]⟩
    have checked := List.all_eq_true.mp ((side_check_iff_constant s true low).symm ▸ left) row used
    refine (authored_check_agrees _ _ row ?_).trans checked
    intro i occ p
    unfold mergeDepths
    rw [← chosen_constant]
    apply chosen_same_at
    rw [on_selected_side s row authored i.val occ,h]
    rfl

private abbrev uncertifiedDepths : List Nat := [2,3,4,1]

/-- Depth zero is not a positive-depth guess: it uses the bottom value
at every participating slot. It matters when a cyclic component's
closed constraints forbid keeping any visible head. -/
private def chooseUncertified (p : Nat → Bool) : Option Nat :=
  if p 0 then some 0 else uncertifiedDepths.find? p

private theorem uncertified_choice_checked (p : Nat → Bool) (f : Nat)
    (h : chooseUncertified p = some f) : p f = true := by
  unfold chooseUncertified at h
  split at h
  · have same := Option.some.inj h
    subst f
    assumption
  · exact List.find?_some h

private def splitDepths (s : Scheme) : Option (Nat × Nat) := do
  let cert ← goodCut s
  let bad := badIDs s
  let low ← chooseUncertified (sideCheck s bad true)
  let high ← (List.range (cert.cutoff+1)).find? (sideCheck s bad false)
  pure (low,high)

theorem partition_input_sound (s : Scheme) (low high : Nat)
    (yes : splitDepths s = some (low,high)) : ∃ t, s.Instance t := by
  unfold splitDepths at yes
  cases proof : goodCut s with
  | none => simp [proof] at yes
  | some cert =>
    cases l : chooseUncertified (sideCheck s (badIDs s) true) with
    | none => simp [proof,l] at yes
    | some a =>
      cases r : (List.range (cert.cutoff+1)).find? (sideCheck s (badIDs s) false) with
      | none => simp [proof,l,r] at yes
      | some b =>
        simp [proof,l,r] at yes
        rcases yes with ⟨rfl,rfl⟩
        exact original_instance s _ (chosen_compatible _ _) (merged_checked s _ _
          (uncertified_choice_checked _ _ l) (List.find?_some r))

private theorem has_find (xs : List Nat) (p : Nat → Bool) (f : Nat)
    (mem : f ∈ xs) (trueAt : p f = true) : ∃ a, xs.find? p = some a := by
  apply Option.isSome_iff_exists.mp
  rw [List.find?_isSome]
  exact ⟨f,mem,trueAt⟩

private theorem uncertified_choice_isSome (p : Nat → Bool) (f : Nat)
    (window : f = 0 ∨ f ∈ uncertifiedDepths) (hit : p f = true) :
    ∃ a, chooseUncertified p = some a := by
  by_cases bottom : p 0 = true
  · exact ⟨0,by simp [chooseUncertified,bottom]⟩
  · rcases window with same | older
    · exact False.elim (bottom (same ▸ hit))
    · obtain ⟨chosen,found⟩ := has_find _ _ f older hit
      exact ⟨chosen,by simpa [chooseUncertified,bottom] using found⟩

/-- An old global witness is sufficient for both components. The
certified component may replace its depth by the tail representative;
the other component may keep the old depth. -/
theorem partition_input_preserves_global_trials (s : Scheme)
    (old : uncertifiedDepths.any (groundCallWitness s) = true) :
    (splitDepths s).isSome = true := by
  obtain ⟨f,legacy,witness⟩ := List.any_eq_true.mp old
  obtain ⟨cert,bound⟩ := good_cut_exists s
  obtain ⟨low,left⟩ := uncertified_choice_isSome _ f (.inr legacy) (side_keeps_legacy s f witness true)
  let g := min f cert.cutoff
  have hit : sideCheck s (badIDs s) false g = true := by
    by_cases small : f ≤ cert.cutoff
    · simpa [g,Nat.min_eq_left small] using side_keeps_legacy s f witness false
    · have beyond : cert.cutoff ≤ f := by omega
      dsimp only [g]
      rw [Nat.min_eq_right beyond,good_side_stable s cert cert.cutoff f (by omega) beyond]
      exact side_keeps_legacy s f witness false
  obtain ⟨high,right⟩ := has_find _ _ g (List.mem_range.mpr (show g < cert.cutoff+1 from Nat.lt_succ_of_le (Nat.min_le_right _ _))) hit
  simp [splitDepths,bound,left,right]

/-- Record the physical connected component, including opposite-sign
occurrences of the same slot. Its finite closure consumes authored edges. -/
private def componentIDs (s : Scheme) (i : Nat) : List Nat :=
  let links := authoredLinks s
  FiniteLowerGraph.ExplicitClosure.counted (fun (seen : List Nat) j => seen.contains j)
    links.length links [i]

private theorem component_runs (s : Scheme) (i : Nat) :
    componentIDs s i = FiniteLowerGraph.ExplicitClosure.run
      (fun (seen : List Nat) j => seen.contains j) (authoredLinks s) [i] :=
  (FiniteLowerGraph.ExplicitClosure.eq_counted _ _ _ _ (Nat.le_refl _)).symm

private theorem component_self (s : Scheme) (i : Nat) : i ∈ componentIDs s i := by
  rw [component_runs]
  exact FiniteLowerGraph.ExplicitClosure.keeps _ _ _ (by simp)

private theorem component_closed (s : Scheme) (i : Nat) (edge : Nat × Nat)
    (written : edge ∈ authoredLinks s) (seen : edge.1 ∈ componentIDs s i) :
    edge.2 ∈ componentIDs s i := by
  rw [component_runs] at seen ⊢
  exact FiniteLowerGraph.ExplicitClosure.closed (fun xs j => List.contains xs j)
    contains_nat _ _ edge written seen

private theorem component_included (s : Scheme) (i j : Nat) (hit : j ∈ componentIDs s i) :
    componentIDs s j ⊆ componentIDs s i := by
  rw [component_runs s j]
  apply FiniteLowerGraph.ExplicitClosure.sound _ contains_nat _ _
  · intro x mem
    simpa using (show x=j from List.mem_singleton.mp mem) ▸ hit
  · intro e mem seen
    exact component_closed s i e mem seen

private theorem row_connected (s : Scheme) (b : Bound (Fin s.parameters))
    (written : b ∈ s.bounds) (i j : Nat) (iUsed : i ∈ authoredIDs b) (jUsed : j ∈ authoredIDs b) :
    j ∈ componentIDs s i := by
  cases ids : authoredIDs b with
  | nil => simp [ids] at iUsed
  | cons hub tail =>
    rw [ids] at iUsed jUsed
    have orig (e : Nat × Nat) (h : e ∈ hubLinks (hub::tail)) : e ∈ authoredLinks s :=
      List.mem_flatMap.mpr ⟨b,written,by simpa only [ids] using h⟩
    have atHub : hub ∈ componentIDs s i := by
      rcases List.mem_cons.mp iUsed with rfl | used
      · exact component_self s _
      · exact component_closed s i (i,hub) (orig _ (List.mem_flatMap.mpr ⟨i,used,by simp⟩))
          (component_self s i)
    rcases List.mem_cons.mp jUsed with rfl | used
    · exact atHub
    · exact component_closed s i (hub,j) (orig _ (List.mem_flatMap.mpr ⟨j,used,by simp⟩)) atHub

private def componentKey (s : Scheme) (i : Nat) : Nat := (componentIDs s i).min?.getD i

private theorem component_key_is_min (s : Scheme) (i : Nat) :
    componentKey s i ∈ componentIDs s i ∧ ∀ j ∈ componentIDs s i, componentKey s i ≤ j := by
  cases seen : (componentIDs s i).min? with
  | none =>
    have empty : componentIDs s i = [] := List.min?_eq_none_iff.mp seen
    have present := component_self s i
    rw [empty] at present
    contradiction
  | some key =>
    simpa only [componentKey,seen,Option.getD_some] using List.min?_eq_some_iff.mp seen

private theorem component_key_of_row (s : Scheme) (b : Bound (Fin s.parameters))
    (written : b ∈ s.bounds) (i j : Nat) (iUsed : i ∈ authoredIDs b) (jUsed : j ∈ authoredIDs b) :
    componentKey s i = componentKey s j := by
  apply Nat.le_antisymm
  · exact (component_key_is_min s i).2 _
      (component_included s i j (row_connected s b written i j iUsed jUsed) (component_key_is_min s j).1)
  · exact (component_key_is_min s j).2 _
      (component_included s j i (row_connected s b written j i jUsed iUsed) (component_key_is_min s i).1)

/-- Materialize a component key once per physical slot. The same table is
used for selecting roots and selecting authored rows. -/
private def componentKeys (s : Scheme) : Vector Nat s.parameters :=
  Vector.ofFn (componentKey s ∘ Fin.val)

private def keyAt (s : Scheme) (keys : Vector Nat s.parameters) (i : Nat) : Nat :=
  if h : i < s.parameters then keys[i] else i

private theorem type_key_lt {n : Nat} {p : Polarity} (t : Ty (Fin n) p) (i : Nat) :
    i ∈ GraphFreeDemand.keys t → i<n := by
  apply Ty.rec
    (motive_1 := fun _ ty => i ∈ GraphFreeDemand.keys ty → i<n)
    (motive_2 := fun _ fs => i ∈ GraphFreeDemand.rowKeys fs → i<n) (t := t)
  case param =>
    intro _ j used
    have same : i = j.val := by simpa [GraphFreeDemand.keys] using used
    exact by simpa only [same] using j.isLt
  case arrow => intro _ _ _ hl hr used; exact (List.mem_append.mp used).elim hl hr
  case union => intro _ _ hl hr used; exact (List.mem_append.mp used).elim hl hr
  case inter => intro _ _ hl hr used; exact (List.mem_append.mp used).elim hl hr
  case record => intro _ _ ih used; exact ih used
  case cons => intro _ _ _ _ hl hr used; exact (List.mem_append.mp used).elim hl hr
  all_goals simp [GraphFreeDemand.keys,GraphFreeDemand.rowKeys]

private theorem authored_id_lt (s : Scheme) (b : Bound (Fin s.parameters))
    (i : Nat) (used : i ∈ authoredIDs b) : i < s.parameters := by
  cases b <;> simp only [authoredIDs,List.mem_append] at used
  all_goals
    rcases used with ht | ht
    · exact type_key_lt _ _ ht
    · exact type_key_lt _ _ ht

private theorem at_key (s : Scheme) (row : Bound (Fin s.parameters)) (i : Nat)
    (used : i ∈ authoredIDs row) : keyAt s (componentKeys s) i = componentKey s i := by
  simp [keyAt,componentKeys,authored_id_lt s row i used]

private def componentRows (s : Scheme) (keys : Vector Nat s.parameters) (bad : List Nat)
    (tag : Nat) : List (Bound (Fin s.parameters)) :=
  (sideRows s bad true).filter (fun b => (authoredIDs b).any (fun i => keyAt s keys i == tag))

private def componentCheck (s : Scheme) (keys : Vector Nat s.parameters) (bad : List Nat)
    (tag depth : Nat) : Bool :=
  (componentRows s keys bad tag).all (checksAuthored (tryPairedGroundModel s depth))

private def componentPacket (s : Scheme) (keys : Vector Nat s.parameters) (bad : List Nat)
    (tag : Nat) : Scheme := ⟨s.parameters,componentRows s keys bad tag,.any⟩

/-- A reader may abstain, but a returned answer must determine model
existence. Inference supplies its own fixed reader at the call site. -/
def ExactComponentReader (read : Scheme → Option Bool) : Prop :=
  ∀ s v, read s = some v → (v = true ↔ ∃ t, s.Instance t)

/-- The existing exact scans recognize different written rows.
A component can use the common reader even when an unrelated
component prevented reading the whole packet at once. -/
private def exactComponent (read : Scheme → Option Bool) (s : Scheme) : Option Bool :=
  (checkFixedOutputs s).orElse (fun _ => (check s).orElse (fun _ => read s))

private theorem exact_component_answer {read : Scheme → Option Bool}
    (exactRead : ExactComponentReader read) (s : Scheme) (v : Bool)
    (seen : exactComponent read s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  cases calls : checkFixedOutputs s with
  | some answer => exact check_fixed_outputs_exact s v (by simpa [exactComponent,calls] using seen)
  | none =>
    cases fields : check s with
    | some answer => exact check_exact s v (by simpa [exactComponent,calls,fields] using seen)
    | none => exact exactRead s v (by simpa [exactComponent,calls,fields] using seen)

/-- A readable cyclic component uses the call or record scan, not a
uniform finite witness depth. Unrecognized rows still retain the former
candidate validator; failure there is not a proof of no model. -/
private def componentSolved (read : Scheme → Option Bool) (s : Scheme) (keys : Vector Nat s.parameters) (bad : List Nat)
    (tag : Nat) : Bool :=
  match exactComponent read (componentPacket s keys bad tag) with
  | some answer => answer
  | none => (chooseUncertified (componentCheck s keys bad tag)).isSome

private theorem component_candidate_instance (s : Scheme) (keys : Vector Nat s.parameters)
    (bad : List Nat) (tag depth : Nat) (hit : componentCheck s keys bad tag depth = true) :
    ∃ t, (componentPacket s keys bad tag).Instance t :=
  original_instance _ (tryPairedGroundModel s depth) (fun _ => PolarView.demandView_guarantees _) hit

private theorem component_solved_model {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (keys : Vector Nat s.parameters)
    (bad : List Nat) (tag : Nat) (yes : componentSolved read s keys bad tag = true) :
    ∃ a : Lexical.Assignment s.parameters, Intro.Compatible a ∧
      ∀ b ∈ componentRows s keys bad tag, Apply.Holds a b := by
  have witness : ∃ t, (componentPacket s keys bad tag).Instance t := by
    cases decided : exactComponent read (componentPacket s keys bad tag) with
    | some answer =>
      have success : answer = true := by simpa [componentSolved,decided] using yes
      exact (exact_component_answer exactRead _ _ decided).mp success
    | none =>
      obtain ⟨d,depth⟩ := Option.isSome_iff_exists.mp
        (by simpa [componentSolved,decided] using yes :
          (chooseUncertified (componentCheck s keys bad tag)).isSome = true)
      exact component_candidate_instance s keys bad tag d (uncertified_choice_checked _ _ depth)
  obtain ⟨_,a,compatible,holds,_⟩ := witness
  exact ⟨a,compatible,fun row used => by cases row <;> exact holds _ used⟩

private theorem component_solved_keeps_trial {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (keys : Vector Nat s.parameters)
    (bad : List Nat) (tag : Nat) (yes : (chooseUncertified (componentCheck s keys bad tag)).isSome = true) :
    componentSolved read s keys bad tag = true := by
  cases decided : exactComponent read (componentPacket s keys bad tag) with
  | none => simpa [componentSolved,decided] using yes
  | some answer =>
    obtain ⟨d,depth⟩ := Option.isSome_iff_exists.mp yes
    have win := component_candidate_instance s keys bad tag d (uncertified_choice_checked _ _ depth)
    exact (show componentSolved read s keys bad tag = answer by simp [componentSolved,decided]).trans
      ((exact_component_answer exactRead _ _ decided).mpr win)

private def chooseComponents (read : Scheme → Option Bool) (s : Scheme) (keys : Vector Nat s.parameters) (bad : List Nat) : Bool :=
  ((bad.map (keyAt s keys)).eraseDups).all (componentSolved read s keys bad)

private def componentSplit (read : Scheme → Option Bool) (s : Scheme) : Bool :=
  let bad := badIDs s
  let keys := componentKeys s
  match goodCut s with
  | none => false
  | some cert =>
    chooseComponents read s keys bad &&
      ((List.range (cert.cutoff+1)).find? (sideCheck s bad false)).isSome

private theorem component_window (p : Nat → Bool) (d : Nat)
    (h : chooseUncertified p = some d) : d = 0 ∨ d ∈ uncertifiedDepths := by
  unfold chooseUncertified at h
  split at h
  · exact Or.inl (Option.some.inj h).symm
  · exact Or.inr (List.mem_of_find?_eq_some h)

private theorem good_component_result {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (high : Nat)
    (clean : sideCheck s (badIDs s) false high = true)
    (picked : chooseComponents read s (componentKeys s) (badIDs s) = true) :
    ∃ t, s.Instance t := by
  let keys := componentKeys s
  let bad := badIDs s
  let roots := (bad.map (keyAt s keys)).eraseDups
  have localModel (tag : Nat) (included : tag ∈ roots) :
      ∃ a : Lexical.Assignment s.parameters, Intro.Compatible a ∧
        ∀ b ∈ componentRows s keys bad tag, Apply.Holds a b :=
    component_solved_model exactRead s keys bad tag (List.all_eq_true.mp picked _ included)
  let witness (tag : Nat) : Lexical.Assignment s.parameters :=
    if h : tag ∈ roots then Classical.choose (localModel tag h) else fun _ _ => .any
  have witness_ok (tag : Nat) : Intro.Compatible (witness tag) := by
    by_cases h : tag ∈ roots
    · simpa only [witness,dite_eq_left h] using (Classical.choose_spec (localModel tag h)).1
    · simpa only [witness,dite_eq_right h] using (Intro.anyCompatible (n := s.parameters))
  have witness_holds (tag : Nat) (h : tag ∈ roots) (b : Bound (Fin s.parameters))
      (read : b ∈ componentRows s keys bad tag) : Apply.Holds (witness tag) b := by
    simpa only [witness,dite_eq_left h] using (Classical.choose_spec (localModel tag h)).2 b read
  let regular := tryPairedGroundModel s high
  let a : Lexical.Assignment s.parameters := fun p i =>
    if bad.contains i.val then witness (keyAt s keys i.val) p i else regular p i
  have compatible : Intro.Compatible a := by
    intro i
    cases marked : bad.contains i.val with
    | false =>
      simp only [a,marked,Bool.false_eq_true,ite_false]
      exact PolarView.demandView_guarantees _
    | true =>
      simp only [a,marked,ite_true]
      exact witness_ok _ i
  apply original_instance s a compatible
  unfold verifiesOriginal
  apply List.all_eq_true.mpr
  intro row authored
  cases rowSide : touching row bad with
  | false =>
    have used : row ∈ sideRows s bad false := List.mem_filter.mpr ⟨authored,by simp [rowSide]⟩
    have checked := List.all_eq_true.mp ((side_check_iff_constant s false high).symm ▸ clean) row used
    refine (authored_check_agrees a _ row ?_).trans checked
    intro i mentioned p
    have clear : bad.contains i.val = false := (on_selected_side s row authored i.val mentioned).trans rowSide
    simp only [a,clear,Bool.false_eq_true,ite_false,regular]
  | true =>
    obtain ⟨j,mentionedJ,badJ⟩ := List.any_eq_true.mp rowSide
    let tag := keyAt s keys j
    have tagSeen : tag ∈ roots := by
      unfold roots
      rw [List.mem_eraseDups]
      exact List.mem_map.mpr ⟨j,(contains_nat _ _).mp badJ,rfl⟩
    have selected : row ∈ componentRows s keys bad tag := by
      unfold componentRows
      apply List.mem_filter.mpr
      exact ⟨List.mem_filter.mpr ⟨authored,by simp [rowSide]⟩,
        List.any_eq_true.mpr ⟨j,mentionedJ,by simp [tag]⟩⟩
    have checked := (checks_authored_exact (witness tag) row).mpr (witness_holds tag tagSeen row selected)
    refine (authored_check_agrees a _ row ?_).trans checked
    intro i mentioned p
    have inBad : bad.contains i.val = true := (on_selected_side s row authored i.val mentioned).trans rowSide
    have inTag : keyAt s keys i.val = tag := by
      dsimp only [keys,tag]
      rw [at_key s row i.val mentioned,at_key s row j mentionedJ]
      exact component_key_of_row s row authored i.val j mentioned mentionedJ
    simp only [a,inBad,ite_true,inTag]

private theorem component_split_sound {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (yes : componentSplit read s = true) :
    ∃ t, s.Instance t := by
  unfold componentSplit at yes
  cases known : goodCut s with
  | none => simp [known] at yes
  | some cert =>
    simp only [known,Bool.and_eq_true] at yes
    obtain ⟨high,depth⟩ := Option.isSome_iff_exists.mp yes.2
    exact good_component_result exactRead s high (List.find?_some depth) yes.1

/-- A shared trial is available to each component. Independence therefore
preserves all positives from the old two-part partition. -/
private theorem component_split_keeps {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (old : (splitDepths s).isSome = true) :
    componentSplit read s = true := by
  obtain ⟨⟨low,high⟩,used⟩ := Option.isSome_iff_exists.mp old
  unfold splitDepths at used
  unfold componentSplit
  cases known : goodCut s with
  | none => simp [known] at used
  | some cert =>
    cases first : chooseUncertified (sideCheck s (badIDs s) true) with
    | none => simp [known,first] at used
    | some d =>
      cases second : (List.range (cert.cutoff+1)).find? (sideCheck s (badIDs s) false) with
      | none => simp [known,first,second] at used
      | some g =>
        simp only [Option.isSome_some,Bool.and_true,second]
        apply List.all_eq_true.mpr
        intro root _
        apply component_solved_keeps_trial exactRead
        apply Option.isSome_iff_exists.mpr
        apply uncertified_choice_isSome _ d (component_window _ _ first)
        apply List.all_eq_true.mpr
        intro row member
        exact List.all_eq_true.mp ((side_check_iff_constant s true d).symm ▸
          uncertified_choice_checked _ _ first) row (List.mem_filter.mp member).1

/-- Isolate all rows connected to locally uncertified slots. On the
remaining rows only an input-dependent, exhaustive depth range is
checked. The computed partition is independent of candidate success. -/
def partitionInputWitnessWith (read : Scheme → Option Bool) (s : Scheme) : Bool :=
  match inputCutoff s with
  | some cut => searchDepths s 0 (cut+1)
  | none => componentSplit read s

theorem partition_input_witness_with_sound {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (yes : partitionInputWitnessWith read s = true) :
    ∃ t, s.Instance t := by
  cases known : inputCutoff s with
  | some cut =>
    obtain ⟨f,hit⟩ := (search_through_exact s cut known).mp (by simpa [partitionInputWitnessWith,known] using yes)
    exact ground_call_witness_sound s f hit
  | none =>
    exact component_split_sound exactRead s (by simpa [partitionInputWitnessWith,known] using yes)

theorem partition_input_witness_with_previous {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (yes : inputWitness s = true) : partitionInputWitnessWith read s = true := by
  cases known : inputCutoff s with
  | some cut => simpa [partitionInputWitnessWith,inputWitness,known] using yes
  | none =>
    simpa [partitionInputWitnessWith,known] using component_split_keeps exactRead s
      (partition_input_preserves_global_trials s (by simpa [inputWitness,known] using yes))

private theorem empty_exact : ExactComponentReader (fun _ => none) := by
  intro _ _ hit
  contradiction

def partitionInputWitness (s : Scheme) : Bool := partitionInputWitnessWith (fun _ => none) s

theorem partition_input_witness_sound (s : Scheme) (yes : partitionInputWitness s = true) :
    ∃ t, s.Instance t :=
  partition_input_witness_with_sound empty_exact s yes

theorem partition_input_witness_previous (s : Scheme) (yes : inputWitness s = true) :
    partitionInputWitness s = true :=
  partition_input_witness_with_previous empty_exact s yes

/-- Extending the local exact reader cannot lose any old component positive,
including those obtained by different depths in different components. -/
theorem partition_input_witness_with_extends {read : Scheme → Option Bool} (exactRead : ExactComponentReader read)
    (s : Scheme) (yes : partitionInputWitness s = true) : partitionInputWitnessWith read s = true := by
  unfold partitionInputWitness partitionInputWitnessWith at yes
  unfold partitionInputWitnessWith
  cases cut : inputCutoff s with
  | some n => simpa only [cut] using yes
  | none =>
    simp only [cut,componentSplit] at yes ⊢
    cases ready : goodCut s with
    | none => simp [ready] at yes
    | some cert =>
      simp only [ready,Bool.and_eq_true] at yes ⊢
      refine ⟨List.all_eq_true.mpr ?_,yes.2⟩
      intro root used
      have prior := List.all_eq_true.mp yes.1 root used
      let packet := componentPacket s (componentKeys s) (badIDs s) root
      cases calls : checkFixedOutputs packet with
      | some answer => simpa [chooseComponents,componentSolved,exactComponent,packet,calls] using prior
      | none =>
        cases fields : check packet with
        | some answer => simpa [chooseComponents,componentSolved,exactComponent,packet,calls,fields] using prior
        | none =>
          apply component_solved_keeps_trial exactRead
          simpa [chooseComponents,componentSolved,exactComponent,packet,calls,fields] using prior

#print axioms partition_input_witness_sound
#print axioms partition_input_witness_previous
#print axioms partition_input_witness_with_sound
#print axioms partition_input_witness_with_extends

end Yulang.Goal.FiniteRecordNetwork.GroundHorizon
