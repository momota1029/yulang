import Goal.Lexical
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

private def cutoff {n : Nat} (seeds : List (Fin n × MonoTy)) : Nat :=
  (seeds.foldl (fun largest s => max largest (GroundCheck.nodeCount s.2)) 0)+1

private theorem ingress_below_cutoff {n : Nat} (seeds : List (Fin n × MonoTy)) (s : Fin n × MonoTy)
    (mem : s ∈ seeds) : GroundCheck.nodeCount s.2 < cutoff seeds := by
  have accumulating (xs : List (Fin n × MonoTy)) (start : Nat) (forAll : s ∈ xs ∨
      GroundCheck.nodeCount s.2 ≤ start) :
      GroundCheck.nodeCount s.2 ≤ xs.foldl (fun k x => max k (GroundCheck.nodeCount x.2)) start := by
    induction xs generalizing start with
    | nil => simpa using forAll
    | cons entry rest ih =>
      apply ih
      rcases forAll with member | prev
      · rcases List.mem_cons.mp member with rfl | later
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl later
      · exact .inr (Nat.le_trans prev (Nat.le_max_left _ _))
  exact Nat.lt_succ_of_le (accumulating seeds 0 (.inl mem))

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
      GroundCheck.nodeCount t < l → GroundCheck.nodeCount t < r →
        seedCheck next leaf a t l i = seedCheck next leaf b t r i

private def FieldStable {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    {p : Polarity} (fs : RecordTy Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ (a b : Demand) (l r : Nat) (label : Nat) (i : Scope n),
      GroundCheck.fieldCount fs < l → GroundCheck.fieldCount fs < r →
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
    simp only [GroundCheck.nodeCount] at hl hr
    simp only [seedCheck]
    rw [left a b (l+1) (r+1) i (by omega) (by omega),right a b (l+1) (r+1) i (by omega) (by omega)]
  case record =>
    intro p fs follows
    cases p
    · intro a b l r i hl hr
      cases l <;> cases r <;> try omega
      simp only [GroundCheck.nodeCount] at hl hr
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
      simp only [GroundCheck.fieldCount] at hf hg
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
theorem finite_source_cut_independent {n : Nat} (next : Network n) (leaf : Fin n → List Demand)
    (t : MonoTy) (i : Scope n) (l r : Nat) (a b : Demand)
    (left : GroundCheck.nodeCount t < l) (right : GroundCheck.nodeCount t < r) :
    Accepts CastTable.empty t (mixedNeed next leaf a l i) ↔
      Accepts CastTable.empty t (mixedNeed next leaf b r i) := by
  rw [← seed_check_exact next leaf a t l i, ← seed_check_exact next leaf b t r i]
  rw [seed_stable next leaf t a b l r i left right]

#print axioms finite_source_cut_independent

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

private theorem terminal_sound {n : Nat} (b : Bound (Fin n)) (i : Fin n)
    (d : Demand) (read : terminal b = some (i,d)) (a : Assignment n)
    (held : Apply.Holds a b) : Accepts CastTable.empty (a .producer i) d := by
  unfold terminal at read
  split at read
  · rename_i j req
    cases h : CloseWrittenType.close req with
    | none => simp [h] at read
    | some value =>
      have eq : (j,value) = (i,d) := Option.some.inj (by simpa only [h,Option.map_some] using read)
      cases eq
      simpa only [Apply.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ h] using held
  · rename_i j req
    cases h : ProjectionGraph.SignedPaths.closedCeilingDemand req with
    | none => simp [h] at read
    | some value =>
      have eq : (j,value) = (i,d) := Option.some.inj (by simpa only [h,Option.map_some] using read)
      cases eq
      exact (ProjectionGraph.SignedPaths.closed_ceiling_exact req _ h a (a .producer i)).mp held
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
      exact terminal_sound b i d read a (held b written)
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
      else if rest.all (fun d => decide (d = head)) then PolarView.producerView head else .never

private def mixedAssignment {n : Nat} (rows : List (Clause n)) (ts : List (Fin n × Demand))
    (limit : Nat) : Assignment n :=
  let next := Vector.ofFn (outgoing rows)
  let leaf := Vector.ofFn (closedNeeds rows ts)
  let witness := Vector.ofFn (fun i =>
    let d := mixedNeed (fun j => next[j.val]) (fun j => leaf[j.val]) .never limit [i]
    buildNeutral (GroundCheck.nodeCount d + 1) [d])
  fun p i =>
    match p with
    | .producer => witness[i.val]
    | .demand => PolarView.demandView witness[i.val]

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

/-- A mixed terminal and its surrounding labelled network are checked
together. An inconclusive certificate leaves all existing routes available. -/
private def hasStructuralCycle {n : Nat} (rows : List (Clause n)) : Bool :=
  let links := rows.filterMap (fun c => match c with
    | .edge i _ j | .alias i j _ => some (i,j)
    | _ => none)
  let graph : FiniteLowerGraph.Problem n := ⟨links,[],[],[]⟩
  rows.any (fun c => match c with
    | .edge i _ j => FiniteLowerGraph.sparseReached graph j i
    | _ => false)

def checkMixed (s : Scheme) : Option Bool :=
  let rows := s.bounds.filterMap decode
  let terms := s.bounds.filterMap terminal
  if terms.isEmpty || ! hasStructuralCycle rows then none else
    let cap := cutoff (ingress rows)
    if ! mixedScan rows terms cap then some false else
      let labels := (rows.filterMap (fun c =>
        match c with | .edge _ label _ => some label | _ => none)).eraseDups
      if cap > 24 || decide (labels.length ^ cap > 4096) then none else
        let proposal := mixedAssignment rows terms cap
        if verifiesOriginal s proposal then some true else none

theorem check_mixed_exact (s : Scheme) (v : Bool) (result : checkMixed s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  unfold checkMixed at result
  dsimp only at result
  split at result
  · contradiction
  · split at result
    · rename_i fail
      cases result
      exact ⟨fun impossible => False.elim (Bool.false_ne_true impossible),fun inst =>
        False.elim (mixed_rejects s _ (by simpa only [Bool.not_eq_true'] using fail) inst)⟩
    · split at result
      · contradiction
      · split at result
        · rename_i yes
          cases result
          exact ⟨fun _ => original_instance s _ (fun _ => PolarView.demandView_guarantees _) yes,
            fun _ => rfl⟩
        · contradiction

#print axioms check_mixed_exact

end Yulang.Goal.FiniteRecordNetwork
