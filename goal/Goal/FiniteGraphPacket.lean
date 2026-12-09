import Goal.Lexical
import Goal.RecordOrder
import Goal.CloseWrittenType
import Goal.FiniteLowerGraph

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

/-- Every nontrivial observed path has a written source vertex and a
single demand that witnesses it there. This argument does not use an
order-reflection lemma for arbitrary producer views. -/
private theorem demand_has_provenance {n : Nat} (next : Network n) (a : Fin n → MonoTy)
    (edges : WeakEdges next a) (fuel : Nat) (scope : Scope n) (k : Nat) (q : Probe)
    (seen : q.holdsAt CastTable.empty k (required next fuel scope)) :
    q = .trivial ∨ ∃ i ∈ scope, ∃ d : Demand,
      q.holdsAt CastTable.empty k d ∧ Accepts CastTable.empty (a i) d := by
  induction fuel generalizing scope q with
  | zero =>
    left
    cases k <;> cases q <;> first | rfl | exact False.elim seen
  | succ fuel ih =>
    cases names : keys next scope with
    | nil =>
      left
      have empty : q.holdsAt CastTable.empty k (.any : Demand) := by simpa [build,names] using seen
      cases k <;> cases q <;> first | rfl | exact False.elim empty
    | cons f fs =>
      simp only [build,names] at seen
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
        obtain ⟨child,found,nested⟩ := (holds_field _ _ _ _ _).mp seen
        rw [fields_read] at found
        by_cases present : label ∈ f::fs
        · have same : required next fuel (targets next scope label) = child := by simpa [present] using found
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

private theorem needs_for_model {n : Nat} (next : Network n) (assign : Fin n → MonoTy)
    (edges : WeakEdges next assign) (cap : Nat) (i : Fin n) :
    Accepts CastTable.empty (assign i) (required next cap [i]) := by
  intro k q seen
  rcases demand_has_provenance next assign edges cap [i] k q seen with rfl | prov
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

private theorem compiled_exact {n : Nat} (rows : List (Clause n)) :
    (∃ a : Assignment n, Intro.Compatible a ∧ ∀ c ∈ rows, c.Holds a) ↔
      ∀ s ∈ ingress rows,
        Accepts CastTable.empty s.2 (required (outgoing rows) (cutoff (ingress rows)) [s.1]) := by
  let next := outgoing rows
  let seeds := ingress rows
  let limit := cutoff seeds
  constructor
  · rintro ⟨a,agree,all⟩ ⟨i,p⟩ mem
    have jump :
        ∀ i j, FiniteLowerGraph.reached (aliases rows) n i j = true →
          ∀ d, Accepts CastTable.empty (a .producer j) d → Accepts CastTable.empty (a .producer i) d := by
      apply FiniteLowerGraph.reach_relation _ n
        (fun i j => ∀ d, Accepts CastTable.empty (a .producer j) d →
          Accepts CastTable.empty (a .producer i) d)
      · exact fun _ _ h => h
      · exact fun left right d h => left d (right d h)
      · rintro ⟨i,j⟩ listed
        obtain ⟨sign,seen⟩ := (aliases_iff rows i j).mp listed
        have valid := all (.alias i j sign) seen
        cases sign with
        | false => exact valid CastTable.empty
        | true =>
          intro d h k q tested
          exact valid k q (agree j CastTable.empty k q (h k q tested))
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

/- Test the same unfolding on the actual finite source tree without
constructing the potentially exponential tree of required labels. -/
mutual
  private def seedCheck {n : Nat} (next : Network n) :
      {p : Polarity} → Ty Empty p → Nat → Scope n → Bool
    | _,_,0,_ => true
    | .producer,.never,_+1,_ => true
    | .producer,.union left right,k+1,i =>
      seedCheck next left (k+1) i && seedCheck next right (k+1) i
    | .producer,.record written,k+1,i =>
      (keys next i).all (fun label => fieldCheck next written k label (targets next i label))
    | _,_,_+1,i => (keys next i).isEmpty
  termination_by structural _ t _ _ => t

  private def fieldCheck {n : Nat} (next : Network n) :
      {p : Polarity} → RecordTy Empty p → Nat → Nat → Scope n → Bool
    | _,.nil,_,_,_ => false
    | _,.cons key value rest,k,label,j =>
      if key = label then seedCheck next value k j
      else fieldCheck next rest k label j
  termination_by structural _ row _ _ _ => row
end

private def SeedCheckExact {n : Nat} (next : Network n) {p : Polarity} (source : Ty Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ k i, seedCheck next source k i = true ↔
    Accepts CastTable.empty source (required next k i)

private def FieldCheckExact {n : Nat} (next : Network n) {p : Polarity} (rs : RecordTy Empty p) : Prop :=
  match p with
  | .demand => True
  | .producer => ∀ k l i, fieldCheck next rs k l i = true ↔
    ∃ child, fieldAt rs l = some child ∧ Accepts CastTable.empty child (required next k i)

private theorem seed_check_exact {n : Nat} (next : Network n) (source : MonoTy) : SeedCheckExact next source := by
  have emptyRoot (s : MonoTy) (i : Scope n) (k : Nat) (q : Probe)
      (has : Accepts CastTable.empty s (required next (k+1) i))
      {e : Nat} {rest : List Nat} (seen : keys next i = e::rest)
      (isRecords : q = .records) : q.holdsAt CastTable.empty 0 s := by
    subst q
    exact has 0 .records (by simp [build,seen,Probe.holdsAt,Probe.step])
  apply Ty.rec (motive_1 := fun _ t => SeedCheckExact next t)
    (motive_2 := fun _ row => FieldCheckExact next row) (t := source)
  case param => intro _ x; exact nomatch x
  case never =>
    intro p
    cases p with
    | demand => trivial
    | producer =>
      intro k i
      cases k <;> exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => rfl⟩
  case union =>
    intro l r left right k i
    cases k with
    | zero => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => rfl⟩
    | succ k =>
      simp only [seedCheck,Bool.and_eq_true_iff]
      exact (and_congr (left (k+1) i) (right (k+1) i)).trans (Order.accepts_union_iff _ _ _ _).symm
  case inter => intros; exact True.intro
  case record =>
    intro p fs fields
    cases p with
    | demand => trivial
    | producer =>
      intro k i
      cases k with
      | zero => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => rfl⟩
      | succ k =>
        cases row : keys next i with
        | nil =>
          rw [show seedCheck next (.record fs) (k+1) i = true by simp [seedCheck,row]]
          exact ⟨fun _ => by simpa [build,row] using FunctionOrder.acceptsAny CastTable.empty (.record fs),
            fun _ => rfl⟩
        | cons top rest =>
          change (keys next i).all _ = true ↔ _
          rw [List.all_eq_true]
          simp only [build,row]
          rw [RecordOrder.record_acceptance]
          constructor
          · intro all label need read
            rw [fields_read] at read
            by_cases selected : label ∈ top::rest
            · have eq : required next k (targets next i label) = need := by simpa [selected] using read
              subst need
              exact (fields k label (targets next i label)).mp (all label selected)
            · simp [selected] at read
          · intro all l member
            apply (fields k l (targets next i l)).mpr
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
      | zero => exact ⟨fun _ => FunctionOrder.acceptsAny _ _,fun _ => rfl⟩
      | succ fuel =>
        cases seen : keys next i with
        | nil =>
          constructor
          · intro _
            rw [show required next (fuel+1) i = .any by simp [build,seen]]
            exact FunctionOrder.acceptsAny _ _
          · intro _
            simp [seedCheck,seen]
        | cons entry rest =>
          constructor
          · simp [seedCheck,seen]
          · intro yes
            have impossible := emptyRoot _ i fuel .records yes seen rfl
            simp [Probe.holdsAt,Probe.step] at impossible

private def scanSeeds {n : Nat} (rows : List (Clause n)) : Bool :=
  let graph := Vector.ofFn (outgoing rows)
  let next : Network n := fun i => graph[i.val]
  let seeds := ingress rows
  let cap := cutoff seeds
  seeds.all (fun (i,p) => seedCheck next p cap [i])

private theorem scanSeeds_unfold {n : Nat} (rows : List (Clause n)) :
    scanSeeds rows = (ingress rows).all (fun (i,p) =>
      seedCheck (outgoing rows) p (cutoff (ingress rows)) [i]) := by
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
          seedCheck (outgoing rows) p (cutoff (ingress rows)) [i]) = v := by
      simpa [check,named,scanSeeds_unfold] using found
    rw [← eq,List.all_eq_true]
    have tests :
        (∀ p ∈ ingress rows, seedCheck (outgoing rows) p.2 (cutoff (ingress rows)) [p.1] = true) ↔
        (∃ a : Assignment s.parameters, Intro.Compatible a ∧ ∀ c ∈ rows, c.Holds a) := by
      rw [compiled_exact rows]
      constructor
      · intro all p used
        exact (seed_check_exact _ p.2 _ _).mp (all p used)
      · intro all p used
        exact (seed_check_exact _ p.2 _ _).mpr (all p used)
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

end Yulang.Goal.FiniteRecordNetwork
