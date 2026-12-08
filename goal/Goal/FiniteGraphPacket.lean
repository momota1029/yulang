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
