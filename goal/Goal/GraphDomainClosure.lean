import Goal.GraphClosedCall
import Goal.FiniteLowerGraph
import Goal.MonomorphicCtor
import Goal.CloseWrittenType

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphDomainClosure

open Lexical GraphClosedCall CloseWrittenType GraphFreeDemand FiniteLowerGraph

def aliasEdge {n : Nat} : Clause n → Option (Fin n × Fin n)
  | .call target (.param source) _ _ => some (source,target)
  | _ => none

def lowerDomain {n : Nat} : Clause n → Option (Fin n × Demand)
  | .call target d _ _ => (close d).map (fun need => (target,need))
  | _ => none

def pinsAt {n : Nat} : Clause n → List Nat
  | .call _ (.param _) l r => keys l ++ keys r
  | cl => GraphClosedCall.marked cl

def pins {n : Nat} (program : List (Clause n)) : List Nat := program.flatMap pinsAt

def admissible {n : Nat} (pin : List Nat) : Clause n → Bool
  | .call target (.param source) _ _ => !pin.contains source.val && !pin.contains target.val
  | .call target d _ _ => (close d).isSome && !pin.contains target.val
  | .accept target _ => !pin.contains target.val
  | .raw _ => true

def safe {n : Nat} (program : List (Clause n)) : Bool :=
  program.all (admissible (pins program))

def active (s : Scheme) : Bool :=
  let program := s.bounds.map GraphClosedCall.read
  safe program && program.any (fun c => (aliasEdge c).isSome)

def demandsGraph {n : Nat} (program : List (Clause n)) : Problem n :=
  ⟨program.filterMap aliasEdge,[],[],[]⟩

def inherited {n : Nat} (program : List (Clause n)) (i : Fin n) : List Demand :=
  valuesAt (sparseRows (demandsGraph program) (program.filterMap lowerDomain)) i

theorem inherited_eq {n : Nat} (program : List (Clause n)) (i : Fin n) :
    inherited program i =
      ((program.filterMap lowerDomain).filter (fun e => reached (demandsGraph program) n e.1 i)).map Prod.snd :=
  valuesAt_eq _ _ _

theorem demand_inheritance_edge {n : Nat} (program : List (Clause n))
    (i j : Fin n) (left right : Ty (Fin n) .producer)
    (seen : Clause.call j (.param i) left right ∈ program)
    (d : Demand) (prior : d ∈ inherited program i) : d ∈ inherited program j := by
  rw [inherited_eq] at prior ⊢
  obtain ⟨seed,proven,rfl⟩ := List.mem_map.mp prior
  obtain ⟨ground,path⟩ := List.mem_filter.mp proven
  let graph := demandsGraph program
  have edge : (i,j) ∈ graph.links := List.mem_filterMap.mpr ⟨_,seen,rfl⟩
  have through := reaches_after_edge graph n (closes_at_slots graph) seed.1 (i,j) edge path
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨ground,through⟩,rfl⟩

theorem demand_inheritance_seed {n : Nat} (program : List (Clause n))
    (i : Fin n) (t : Ty (Fin n) .demand) (d : Demand) (l r : Ty (Fin n) .producer)
    (seen : Clause.call i t l r ∈ program) (solid : close t = some d) : d ∈ inherited program i := by
  have seed : (i,d) ∈ program.filterMap lowerDomain :=
    List.mem_filterMap.mpr ⟨_,seen,by simp [lowerDomain,solid]⟩
  rw [inherited_eq]
  exact List.mem_map.mpr ⟨_,List.mem_filter.mpr ⟨seed,reaches_self _ _ _⟩,rfl⟩

private theorem edge_from_call {n : Nat} (program : List (Clause n))
    (e : Fin n × Fin n) (seen : e ∈ (demandsGraph program).links) :
    ∃ l r, Clause.call e.2 (.param e.1) l r ∈ program := by
  obtain ⟨c,there,matchE⟩ := List.mem_filterMap.mp seen
  cases c with
  | call i d l r =>
    cases d <;> try (simp [aliasEdge] at matchE; done)
    rename_i j
    have row : (j,i) = e := Option.some.inj matchE
    subst e
    exact ⟨l,r,there⟩
  | accept | raw => simp [aliasEdge] at matchE

private theorem seed_from_call {n : Nat} (program : List (Clause n))
    (e : Fin n × Demand) (seen : e ∈ program.filterMap lowerDomain) :
    ∃ d l r, Clause.call e.1 d l r ∈ program ∧ close d = some e.2 := by
  obtain ⟨c,there,matchE⟩ := List.mem_filterMap.mp seen
  cases c with
  | call i domain l r =>
    cases read : close domain with
    | none => simp [lowerDomain,read] at matchE
    | some d =>
      have row : (i,d) = e := by simpa [lowerDomain,read] using matchE
      subst e
      exact ⟨domain,l,r,there,read⟩
  | accept | raw => simp [lowerDomain] at matchE

/-- A model must propagate argument acceptance *against* each demand
dependency. This reads an actual reachability row and is valid even
when there are strongly connected components. -/
theorem along_model {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (valid : ClauseTruth program a) (value : MonoTy) (origin : Fin n)
    (steps : Nat) (target : Fin n)
    (edge : reached (demandsGraph program) steps origin target = true)
    (accepted : Accepts CastTable.empty value (a .demand target)) :
    Accepts CastTable.empty value (a .demand origin) := by
  induction steps generalizing target with
  | zero =>
    have same : origin.val = target.val := by simpa [reached,reachVector] using edge
    simpa only [Fin.ext same] using accepted
  | succ steps ih =>
    simp only [reached,reachVector,propagate,Vector.getElem_ofFn] at edge
    rcases Bool.or_eq_true_iff.mp edge with prior | added
    · exact ih target prior accepted
    · obtain ⟨line,seen,checked⟩ := List.any_eq_true.mp added
      obtain ⟨targetId,arrived⟩ := Bool.and_eq_true_iff.mp checked
      have eq : line.2 = target := Fin.ext (beq_iff_eq.mp targetId)
      obtain ⟨l,r,written⟩ := edge_from_call program line seen
      have there : Accepts CastTable.empty value (a .demand line.2) := eq.symm ▸ accepted
      have back : Accepts CastTable.empty value (a .demand line.1) :=
        FunctionOrder.sub_arrow_accepts_argument (valid _ written) there
      exact ih line.1 arrived back

theorem needs_inherited {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (valid : ClauseTruth program a) (p : MonoTy) (i : Fin n)
    (accepted : Accepts CastTable.empty p (a .demand i)) :
    ∀ d ∈ inherited program i, Accepts CastTable.empty p d := by
  intro d h
  rw [inherited_eq] at h
  obtain ⟨row,known,rfl⟩ := List.mem_map.mp h
  obtain ⟨source,path⟩ := List.mem_filter.mp known
  obtain ⟨symbol,l,r,written,closed⟩ := seed_from_call program row source
  have acceptsRow := along_model program a valid p row.1 n i path accepted
  have exactSeed : Accepts CastTable.empty p (symbol.subst a) :=
    FunctionOrder.sub_arrow_accepts_argument (valid _ written) acceptsRow
  simpa only [closed_subst symbol row.2 closed a] using exactSeed

/-- One row per written constraint. Even an acceptance with many
inherited requirements is represented once, by their closed meet. -/
def reduceWith {n : Nat} (lookup : Fin n → List Demand) : Clause n → Bound (Fin n)
  | .call _ _ l r => .subtype l r
  | .accept i p => .accepts p (MonomorphicCtor.liftClosed (demandMeet (lookup i)))
  | .raw b => b

def reduce {n : Nat} (program : List (Clause n)) : Clause n → Bound (Fin n) :=
  reduceWith (inherited program)

theorem restrict_model {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (valid : ClauseTruth program a) : BoundTruth (program.map (reduce program)) a := by
  intro b used
  obtain ⟨c,seen,rfl⟩ := List.mem_map.mp used
  have row := valid c seen
  cases c with
  | raw r => exact row
  | call i d l r => exact FunctionOrder.sub_arrow_result row
  | accept i p =>
    have clean := (meet_acceptance (p.subst a) (inherited program i)).mpr
      (needs_inherited program a valid (p.subst a) i row)
    simpa only [reduce,reduceWith,Apply.Holds,MonomorphicCtor.subst_lift_closed] using clean

def complete {n : Nat} (program : List (Clause n)) (a : Assignment n) : Assignment n :=
  fun p i => if (pins program).contains i.val then a p i else
    match p with
    | .producer => .any
    | .demand => demandMeet (inherited program i)

private theorem agrees {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (i : Fin n) (yes : i.val ∈ pins program) (p : Polarity) : complete program a p i = a p i :=
  by simp [complete,yes]

private theorem unchanged {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (c : Clause n) (seen : c ∈ program) {p : Polarity} (t : Ty (Fin n) p)
    (each : ∀ j ∈ keys t, j ∈ pinsAt c) : t.subst (complete program a) = t.subst a :=
  subs_agree t _ a (fun i h =>
    agrees program a i (List.mem_flatMap.mpr ⟨c,seen,each _ h⟩))

private theorem compatible {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (good : Intro.Compatible a) : Intro.Compatible (complete program a) := by
  intro i c k q h
  by_cases member : i.val ∈ pins program
  · simp only [agrees program a i member] at h ⊢
    exact good _ _ _ _ h
  · simp only [complete,List.contains_iff_mem,member,ite_false] at h ⊢
    cases k <;> cases q <;> first | contradiction | exact CastExtension.triv _ _ _

private theorem demand_for {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (i : Fin n) (fresh : i.val ∉ pins program) :
    complete program a .demand i = demandMeet (inherited program i) := by simp [complete,fresh]


private theorem call_eligible {n : Nat} (pin : List Nat) (i : Fin n)
    (d : Ty (Fin n) .demand) (l r : Ty (Fin n) .producer)
    (good : admissible pin (.call i d l r) = true) :
    i.val ∉ pin ∧
      ((∃ j, d = .param j ∧ j.val ∉ pin) ∨ ∃ value, close d = some value) := by
  cases d with
  | param j =>
    have both : j.val ∉ pin ∧ i.val ∉ pin := by simpa [admissible] using good
    exact ⟨both.2,.inl ⟨j,rfl,both.1⟩⟩
  | _ =>
    simp only [admissible,Bool.and_eq_true] at good
    obtain ⟨known,unmarked⟩ := good
    have free : i.val ∉ pin := by simpa using unmarked
    cases closed : close _ with
    | none => simp [closed] at known
    | some d => exact ⟨free,.inr ⟨d,rfl⟩⟩

private theorem meet_inclusion (old new : List Demand)
    (kept : ∀ d ∈ old, d ∈ new) (c : CastTable) (k : Nat) (q : Probe)
    (seen : q.holdsAt c k (demandMeet old)) : q.holdsAt c k (demandMeet new) := by
  induction old with
  | nil =>
    have isTrivial : q = .trivial := by cases k <;> cases q <;> first | contradiction | rfl
    subst q
    exact CastExtension.triv _ _ _
  | cons d rest ih =>
    rcases (Order.demand_inter_probes _ _ _ _ _).mp seen with head | tail
    · exact meet_observes new d (kept _ List.mem_cons_self) c k q head
    · exact ih (fun v seen => kept v (List.mem_cons_of_mem _ seen)) tail

theorem reconstruct {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (supported : safe program = true)
    (good : BoundTruth (program.map (reduce program)) a) :
    ClauseTruth program (complete program a) := by
  intro c authored
  have shape : admissible (pins program) c = true := List.all_eq_true.mp supported c authored
  have inheritedRow : Apply.Holds a (reduce program c) :=
    good _ (List.mem_map.mpr ⟨c,authored,rfl⟩)
  cases c with
  | raw b =>
    have yes : Apply.Holds a b := inheritedRow
    cases b with
    | subtype p q =>
      have l := unchanged program a _ authored p (fun _ h => List.mem_append_left _ h)
      have r := unchanged program a _ authored q (fun _ h => List.mem_append_right _ h)
      simpa only [Clause.Holds,Apply.Holds,l,r] using yes
    | accepts p q =>
      have l := unchanged program a _ authored p (fun _ h => List.mem_append_left _ h)
      have r := unchanged program a _ authored q (fun _ h => List.mem_append_right _ h)
      simpa only [Clause.Holds,Apply.Holds,l,r] using yes
  | call i d l r =>
    have left := unchanged program a _ authored l (fun _ h => by
      cases d <;> first | exact List.mem_append_left _ h |
        exact List.mem_append_right _ (List.mem_append_left _ h))
    have right := unchanged program a _ authored r (fun _ h => by
      cases d <;> first | exact List.mem_append_right _ h |
        exact List.mem_append_right _ (List.mem_append_right _ h))
    have outputs : Subtype (l.subst a) (r.subst a) := inheritedRow
    obtain ⟨fresh,source⟩ := call_eligible _ i d l r shape
    change Subtype (.arrow (d.subst (complete program a)) (l.subst (complete program a)))
      (.arrow (complete program a .demand i) (r.subst (complete program a)))
    rw [left,right,demand_for program a i fresh]
    rcases source with ⟨j,rfl,otherFresh⟩ | ⟨closed,seen⟩
    · rw [Ty.subst,demand_for program a j otherFresh]
      have changes : ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k (demandMeet (inherited program j)) →
          q.holdsAt CastTable.empty k (demandMeet (inherited program i)) :=
        meet_inclusion _ _ (demand_inheritance_edge program j i l r authored) CastTable.empty
      exact Order.subtype_trans (FunctionOrder.arrow_domain _ changes)
        (FunctionOrder.arrow_result outputs _)
    · rw [closed_subst d closed seen (complete program a)]
      have need := demand_inheritance_seed program i d closed l r authored seen
      have changes : ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k closed →
          q.holdsAt CastTable.empty k (demandMeet (inherited program i)) :=
        fun k q h => meet_observes _ _ need CastTable.empty k q h
      exact Order.subtype_trans (FunctionOrder.arrow_domain _ changes)
        (FunctionOrder.arrow_result outputs _)
  | accept i p =>
    have fresh : i.val ∉ pins program := by simpa [admissible] using shape
    have source := unchanged program a _ authored p (fun _ h => h)
    change Accepts CastTable.empty (p.subst (complete program a)) (complete program a .demand i)
    rw [source,demand_for program a i fresh]
    simpa only [reduce,reduceWith,Apply.Holds,MonomorphicCtor.subst_lift_closed] using inheritedRow

def prepare (s : Scheme) : Scheme :=
  let program := s.bounds.map GraphClosedCall.read
  let cached := sparseRows (demandsGraph program) (program.filterMap lowerDomain)
  ⟨s.parameters,program.map (reduceWith (valuesAt cached)),s.body⟩

theorem prepare_bound_count (s : Scheme) :
    (prepare s).bounds.length = s.bounds.length := by simp [prepare]

/-- Exact for the demand-only graph grammar, including cycles. The
closed arguments and bounds are still checked by subsequent ordinary
graph decision; a pinned or structured symbolic input takes another route. -/
theorem prepare_equisatisfiable (s : Scheme) (front : active s = true) :
    (∃ t, (prepare s).Instance t) ↔ ∃ t, s.Instance t := by
  let program := s.bounds.map GraphClosedCall.read
  have safeProgram : safe program = true := (Bool.and_eq_true_iff.mp front).1
  constructor
  · rintro ⟨_,a,good,holds,_⟩
    let built := complete program a
    refine ⟨s.body.subst built,built,compatible program a good,?_,rfl⟩
    intro b seen
    have checked : BoundTruth (program.map (reduce program)) a := by
      intro c written
      cases c <;> exact holds _ written
    have full := reconstruct program a safeProgram checked
    have readback := (read_exact built b).mp (full _ (List.mem_map.mpr ⟨b,seen,rfl⟩))
    cases b <;> exact readback
  · rintro ⟨t,a,good,holds,body⟩
    have each : ClauseTruth program a := by
      intro c seen
      obtain ⟨b,used,rfl⟩ := List.mem_map.mp seen
      exact (read_exact a b).mpr (by cases b <;> exact holds _ used)
    refine ⟨t,a,good,?_,body⟩
    intro c used
    have residual := restrict_model program a each c used
    cases c <;> exact residual

#print axioms prepare_bound_count
#print axioms prepare_equisatisfiable
#print axioms demand_inheritance_edge

end Yulang.Goal.GraphDomainClosure
