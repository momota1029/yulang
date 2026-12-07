import Yulang.I143ConflictWitness686

/-! Full checking of a candidate whose support is a supplied finite
list of occurrences. A transport leaving that list is checked against
the empty exterior, not silently discarded. -/
namespace Yulang.I143.C686.FiniteConflictCheck
open Common (Occurrence Row)
open CommonSignedChoiceSolver (Problem)
open CommonSignedChoicePreparation (Clause)
open ConflictWitness (Edge Legal)

def locations (n : Nat) (U : List Occurrence) : List (Fin n × Occurrence) :=
  (List.ofFn (id : Fin n → Fin n)).flatMap fun i => U.map fun p => (i,p)

theorem in_universe (U : List Occurrence) (i : Fin n) (p : Occurrence) :
    (i,p) ∈ locations n U ↔ p ∈ U := by
  constructor
  · intro h
    obtain ⟨a,_,m⟩ := List.mem_flatMap.mp h
    obtain ⟨v,m,e⟩ := List.mem_map.mp m
    have same : v = p := congrArg Prod.snd e
    exact same ▸ m
  · intro m
    exact List.mem_flatMap.mpr ⟨i,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_map.mpr ⟨p,m,rfl⟩⟩

def read (chosen : List (Fin n × Occurrence)) (i : Fin n) (p : Occurrence) : Bool :=
  chosen.contains (i,p)

def rows (chosen : List (Fin n × Occurrence)) : Fin n → Row :=
  fun i p => read chosen i p = true

theorem row_mem (chosen : List (Fin n × Occurrence)) (i : Fin n) (p : Occurrence) :
    rows chosen i p ↔ (i,p) ∈ chosen :=
  List.contains_iff_mem

def atom (chosen : List (Fin n × Occurrence)) (c : Clause n) (p : Occurrence) : Bool :=
  !read chosen c.source p ||
    match c.action.run p with
    | none => true
    | some q => c.targets.any (fun i => read chosen i q)

def flow (U : List Occurrence) (chosen : List (Fin n × Occurrence)) (p : Problem n) : Bool :=
  (p.clauses.all fun c => U.all (atom chosen c)) && (p.heads.all fun s => read chosen s.1 s.2)

def conflict (U : List Occurrence) (chosen : List (Fin n × Occurrence)) (edges : List (Edge n)) : Bool :=
  edges.all fun e => U.all fun p => !(read chosen e.1 p && read chosen e.2 p)

theorem flow_exact (U : List Occurrence) (chosen : List (Fin n × Occurrence)) (p : Problem n)
    (within : chosen ⊆ locations n U) : flow U chosen p = true ↔ p.Models (rows chosen) := by
  rw [flow,Bool.and_eq_true]
  constructor
  · rintro ⟨tests,required⟩
    refine ⟨?_,fun s use => List.all_eq_true.mp required s use⟩
    intro c listed a b occurs step
    have ins : a ∈ U := (in_universe U c.source a).mp (within ((row_mem _ _ _).mp occurs))
    have localTest := List.all_eq_true.mp (List.all_eq_true.mp tests c listed) a ins
    change read chosen c.source a = true at occurs
    simpa only [atom,occurs,step,Bool.not_true,Bool.false_or,List.any_eq_true,rows] using localTest
  · intro h
    refine ⟨List.all_eq_true.mpr ?_,List.all_eq_true.mpr h.2⟩
    intro c cMem
    apply List.all_eq_true.mpr
    intro a _
    cases live : read chosen c.source a with
    | false => simp [atom,live]
    | true =>
      cases step : c.action.run a with
      | none => simp [atom,live,step]
      | some b =>
        have yes := h.1 c cMem a b live step
        simpa only [atom,live,step,Bool.not_true,Bool.false_or,List.any_eq_true,rows] using yes

theorem conflict_exact (U : List Occurrence) (chosen : List (Fin n × Occurrence)) (edges : List (Edge n))
    (within : chosen ⊆ locations n U) : conflict U chosen edges = true ↔ Legal edges (rows chosen) := by
  constructor
  · intro test e included p h
    have ins : p ∈ U := (in_universe U e.1 p).mp (within ((row_mem _ _ _).mp h.1))
    have no := List.all_eq_true.mp (List.all_eq_true.mp test e included) p ins
    change (!(read chosen e.1 p && read chosen e.2 p)) = true at no
    have a : read chosen e.1 p = true := h.1
    have b : read chosen e.2 p = true := h.2
    rw [a,b] at no
    contradiction
  · intro legal
    apply List.all_eq_true.mpr
    intro e included
    apply List.all_eq_true.mpr
    intro p _
    have no := legal e included p
    cases a : read chosen e.1 p <;> cases b : read chosen e.2 p <;> try rfl
    exact False.elim (no ⟨a,b⟩)

def check (U : List Occurrence) (p : Problem n) (edges : List (Edge n))
    (chosen : List (Fin n × Occurrence)) : Bool :=
  flow U chosen p && conflict U chosen edges

theorem check_exact (U : List Occurrence) (p : Problem n) (edges : List (Edge n))
    (chosen : List (Fin n × Occurrence)) (within : chosen ⊆ locations n U) :
    check U p edges chosen = true ↔ p.Models (rows chosen) ∧ Legal edges (rows chosen) := by
  unfold check
  rw [Bool.and_eq_true,flow_exact U chosen p within,conflict_exact U chosen edges within]

end Yulang.I143.C686.FiniteConflictCheck
