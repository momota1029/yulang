import Goal.GraphFreeDemand
import Goal.CloseWrittenType
import Goal.MonomorphicCtor

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphClosedCall

open Lexical CloseWrittenType GraphFreeDemand

/-- The closed input demand is read from a written arrow, not from an
expected solution. The two codomains may contain arbitrary slots. -/
inductive Clause (n : Nat) where
  | call (argument : Fin n) (input : Demand) (left right : Ty (Fin n) .producer)
  | accept (argument : Fin n) (value : Ty (Fin n) .producer)
  | raw (bound : Bound (Fin n))

def read {n : Nat} (b : Bound (Fin n)) : Clause n :=
  match b with
  | .subtype (.arrow d l) (.arrow (.param k) r) =>
    match close d with
    | some input => .call k input l r
    | none => .raw b
  | .accepts p (.param k) => .accept k p
  | _ => .raw b

def Clause.Holds {n : Nat} (a : Assignment n) : Clause n → Prop
  | .call k d l r => Subtype (.arrow d (l.subst a)) (.arrow (a .demand k) (r.subst a))
  | .accept k p => Accepts CastTable.empty (p.subst a) (a .demand k)
  | .raw b => Apply.Holds a b

theorem read_exact {n : Nat} (a : Assignment n) (b : Bound (Fin n)) :
    (read b).Holds a ↔ Apply.Holds a b := by
  unfold read
  split
  · rename_i _ domain l k r
    cases found : close domain with
    | none => rfl
    | some d =>
      change Subtype (.arrow d (l.subst a)) (.arrow (a .demand k) (r.subst a)) ↔
        Subtype (.arrow (domain.subst a) (l.subst a)) (.arrow (a .demand k) (r.subst a))
      rw [closed_subst domain d found a]
  · rfl
  · rfl

def written {n : Nat} : Clause n → Bound (Fin n)
  | .call k d l r => .subtype (.arrow (MonomorphicCtor.liftClosed d) l) (.arrow (.param k) r)
  | .accept k p => .accepts p (.param k)
  | .raw b => b

theorem written_exact {n : Nat} (a : Assignment n) (c : Clause n) :
    Apply.Holds a (written c) ↔ c.Holds a := by
  cases c with
  | accept | raw => rfl
  | call k d l r =>
    change Subtype (.arrow ((MonomorphicCtor.liftClosed d).subst a) (l.subst a))
        (.arrow (a .demand k) (r.subst a)) ↔
      Subtype (.arrow d (l.subst a)) (.arrow (a .demand k) (r.subst a))
    rw [MonomorphicCtor.subst_lift_closed]

def marked {n : Nat} : Clause n → List Nat
  | .call _ _ l r => keys l ++ keys r
  | .accept _ p => keys p
  | .raw (.subtype p q) => keys p ++ keys q
  | .raw (.accepts p q) => keys p ++ keys q

def blocked {n : Nat} (program : List (Clause n)) : List Nat := program.flatMap marked

def neededAt {n : Nat} (i : Fin n) : Clause n → Option Demand
  | .call j d _ _ => if i.val = j.val then some d else none
  | _ => none

def requirements {n : Nat} (program : List (Clause n)) (i : Fin n) : List Demand :=
  program.filterMap (neededAt i)

theorem actual_needed {n : Nat} (program : List (Clause n)) (i : Fin n)
    (d : Demand) (l r : Ty (Fin n) .producer) (there : Clause.call i d l r ∈ program) :
    d ∈ requirements program i := by
  exact List.mem_filterMap.mpr ⟨_,there,by simp [neededAt]⟩

theorem need_has_call {n : Nat} (program : List (Clause n)) (i : Fin n) (d : Demand)
    (found : d ∈ requirements program i) :
    ∃ l r, Clause.call i d l r ∈ program := by
  obtain ⟨cl,present,read⟩ := List.mem_filterMap.mp found
  cases cl with
  | call j observed l r =>
    by_cases same : i.val = j.val
    · have target : i=j := Fin.ext same
      subst j
      have matched : observed=d := Option.some.inj (by simpa [neededAt] using read)
      subst observed
      exact ⟨l,r,present⟩
    · simp [neededAt,same] at read
  | accept => simp [neededAt] at read
  | raw => simp [neededAt] at read

def demandMeet : List Demand → Demand
  | [] => .any
  | x::xs => .inter x (demandMeet xs)

theorem meet_observes (ds : List Demand) (d : Demand) (seen : d ∈ ds)
    (casts : CastTable) (depth : Nat) (q : Probe) (h : q.holdsAt casts depth d) :
    q.holdsAt casts depth (demandMeet ds) := by
  induction ds with
  | nil => simp at seen
  | cons x xs ih =>
    apply (Order.demand_inter_probes _ _ _ _ _).mpr
    rcases List.mem_cons.mp seen with rfl | more
    · exact .inl h
    · exact .inr (ih more)

theorem meet_acceptance (producer : MonoTy) (ds : List Demand) :
    Accepts CastTable.empty producer (demandMeet ds) ↔
      ∀ d ∈ ds, Accepts CastTable.empty producer d := by
  induction ds with
  | nil =>
    exact ⟨fun _ _ no => False.elim (by simp at no),fun _ => FunctionOrder.acceptsAny _ _⟩
  | cons x xs ih =>
    rw [demandMeet,Order.accepts_inter_iff,ih]
    constructor
    · rintro ⟨first,others⟩ d h
      exact (List.mem_cons.mp h).elim (fun eq => eq ▸ first) (others d)
    · intro all
      exact ⟨all _ List.mem_cons_self,fun d h => all d (List.mem_cons_of_mem _ h)⟩

def reducedClause {n : Nat} (program : List (Clause n)) (c : Clause n) : List (Bound (Fin n)) :=
  match c with
  | .call i _ l r =>
    if (blocked program).contains i.val then [written c] else [.subtype l r]
  | .accept i p =>
    if (blocked program).contains i.val then [written c]
    else (requirements program i).map (fun d => .accepts p (MonomorphicCtor.liftClosed d))
  | .raw b => [b]

def restore {n : Nat} (program : List (Clause n)) (a : Assignment n) : Assignment n :=
  fun p i => if (blocked program).contains i.val then a p i else
    match p with
    | .producer => .any
    | .demand => demandMeet (requirements program i)

private theorem restore_agrees {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (i : Fin n) (seen : i.val ∈ blocked program) (p : Polarity) :
    restore program a p i = a p i := by simp [restore,seen]

private theorem pin_member {n : Nat} (program : List (Clause n)) (cl : Clause n) (seen : cl ∈ program)
    {i : Nat} (key : i ∈ marked cl) : i ∈ blocked program :=
  List.mem_flatMap.mpr ⟨cl,seen,key⟩

theorem restore_compatible {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (good : Intro.Compatible a) : Intro.Compatible (restore program a) := by
  intro i c k p held
  by_cases pinned : i.val ∈ blocked program
  · simp only [restore_agrees program a i pinned] at held ⊢
    exact good _ _ _ _ held
  · simp only [restore,List.contains_iff_mem,pinned,ite_false] at held ⊢
    cases k <;> cases p <;> first | contradiction | exact CastExtension.triv _ _ _


def ClauseTruth {n : Nat} (program : List (Clause n)) (a : Assignment n) : Prop :=
  ∀ c ∈ program, c.Holds a

def BoundTruth {n : Nat} (bounds : List (Bound (Fin n))) (a : Assignment n) : Prop :=
  ∀ b ∈ bounds, Apply.Holds a b

theorem reduce_forward {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (good : ClauseTruth program a) :
    BoundTruth (program.flatMap (reducedClause program)) a := by
  intro b isNew
  obtain ⟨c,present,member⟩ := List.mem_flatMap.mp isNew
  have fact := good c present
  cases c with
  | raw old =>
    have same : b = old := by simpa [reducedClause] using member
    subst b
    exact fact
  | call i d l r =>
    by_cases pin : i.val ∈ blocked program
    · have same : b = written (.call i d l r) := by simpa [reducedClause,pin] using member
      subst b
      exact (written_exact _ _).mpr fact
    · have same : b = .subtype l r := by simpa [reducedClause,pin] using member
      subst b
      exact FunctionOrder.sub_arrow_result fact
  | accept i v =>
    by_cases pin : i.val ∈ blocked program
    · have same : b = written (.accept i v) := by simpa [reducedClause,pin] using member
      subst b
      exact (written_exact _ _).mpr fact
    · simp only [reducedClause,List.contains_iff_mem,pin,ite_false] at member
      obtain ⟨d,found,rfl⟩ := List.mem_map.mp member
      obtain ⟨l,r,call⟩ := need_has_call program i d found
      have valid := FunctionOrder.sub_arrow_accepts_argument
        (good (.call i d l r) call) fact
      simpa only [Apply.Holds,MonomorphicCtor.subst_lift_closed] using valid

private theorem unchanged {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (cl : Clause n) (seen : cl ∈ program) {p : Polarity} (t : Ty (Fin n) p)
    (kept : ∀ i ∈ keys t, i ∈ marked cl) :
    t.subst (restore program a) = t.subst a :=
  subs_agree t _ a (fun i found => restore_agrees program a i (pin_member program cl seen (kept _ found)))

theorem reduce_backward {n : Nat} (program : List (Clause n)) (a : Assignment n)
    (good : BoundTruth (program.flatMap (reducedClause program)) a) :
    ClauseTruth program (restore program a) := by
  intro clause existing
  have used : ∀ b ∈ reducedClause program clause, Apply.Holds a b :=
    fun b member => good b (List.mem_flatMap.mpr ⟨clause,existing,member⟩)
  cases clause with
  | raw b =>
    have fact : Apply.Holds a b := used b (by simp [reducedClause])
    cases b with
    | subtype l r =>
      have left := unchanged program a _ existing l (fun _ h => List.mem_append_left _ h)
      have right := unchanged program a _ existing r (fun _ h => List.mem_append_right _ h)
      simpa only [Clause.Holds,Apply.Holds,left,right] using fact
    | accepts l r =>
      have left := unchanged program a _ existing l (fun _ h => List.mem_append_left _ h)
      have right := unchanged program a _ existing r (fun _ h => List.mem_append_right _ h)
      simpa only [Clause.Holds,Apply.Holds,left,right] using fact
  | call i d l r =>
    have left := unchanged program a _ existing l (fun _ h => List.mem_append_left _ h)
    have right := unchanged program a _ existing r (fun _ h => List.mem_append_right _ h)
    by_cases pin : i.val ∈ blocked program
    · have fact := (written_exact a (.call i d l r)).mp
        (used _ (by simp [reducedClause,pin]))
      simpa only [Clause.Holds,left,right,restore_agrees program a i pin] using fact
    · have fact : Subtype (l.subst a) (r.subst a) := used (.subtype l r) (by simp [reducedClause,pin])
      have req := actual_needed program i d l r existing
      have inc : ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k d →
          q.holdsAt CastTable.empty k (demandMeet (requirements program i)) :=
        fun k q h => meet_observes _ _ req CastTable.empty k q h
      change Subtype (.arrow d (l.subst (restore program a))) _
      have useInput : restore program a .demand i = demandMeet (requirements program i) :=
        by simp [restore,pin]
      simpa only [Ty.subst,left,right,useInput] using
        Order.subtype_trans (FunctionOrder.arrow_domain (l.subst a) inc)
          (FunctionOrder.arrow_result fact (demandMeet (requirements program i)))
  | accept i v =>
    have actual := unchanged program a _ existing v (fun _ h => h)
    by_cases pin : i.val ∈ blocked program
    · have fact := (written_exact a (.accept i v)).mp
        (used _ (by simp [reducedClause,pin]))
      simpa only [Clause.Holds,actual,restore_agrees program a i pin] using fact
    · have all : ∀ d ∈ requirements program i, Accepts CastTable.empty (v.subst a) d := by
        intro d req
        have get : Bound.accepts v (MonomorphicCtor.liftClosed d) ∈
            reducedClause program (.accept i v) := by
          have gen : Bound.accepts v (MonomorphicCtor.liftClosed d) ∈
              (requirements program i).map (fun d => Bound.accepts v (MonomorphicCtor.liftClosed d)) :=
            List.mem_map.mpr ⟨d,req,rfl⟩
          simpa only [reducedClause,List.contains_iff_mem,pin,ite_false] using gen
        simpa only [Apply.Holds,MonomorphicCtor.subst_lift_closed] using used _ get
      have combined := (meet_acceptance (v.subst a) _).mpr all
      have useInput : restore program a .demand i = demandMeet (requirements program i) :=
        by simp [restore,pin]
      simpa only [Clause.Holds,actual,useInput] using combined

def prepare (s : Scheme) : Scheme :=
  let p := s.bounds.map read
  ⟨s.parameters,p.flatMap (reducedClause p),s.body⟩

theorem prepare_equisatisfiable (s : Scheme) :
    (∃ t, (prepare s).Instance t) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨_,a,coherent,bounds,_⟩
    let prog := s.bounds.map read
    let filled := restore prog a
    refine ⟨s.body.subst filled,filled,restore_compatible _ _ coherent,?_,rfl⟩
    intro b found
    have reduced : BoundTruth (prog.flatMap (reducedClause prog)) a := by
      intro row used
      cases row <;> exact bounds _ used
    have got := (read_exact filled b).mp
      (reduce_backward prog a reduced (read b) (List.mem_map.mpr ⟨b,found,rfl⟩))
    cases b <;> exact got
  · rintro ⟨t,a,coherent,bounds,h⟩
    refine ⟨t,a,coherent,?_,h⟩
    intro row use
    let prog := s.bounds.map read
    have has : ClauseTruth prog a := by
      intro c found
      obtain ⟨b,seen,rfl⟩ := List.mem_map.mp found
      exact (read_exact a b).mpr (by cases b <;> exact bounds _ seen)
    have decisive := reduce_forward prog a has row use
    cases row <;> exact decisive

def applicable (s : Scheme) : Bool :=
  s.bounds.any (fun b => match read b with | .call _ _ _ _ => true | _ => false)

#print axioms read_exact
#print axioms reduce_forward
#print axioms reduce_backward
#print axioms prepare_equisatisfiable

end Yulang.Goal.GraphClosedCall
