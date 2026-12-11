import Goal.FiniteGraphPacket
import Goal.FiniteTypeSyntax
import Goal.GraphStructural
import Goal.GraphClosedCall
import Goal.GraphDomainClosure
import Goal.Lexical
import Goal.ProjectionGraph
import Goal.DemandContainment

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.OpenArrowGrounding

open Lexical

/-- A compatible variable has observable domain requirements no stronger
than any closed value known to enter it. No equality of the two original
views is used. -/
theorem seed_keeps_domain_observations {n : Nat} (a : Assignment n) (i : Fin n)
    (agrees : Intro.Compatible a) (seed : MonoTy)
    (enter : Accepts CastTable.empty seed (a .demand i)) :
    ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k (a .producer i) → q.holdsAt CastTable.empty k seed := by
  intro k q seen
  exact enter k q (agrees i CastTable.empty k q seen)

/-- A demand for a function callable at an open domain necessarily
supports calls using each actual closed lower input. The result may
still be open: this lemma does not commit to its value. -/
theorem grounded_domain_is_necessary {n : Nat} (a : Assignment n) (i : Fin n)
    (agrees : Intro.Compatible a) (source seed : MonoTy) (out : Demand)
    (enter : Accepts CastTable.empty seed (a .demand i))
    (upper : Accepts CastTable.empty source (.arrow (a .producer i) out)) :
    Accepts CastTable.empty source (.arrow seed out) := by
  have inclusion := (DemandContainment.demand_arrow_iff seed (a .producer i) out out).mpr
    ⟨seed_keeps_domain_observations a i agrees seed enter,fun _ _ _ seen => seen⟩
  exact fun k q seen => upper k q (inclusion CastTable.empty k q seen)

end Yulang.Goal.OpenArrowGrounding

namespace Yulang.Goal.GroundedPort
open Lexical GraphFreeDemand

abbrev Ports (n : Nat) := List (Fin n × Ty (Fin n) .demand)

def boundKeys {n : Nat} : Bound (Fin n) → List Nat
  | .subtype p q => keys p ++ keys q
  | .accepts p q => keys p ++ keys q

private def withSeed {n : Nat} (i : Fin n) (p : MonoTy) (d : Demand)
    (a : Assignment n) : Assignment n
  | .producer,j => if j = i then p else a .producer j
  | .demand,j => if j = i then d else a .demand j

private theorem keepsWritten {n : Nat} {p : Polarity} (t : Ty (Fin n) p) (i : Fin n)
    (source : MonoTy) (mirror : Demand) (a : Assignment n)
    (free : i.val ∉ keys t) :
    t.subst (withSeed i source mirror a) = t.subst a := by
  apply subs_agree
  intro j appears pol
  have notSame : j ≠ i := fun same => free (same ▸ appears)
  cases pol <;> simp [withSeed,notSame]

private theorem keepsBound {n : Nat} (b : Bound (Fin n)) (i : Fin n)
    (source : MonoTy) (mirror : Demand) (a : Assignment n)
    (free : i.val ∉ boundKeys b) :
    Apply.Holds (withSeed i source mirror a) b ↔ Apply.Holds a b := by
  cases b with
  | subtype p q =>
    have ⟨lp,rp⟩ : i.val ∉ keys p ∧ i.val ∉ keys q := by simpa [boundKeys] using free
    simp only [Apply.Holds,keepsWritten p i source mirror a lp,keepsWritten q i source mirror a rp]
  | accepts p q =>
    have ⟨lp,rp⟩ : i.val ∉ keys p ∧ i.val ∉ keys q := by simpa [boundKeys] using free
    simp only [Apply.Holds,keepsWritten p i source mirror a lp,keepsWritten q i source mirror a rp]

/-- When a variable occurs only as the input in written calls, a closed
signed lower boundary can be substituted into the calls. The reverse
direction constructs the eliminated variable in both polarities. -/
theorem eliminate_signed_lower_domain {n : Nat} (i : Fin n) (source selected : MonoTy) (mirror : Demand)
    (sameInput : ∀ k (q : Probe), q.holdsAt CastTable.empty k source ↔ q.holdsAt CastTable.empty k selected)
    (coherentSeed : ∀ c k q, Probe.holdsAt c k selected q → Probe.holdsAt c k mirror q)
    (intoSeed : Accepts CastTable.empty source mirror)
    (base : List (Bound (Fin n))) (ports : Ports n)
    (other : ∀ r ∈ base, i.val ∉ boundKeys r)
    (separate : ∀ p ∈ ports, p.1 ≠ i ∧ i.val ∉ keys p.2) :
    (∃ a : Assignment n, Intro.Compatible a ∧ (∀ r ∈ base, Apply.Holds a r) ∧
      Accepts CastTable.empty source (a .demand i) ∧
      ∀ p ∈ ports, Accepts CastTable.empty (a .producer p.1) (.arrow (a .producer i) (p.2.subst a))) ↔
    (∃ a : Assignment n, Intro.Compatible a ∧ (∀ r ∈ base, Apply.Holds a r) ∧
      ∀ p ∈ ports, Accepts CastTable.empty (a .producer p.1) (.arrow selected (p.2.subst a))) := by
  constructor
  · rintro ⟨a,compatible,rows,seed,opened⟩
    refine ⟨a,compatible,rows,fun p mem => ?_⟩
    have required := OpenArrowGrounding.grounded_domain_is_necessary a i compatible _ source _
      seed (opened p mem)
    have compares := (DemandContainment.demand_arrow_iff selected source (p.2.subst a) (p.2.subst a)).mpr
      ⟨fun k q obs => (sameInput k q).mp obs,fun _ _ _ obs => obs⟩
    exact fun k q need => required k q (compares _ k q need)
  · rintro ⟨a,compatible,rows,calls⟩
    let extended := withSeed i selected mirror a
    have okay : Intro.Compatible extended := by
      intro j c k q seen
      by_cases atSlot : j = i
      · have obs : q.holdsAt c k selected := by simpa [extended,withSeed,atSlot] using seen
        simpa [extended,withSeed,atSlot] using coherentSeed c k q obs
      · have obs : q.holdsAt c k (a .producer j) := by simpa [extended,withSeed,atSlot] using seen
        simpa [extended,withSeed,atSlot] using compatible j c k q obs
    refine ⟨extended,okay,?_,?_,?_⟩
    · intro r used
      exact (keepsBound r i selected mirror a (other r used)).mpr (rows r used)
    · simpa [extended,withSeed] using intoSeed
    · intro port written
      obtain ⟨away,free⟩ := separate port written
      simpa only [extended,withSeed,away,ite_false,ite_true,keepsWritten _ i selected mirror a free] using
        calls port written

#print axioms eliminate_signed_lower_domain

def sourceRows {n : Nat} (i : Fin n) (seed : MonoTy) (base : List (Bound (Fin n)))
    (ports : Ports n) : List (Bound (Fin n)) :=
  .accepts (MonomorphicCtor.liftClosed seed) (.param i) ::
    (base ++ ports.map (fun p => .accepts (.param p.1) (.arrow (.param i) p.2)))

def groundedRows {n : Nat} (seed : MonoTy) (base : List (Bound (Fin n)))
    (ports : Ports n) : List (Bound (Fin n)) :=
  base ++ ports.map (fun p => .accepts (.param p.1) (.arrow (MonomorphicCtor.liftClosed seed) p.2))

private def HoldsEvery {n : Nat} (rows : List (Bound (Fin n))) (a : Assignment n) : Prop :=
  ∀ b ∈ rows, Apply.Holds a b

private theorem instance_iff {n : Nat} (rows : List (Bound (Fin n))) (body : Ty (Fin n) .producer) :
    (∃ t, (⟨n,rows,body⟩ : Scheme).Instance t) ↔
    ∃ a : Assignment n, Intro.Compatible a ∧ HoldsEvery rows a := by
  constructor
  · rintro ⟨_,a,compatible,all,_⟩
    refine ⟨a,compatible,?_⟩
    intro bound inRows
    cases bound <;> exact all _ inRows
  · rintro ⟨a,compatible,all⟩
    refine ⟨body.subst a,a,compatible,?_,rfl⟩
    intro bound inRows
    have hit := all bound inRows
    cases bound <;> exact hit

/-- Fixing an isolated input slot changes neither the existence of an
instance nor any original constraint outside the authorized port rows.
It makes no assertion that the returned scheme should be replaced. -/
theorem rewrite_ports_exact {n : Nat} (i : Fin n) (seed selected : MonoTy) (mirror : Demand)
    (sameInput : ∀ k (q : Probe), q.holdsAt CastTable.empty k seed ↔ q.holdsAt CastTable.empty k selected)
    (sameSeed : ∀ c k q, Probe.holdsAt c k selected q → Probe.holdsAt c k mirror q)
    (fits : Accepts CastTable.empty seed mirror)
    (base : List (Bound (Fin n))) (ports : Ports n)
    (side : ∀ b ∈ base, i.val ∉ boundKeys b) (isolated : ∀ p ∈ ports, p.1 ≠ i ∧ i.val ∉ keys p.2)
    (body : Ty (Fin n) .producer) :
    (∃ t, (⟨n,sourceRows i seed base ports,body⟩ : Scheme).Instance t) ↔
      ∃ t, (⟨n,groundedRows selected base ports,body⟩ : Scheme).Instance t := by
  rw [instance_iff,instance_iff]
  simp only [HoldsEvery,sourceRows,groundedRows,List.forall_mem_cons,List.forall_mem_append,
    List.forall_mem_map,Apply.Holds,Ty.subst,MonomorphicCtor.subst_lift_closed]
  simpa only [and_assoc,and_left_comm,Apply.Holds,Polarity.flip,MonomorphicCtor.subst_lift_closed] using
    eliminate_signed_lower_domain i seed selected mirror sameInput sameSeed fits base ports side isolated

#print axioms rewrite_ports_exact

private def portBound {n : Nat} (i : Fin n) (p : Fin n × Ty (Fin n) .demand) : Bound (Fin n) :=
  .accepts (.param p.1) (.arrow (.param i) p.2)

private def readPort {n : Nat} (i : Fin n) : Bound (Fin n) → Option (Fin n × Ty (Fin n) .demand)
  | .accepts (.param caller) (.arrow (.param domain) result) =>
    if domain = i ∧ caller ≠ i ∧ i.val ∉ keys result then some (caller,result) else none
  | _ => none

private theorem read_exact {n : Nat} (i : Fin n) (b : Bound (Fin n))
    (entry : Fin n × Ty (Fin n) .demand) (seen : readPort i b = some entry) :
    b = portBound i entry ∧ entry.1 ≠ i ∧ i.val ∉ keys entry.2 := by
  unfold readPort at seen
  split at seen
  · rename_i caller domain result
    split at seen
    · rename_i accepted
      have eq : (caller,result) = entry := Option.some.inj seen
      subst entry
      obtain ⟨equal,callerAway,resultAway⟩ := accepted
      subst domain
      exact ⟨rfl,callerAway,resultAway⟩
    · contradiction
  · contradiction

private def partition {n : Nat} (i : Fin n) :
    List (Bound (Fin n)) → Option (List (Bound (Fin n)) × Ports n)
  | [] => some ([],[])
  | b::bs => do
    let (base,ports) ← partition i bs
    match readPort i b with
    | some p => some (base,p::ports)
    | none => if i.val ∉ boundKeys b then some (b::base,ports) else none

private theorem partition_exact {n : Nat} (i : Fin n) (rows base : List (Bound (Fin n)))
    (ports : Ports n) (read : partition i rows = some (base,ports)) :
    (∀ b ∈ base, i.val ∉ boundKeys b) ∧ (∀ p ∈ ports, p.1 ≠ i ∧ i.val ∉ keys p.2) ∧
    rows.Perm (base ++ ports.map (portBound i)) := by
  induction rows generalizing base ports with
  | nil =>
    have eq : ([],[]) = (base,ports) := Option.some.inj read
    cases eq
    exact ⟨by simp,by simp,List.Perm.nil⟩
  | cons top rem ih =>
    cases middle : partition i rem with
    | none => simp [partition,middle] at read
    | some pair =>
      obtain ⟨lower,prior⟩ := pair
      obtain ⟨valid,away,order⟩ := ih _ _ middle
      cases head : readPort i top with
      | some p =>
        have eq : (lower,p::prior) = (base,ports) := by simpa [partition,middle,head] using read
        cases eq
        obtain ⟨rfl,portAway,outAway⟩ := read_exact i top p head
        refine ⟨valid,?_,?_⟩
        · intro x mem
          rcases List.mem_cons.mp mem with rfl | next
          · exact ⟨portAway,outAway⟩
          · exact away x next
        · exact (List.Perm.cons _ order).trans (List.perm_middle.symm)
      | none =>
        by_cases harmless : i.val ∉ boundKeys top
        · have eq : (top::lower,prior) = (base,ports) := by
            simpa [partition,middle,head,harmless] using read
          cases eq
          refine ⟨?_,away,List.Perm.cons _ order⟩
          intro line kept
          rcases List.mem_cons.mp kept with rfl | prior
          · exact harmless
          · exact valid line prior
        · simp [partition,middle,head,harmless] at read

private theorem permutes_models {n : Nat} (left right : List (Bound (Fin n)))
    (p : left.Perm right) (body : Ty (Fin n) .producer) :
    (∃ t, (⟨n,left,body⟩ : Scheme).Instance t) ↔
      ∃ t, (⟨n,right,body⟩ : Scheme).Instance t := by
  rw [instance_iff,instance_iff]
  simp only [HoldsEvery,p.mem_iff]

/-- Normalize the intersection of lower-domain observations at the
empty table. The chosen pair still agrees at every cast table, but
the original union is only replaced at the empty argument boundary. -/
private def seedChoice : {p : Polarity} → Ty Empty p → Option (MonoTy × Demand)
  | .producer,.union left right => do
    let l ← seedChoice left
    let r ← seedChoice right
    ProjectionGraph.SignedPaths.closedDomainCommon l.1 r.1
  | .producer,t => (ProjectionGraph.SignedPaths.closedCeilingDemand t).map (fun d => (t,d))
  | .demand,_ => none
termination_by structural _ t => t

private def SeedChoiceCorrect (before selected : MonoTy) (mirror : Demand) : Prop :=
  (∀ c k (q : Probe), q.holdsAt c k selected ↔ q.holdsAt c k mirror) ∧
    (∀ k (q : Probe), q.holdsAt CastTable.empty k before ↔ q.holdsAt CastTable.empty k selected)

private theorem leaf_choice_exact (before selected : MonoTy) (mirror : Demand)
    (read : (ProjectionGraph.SignedPaths.closedCeilingDemand before).map (fun d => (before,d)) = some (selected,mirror)) :
    SeedChoiceCorrect before selected mirror := by
  cases seen : ProjectionGraph.SignedPaths.closedCeilingDemand before with
  | none => simp [seen] at read
  | some d =>
    have pair : (before,d) = (selected,mirror) := by simpa [seen] using read
    cases pair
    exact ⟨ProjectionGraph.SignedPaths.closed_ceiling_observations _ _ seen,fun _ _ => Iff.rfl⟩

private def SeedSelection {p : Polarity} (t : Ty Empty p) : Prop :=
  match p with
  | .producer => ∀ selected mirror, seedChoice t = some (selected,mirror) →
      SeedChoiceCorrect t selected mirror
  | .demand => True

private theorem seed_choice_exact (before selected : MonoTy) (mirror : Demand)
    (read : seedChoice before = some (selected,mirror)) :
    SeedChoiceCorrect before selected mirror := by
  apply (show SeedSelection before from ?_) selected mirror read
  apply Ty.rec (motive_1 := fun _ t => SeedSelection t) (motive_2 := fun _ _ => True)
    (t := before)
  case param => intro _ empty; exact nomatch empty
  case inter => intros; trivial
  case nil => intros; trivial
  case cons => intros; trivial
  case union =>
    intro l r leftIH rightIH selected mirror read
    cases kl : seedChoice l with
    | none => simp [seedChoice,kl] at read
    | some left =>
      cases kr : seedChoice r with
      | none => simp [seedChoice,kl,kr] at read
      | some right =>
        have both : ProjectionGraph.SignedPaths.closedDomainCommon left.1 right.1 = some (selected,mirror) :=
          by simpa [seedChoice,kl,kr] using read
        have fromL := (leftIH left.1 left.2 kl).2
        have fromR := (rightIH right.1 right.2 kr).2
        obtain ⟨agree,unfolded⟩ := ProjectionGraph.SignedPaths.closed_domain_common_exact _ _ _ _ both
        refine ⟨agree,fun k q => ?_⟩
        have union : q.holdsAt CastTable.empty k (.union l r : MonoTy) ↔
            q.holdsAt CastTable.empty k l ∧ q.holdsAt CastTable.empty k r := by
          cases k <;> cases q <;> simp [Probe.holdsAt,Probe.step]
        exact union.trans ((and_congr (fromL k q) (fromR k q)).trans (unfolded k q).symm)
  all_goals
    intro p
    cases p
  all_goals try solve | (intros; trivial)
  all_goals
    intros
    unfold SeedSelection
    intro value dual got
    exact leaf_choice_exact _ value dual got

private def writtenIngress {n : Nat} (i : Fin n) : Bound (Fin n) → Option (Ty (Fin n) .producer)
  | .accepts value (.param j) => if i = j then some value else none
  | _ => none

private theorem written_ingress_exact {n : Nat} (i : Fin n) (b : Bound (Fin n))
    (t : Ty (Fin n) .producer) (seen : writtenIngress i b = some t) :
    b = .accepts t (.param i) := by
  unfold writtenIngress at seen
  split at seen
  · rename_i value j
    split at seen
    · rename_i eq
      have same : value = t := Option.some.inj seen
      subst value; subst j; rfl
    · contradiction
  · contradiction

/-- Several closed signed lower arrivals into one input are one
producer union. Non-ingress clauses stay in their original order. -/
private def joinIngress {n : Nat} (i : Fin n) (value : Ty (Fin n) .producer) :
    List (Bound (Fin n)) → Ty (Fin n) .producer × List (Bound (Fin n))
  | [] => (value,[])
  | row::tail =>
    match writtenIngress i row with
    | some t => joinIngress i (.union value t) tail
    | none =>
      let result := joinIngress i value tail
      (result.1,row::result.2)

private theorem join_ingress_holds {n : Nat} (i : Fin n) (seed : Ty (Fin n) .producer)
    (rows : List (Bound (Fin n))) (a : Assignment n) :
    HoldsEvery (.accepts seed (.param i)::rows) a ↔
      HoldsEvery (.accepts (joinIngress i seed rows).1 (.param i) :: (joinIngress i seed rows).2) a := by
  induction rows generalizing seed with
  | nil => rfl
  | cons row tail ih =>
    cases found : writtenIngress i row with
    | some more =>
      obtain rfl := written_ingress_exact i row more found
      simp only [joinIngress,found]
      refine Iff.trans ?_ (ih (.union seed more))
      simp only [HoldsEvery,List.forall_mem_cons,Apply.Holds,Ty.subst,Order.accepts_union_iff,and_assoc]
    | none =>
      simp only [joinIngress,found]
      have rest := ih seed
      simp only [HoldsEvery,List.forall_mem_cons] at rest ⊢
      constructor
      · rintro ⟨h,g,t⟩
        have ⟨packed,rem⟩ := rest.mp ⟨h,t⟩
        exact ⟨packed,g,rem⟩
      · rintro ⟨packed,g,rem⟩
        have ⟨h,t⟩ := rest.mpr ⟨packed,rem⟩
        exact ⟨h,g,t⟩

private theorem join_ingress_model {n : Nat} (i : Fin n) (seed : Ty (Fin n) .producer)
    (rows : List (Bound (Fin n))) (body : Ty (Fin n) .producer) :
    (∃ t, (⟨n,.accepts seed (.param i)::rows,body⟩ : Scheme).Instance t) ↔
      ∃ t, (⟨n,.accepts (joinIngress i seed rows).1 (.param i)::(joinIngress i seed rows).2,body⟩ : Scheme).Instance t := by
  rw [instance_iff,instance_iff]
  exact exists_congr (fun a => and_congr Iff.rfl (join_ingress_holds i seed rows a))

/-- A verified first-row reader. It does not guess the domain from
the requested arrow or from the solver's solution. -/
def groundFirst (s : Scheme) : Option Scheme := do
  match s.bounds with
  | .accepts t (.param i)::rest =>
    let (joined,untouched) := joinIngress i t rest
    let seed ← CloseWrittenType.close joined
    let (selected,_) ← seedChoice seed
    let (base,ports) ← partition i untouched
    if ports.isEmpty then none else some ⟨s.parameters,groundedRows selected base ports,s.body⟩
  | _ => none

theorem ground_first_exact (s output : Scheme) (found : groundFirst s = some output) :
    (∃ t, output.Instance t) ↔ ∃ t, s.Instance t := by
  cases s with
  | mk n bs body =>
    cases bs with
    | nil => simp [groundFirst] at found
    | cons first rest =>
      cases first with
      | subtype _ _ => simp [groundFirst] at found
      | accepts t right =>
        cases right <;> try (simp [groundFirst] at found)
        case param i =>
          cases pack : joinIngress i t rest with
          | mk joined untouched =>
            cases looked : CloseWrittenType.close joined with
            | none => simp [pack,looked] at found
            | some seed =>
              cases neutral : seedChoice seed with
              | none => simp [pack,looked,neutral] at found
              | some pair =>
                obtain ⟨selected,mirror⟩ := pair
                cases cut : partition i untouched with
                | none => simp [pack,looked,cut] at found
                | some pair =>
                  obtain ⟨base,ports⟩ := pair
                  obtain ⟨outside,isolated,perm⟩ := partition_exact i untouched base ports cut
                  have equal : (⟨n,groundedRows selected base ports,body⟩ : Scheme) = output := by
                    exact (show ports ≠ [] ∧ _ from by simpa [pack,looked,neutral,cut] using found).2
                  subst output
                  obtain ⟨paired,observed⟩ := seed_choice_exact seed selected mirror neutral
                  have allowed : Accepts CastTable.empty seed mirror :=
                    fun k q obs => (observed k q).mpr ((paired _ _ _).mpr obs)
                  have replaces (a : Assignment n) :
                      Apply.Holds a (.accepts joined (.param i)) ↔
                        Apply.Holds a (.accepts (MonomorphicCtor.liftClosed seed) (.param i)) := by
                    simp only [Apply.Holds,Ty.subst,CloseWrittenType.closed_subst _ _ looked,
                      MonomorphicCtor.subst_lift_closed]
                  have relation : untouched.Perm
                      (base ++ ports.map (fun p => .accepts (.param p.1) (.arrow (.param i) p.2))) := perm
                  have permutes :
                      (∃ v, (⟨n,sourceRows i seed base ports,body⟩ : Scheme).Instance v) ↔
                      ∃ v, (⟨n,.accepts joined (.param i)::untouched,body⟩ : Scheme).Instance v := by
                    rw [instance_iff,instance_iff]
                    simp only [HoldsEvery,sourceRows,List.forall_mem_cons,replaces,relation.mem_iff]
                  have squashed := join_ingress_model i t rest body
                  rw [pack] at squashed
                  exact (rewrite_ports_exact i seed selected mirror observed
                    (fun c k q => (paired c k q).mp) allowed base ports outside isolated body).symm.trans
                      (permutes.trans squashed.symm)

#print axioms ground_first_exact

private def choices {α : Type} : List α → List (α × List α)
  | [] => []
  | b::rest => (b,rest) :: (choices rest).map (fun (c,tail) => (c,b::tail))

private theorem choice_perm {α : Type} (xs : List α) (x : α) (rest : List α)
    (got : (x,rest) ∈ choices xs) : xs.Perm (x::rest) := by
  induction xs generalizing x rest with
  | nil => contradiction
  | cons head tail ih =>
    simp only [choices,List.mem_cons,List.mem_map] at got
    rcases got with eq | ⟨⟨chosen,later⟩,used,eq⟩
    · injection eq with a b
      cases a; cases b
      exact List.Perm.refl _
    · injection eq with a b
      cases a; cases b
      exact (List.Perm.cons head (ih _ _ used)).trans (List.Perm.swap _ _ _)

/-- Enumerate candidates in source order without constructing the list of
all deletions. A skipped row allocates just one prefix node. -/
private def scanChoices {α β : Type} (tryRow : List α → α → List α → Option β) :
    List α → List α → Option β
  | _,[] => none
  | before,x::rest =>
    match tryRow before x rest with
    | some v => some v
    | none => scanChoices tryRow (x::before) rest
termination_by _ rest => rest.length

private theorem scan_choices_eq {α β : Type} (f : α → List α → Option β)
    (before rows : List α) :
    scanChoices (fun pre x rest => f x (pre.reverse ++ rest)) before rows =
      (choices rows).findSome? (fun (x,rest) => f x (before.reverse ++ rest)) := by
  induction rows generalizing before with
  | nil => simp [scanChoices,choices]
  | cons x tail ih =>
    simp only [scanChoices,choices,List.findSome?_cons,List.findSome?_map,Function.comp_def]
    cases first : f x (before.reverse ++ tail) with
    | some v => rfl
    | none =>
      simp only [ih,List.reverse_cons,List.append_assoc,List.singleton_append]

private def groundChoice {n : Nat} (body : Ty (Fin n) .producer)
    (before : List (Bound (Fin n))) (b : Bound (Fin n)) (after : List (Bound (Fin n))) :
    Option Scheme :=
  match b with
  | .accepts _ (.param _) => groundFirst ⟨n,b::(before.reverse ++ after),body⟩
  | _ => none

private theorem groundChoice_eq {n : Nat} (body : Ty (Fin n) .producer)
    (before : List (Bound (Fin n))) (b : Bound (Fin n)) (after : List (Bound (Fin n))) :
    groundChoice body before b after = groundFirst ⟨n,b::(before.reverse ++ after),body⟩ := by
  cases b with
  | subtype _ _ => rfl
  | accepts _ t => cases t <;> rfl

private def hasPortShape {n : Nat} : Bound (Fin n) → Bool
  | .accepts (.param _) (.arrow (.param _) _) => true
  | _ => false

private theorem ingress_rest_subset {n : Nat} (i : Fin n) (seed : Ty (Fin n) .producer)
    (rows : List (Bound (Fin n))) :
    ∀ b ∈ (joinIngress i seed rows).2, b ∈ rows := by
  induction rows generalizing seed with
  | nil => simp [joinIngress]
  | cons row rest ih =>
    cases found : writtenIngress i row with
    | none =>
      simp only [joinIngress,found,List.mem_cons]
      exact fun b h => h.imp_right (ih seed b)
    | some v =>
      simp only [joinIngress,found]
      exact fun b h => List.mem_cons_of_mem _ (ih (.union seed v) b h)

private theorem groundFirst_requires_port {n : Nat} (body : Ty (Fin n) .producer)
    (b : Bound (Fin n)) (rest : List (Bound (Fin n))) (t : Scheme)
    (hit : groundFirst ⟨n,b::rest,body⟩ = some t) :
    ∃ item ∈ rest, hasPortShape item = true := by
  cases b with
  | subtype _ _ => simp [groundFirst] at hit
  | accepts value need =>
    cases need <;> try (simp [groundFirst] at hit; done)
    case param i =>
      cases merged : joinIngress i value rest with
      | mk joined untouched =>
        cases closed : CloseWrittenType.close joined with
        | none => simp [groundFirst,merged,closed] at hit
        | some seed =>
          cases proof : seedChoice seed with
          | none => simp [groundFirst,merged,closed,proof] at hit
          | some pair =>
            obtain ⟨selected,mirror⟩ := pair
            cases cut : partition i untouched with
            | none => simp [groundFirst,merged,closed,cut] at hit
            | some chosen =>
              obtain ⟨base,ports⟩ := chosen
              have shape : ports ≠ [] ∧ (⟨n,groundedRows selected base ports,body⟩ : Scheme) = t := by
                simpa [groundFirst,merged,closed,proof,cut] using hit
              have inhabited := shape.1
              cases ports with
              | nil => contradiction
              | cons head tail =>
                have perm := (partition_exact i untouched base (head::tail) cut).2.2
                have bodyHas : portBound i head ∈ untouched := perm.mem_iff.mpr
                  (List.mem_append_right _ (List.mem_map_of_mem List.mem_cons_self))
                have orig : portBound i head ∈ (joinIngress i value rest).2 := by
                  simpa only [merged] using bodyHas
                exact ⟨_,ingress_rest_subset i value rest _ orig,rfl⟩

/-- Try signed ingress in order. The compiler sees the very same row
ordering as before; non-ingress rows need not materialize a deletion. -/
def groundAny (s : Scheme) : Option Scheme :=
  if s.bounds.any hasPortShape then scanChoices (groundChoice s.body) [] s.bounds else none

private theorem groundAny_list_eq (s : Scheme) : groundAny s =
    (choices s.bounds).findSome? (fun (b,rest) => groundFirst ⟨s.parameters,b::rest,s.body⟩) := by
  have step : groundChoice (n := s.parameters) s.body =
      fun pre b rest => groundFirst ⟨s.parameters,b::(pre.reverse ++ rest),s.body⟩ := by
    funext pre b rest
    exact groundChoice_eq s.body pre b rest
  by_cases kept : s.bounds.any hasPortShape = true
  · simp only [groundAny,kept,ite_true,step]
    simpa only [List.reverse_nil,List.nil_append] using
      (scan_choices_eq (fun b rest => groundFirst ⟨s.parameters,b::rest,s.body⟩) [] s.bounds)
  · simp only [groundAny,kept]
    cases examined : (choices s.bounds).findSome? (fun (b,rest) => groundFirst ⟨s.parameters,b::rest,s.body⟩) with
    | none => rfl
    | some found =>
      obtain ⟨⟨b,rest⟩,seen,ready⟩ := List.exists_of_findSome?_eq_some examined
      obtain ⟨row,inTail,valid⟩ := groundFirst_requires_port s.body b rest found ready
      have written : row ∈ s.bounds := (choice_perm s.bounds b rest seen).mem_iff.mpr
        (List.mem_cons_of_mem _ inTail)
      exact False.elim (kept (List.any_eq_true.mpr ⟨row,written,valid⟩))

theorem ground_any_exact (s output : Scheme) (read : groundAny s = some output) :
    (∃ t, output.Instance t) ↔ ∃ t, s.Instance t := by
  rw [groundAny_list_eq] at read
  obtain ⟨⟨b,rest⟩,seen,decision⟩ := List.exists_of_findSome?_eq_some read
  have equivalent := permutes_models s.bounds (b::rest) (choice_perm s.bounds b rest seen) s.body
  have right : (∃ t, (⟨s.parameters,s.bounds,s.body⟩ : Scheme).Instance t) ↔ ∃ t, s.Instance t := by
    cases s; rfl
  exact (ground_first_exact _ _ decision).trans (equivalent.symm.trans right)

/-- Repeat the same proved transformation on written isolated domains.
When the search is exhausted the remaining packet is retained. -/
def groundPorts : Nat → Scheme → Scheme
  | 0,s => s
  | fuel+1,s =>
    match groundAny s with
    | none => s
    | some next => groundPorts fuel next

theorem ground_ports_exact (fuel : Nat) (s : Scheme) :
    (∃ t, (groundPorts fuel s).Instance t) ↔ ∃ t, s.Instance t := by
  induction fuel generalizing s with
  | zero => rfl
  | succ fuel ih =>
    cases h : groundAny s with
    | none => simp [groundPorts,h]
    | some next =>
      simpa [groundPorts,h] using (ih next).trans (ground_any_exact s next h)

private theorem ingress_tail_length {n : Nat} (i : Fin n) (seed : Ty (Fin n) .producer)
    (rest : List (Bound (Fin n))) : (joinIngress i seed rest).2.length ≤ rest.length := by
  induction rest generalizing seed with
  | nil => exact Nat.le_refl _
  | cons b bs ih =>
    cases h : writtenIngress i b with
    | none => simpa only [joinIngress,h,List.length_cons,Nat.succ_le_succ_iff] using ih seed
    | some selected =>
      have follows := ih (.union seed selected)
      simp only [joinIngress,h,List.length_cons]
      omega

private theorem port_partition_length {n : Nat} (i : Fin n) (rows base : List (Bound (Fin n)))
    (ports : Ports n) (h : partition i rows = some (base,ports)) :
    base.length+ports.length = rows.length := by
  induction rows generalizing base ports with
  | nil =>
    simp [partition] at h
    obtain ⟨rfl,rfl⟩ := h
    rfl
  | cons b bs ih =>
    cases tail : partition i bs with
    | none => simp [partition,tail] at h
    | some part =>
      obtain ⟨later,opened⟩ := part
      have lengthOK := ih later opened tail
      cases role : readPort i b with
      | some selected =>
        simp [partition,tail,role] at h
        obtain ⟨rfl,rfl⟩ := h
        simp only [List.length_cons]
        omega
      | none =>
        by_cases apart : i.val ∉ boundKeys b
        · simp [partition,tail,role,apart] at h
          obtain ⟨rfl,rfl⟩ := h
          simp only [List.length_cons]
          omega
        · simp [partition,tail,role,apart] at h

theorem grounding_first_decreases (s t : Scheme) (hit : groundFirst s = some t) :
    t.bounds.length < s.bounds.length := by
  cases s with
  | mk n bs body =>
    cases bs with
    | nil => simp [groundFirst] at hit
    | cons row rest =>
      cases row with
      | subtype _ _ => simp [groundFirst] at hit
      | accepts source required =>
        cases required <;> try (simp [groundFirst] at hit; done)
        case param i =>
          cases merged : joinIngress i source rest with
          | mk value rem =>
            cases ground : CloseWrittenType.close value with
            | none => simp [groundFirst,merged,ground] at hit
            | some seed =>
              cases choice : seedChoice seed with
              | none => simp [groundFirst,merged,ground,choice] at hit
              | some picked =>
                obtain ⟨selected,mirror⟩ := picked
                cases cut : partition i rem with
                | none => simp [groundFirst,merged,ground,cut] at hit
                | some seen =>
                  obtain ⟨base,ports⟩ := seen
                  have eq : (⟨n,groundedRows selected base ports,body⟩ : Scheme) = t := by
                    exact (show ports ≠ [] ∧ _ from by simpa [groundFirst,merged,ground,choice,cut] using hit).2
                  subst t
                  have lost := ingress_tail_length i source rest
                  rw [merged] at lost
                  have counted := port_partition_length i rem base ports cut
                  simp only [groundedRows,List.length_append,List.length_map,List.length_cons]
                  change rem.length ≤ rest.length at lost
                  omega

theorem grounding_decreases (s t : Scheme) (hit : groundAny s = some t) :
    t.bounds.length < s.bounds.length := by
  rw [groundAny_list_eq] at hit
  obtain ⟨⟨b,rest⟩,seen,decision⟩ := List.exists_of_findSome?_eq_some hit
  have shorter := grounding_first_decreases _ _ decision
  have same := (choice_perm s.bounds b rest seen).length_eq
  exact (same.symm ▸ shorter)

def groundToQuiescence (s : Scheme) : Scheme :=
  match _h : groundAny s with
  | none => s
  | some next => groundToQuiescence next
termination_by s.bounds.length
decreasing_by exact grounding_decreases s next _h

theorem grounding_full_exact (s : Scheme) :
    (∃ t, (groundToQuiescence s).Instance t) ↔ (∃ t, s.Instance t) := by
  rw [groundToQuiescence]
  cases used : groundAny s with
  | none => simp
  | some next =>
    have smaller := grounding_decreases s next used
    simpa only [used] using (grounding_full_exact next).trans (ground_any_exact s next used)
termination_by s.bounds.length

theorem groundToQuiescence_stops (s : Scheme) : groundAny (groundToQuiescence s) = none := by
  rw [groundToQuiescence]
  cases h : groundAny s with
  | none => exact h
  | some next =>
    have small := grounding_decreases s next h
    exact groundToQuiescence_stops next
termination_by s.bounds.length

theorem groundToQuiescence_eq_counted (n : Nat) (s : Scheme) (enough : s.bounds.length ≤ n) :
    groundToQuiescence s = groundPorts n s := by
  induction n generalizing s with
  | zero =>
    rw [groundToQuiescence]
    cases h : groundAny s with
    | none => rfl
    | some next =>
      have drop := grounding_decreases s next h
      omega
  | succ n ih =>
    rw [groundToQuiescence,groundPorts]
    cases h : groundAny s with
    | none => rfl
    | some next =>
      have drop := grounding_decreases s next h
      exact ih next (by omega)

def manyIsolatedGroundCalls (n : Nat) : Scheme :=
  ⟨2*n, (List.finRange n).flatMap (fun i =>
    let input : Fin (2*n) := ⟨i.val,by have h := i.isLt; omega⟩
    let caller : Fin (2*n) := ⟨n+i.val,by have h := i.isLt; omega⟩
    [.accepts .int (.param input),.accepts (.param caller) (.arrow (.param input) .any)]),
    .unit⟩

#eval let s := manyIsolatedGroundCalls 19
      (s.bounds.length,(groundPorts 17 s).bounds.length,
       (groundToQuiescence s).bounds.length,(groundAny (groundToQuiescence s)).isNone)
#print axioms groundToQuiescence_stops
#print axioms groundToQuiescence_eq_counted
#print axioms grounding_decreases
#print axioms groundToQuiescence
#print axioms grounding_full_exact

end Yulang.Goal.GroundedPort

namespace Yulang.Goal.GraphNormalize

open CloseWrittenType
open ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation (checkFast check_fast_exact)

/-- Evaluate the closed part of a constraint. Every closed subtype is
decided; rows referring to slots remain undecided here. Bottom is valid
even when the target refers to a slot. -/
def static {n : Nat} : Bound (Fin n) → Option Bool
  | .subtype .never _ | .accepts .never _ => some true
  | .subtype source target => do
    let p ← close source
    let q ← close target
    some (checkFast p q)
  | .accepts source demand => do
    let p ← close source
    let d ← close demand
    some (GroundCheck.accepts p d)

theorem static_exact {n : Nat} (b : Bound (Fin n)) (v : Bool)
    (decided : static b = some v) (a : Lexical.Assignment n) :
    v = true ↔ Apply.Holds a b := by
  cases b with
  | subtype p q =>
    by_cases bottom : p = .never
    · subst p
      have equal : v = true := (Option.some.inj decided).symm
      exact ⟨fun _ => Order.never_is_bottom _,fun _ => equal⟩
    · have reduction : static (.subtype p q) =
          (do let p' ← close p; let q' ← close q; some (checkFast p' q')) := by
        cases p <;> simp_all [static]
      rw [reduction] at decided
      cases ep : close p with
      | none => simp [ep] at decided
      | some u =>
        cases eq : close q with
        | none => simp [ep,eq] at decided
        | some w =>
          have hit : checkFast u w = v := by simpa [ep,eq] using decided
          simpa only [hit,Apply.Holds,closed_subst p u ep a,closed_subst q w eq a]
            using check_fast_exact u w
  | accepts p d =>
    by_cases bottom : p = .never
    · subst p
      have equal : v = true := (Option.some.inj decided).symm
      exact ⟨fun _ k obs _ => FunctionOrder.neverProbe _ k obs,fun _ => equal⟩
    · have reduction : static (.accepts p d) =
          (do let p' ← close p; let d' ← close d; some (GroundCheck.accepts p' d')) := by
        cases p <;> simp_all [static]
      rw [reduction] at decided
      cases ep : close p with
      | none => simp [ep] at decided
      | some u =>
        cases ed : close d with
        | none => simp [ep,ed] at decided
        | some w =>
          have hit : GroundCheck.accepts u w = v := by simpa [ep,ed] using decided
          simpa only [hit,Apply.Holds,closed_subst p u ep a,closed_subst d w ed a]
            using GroundCheck.accepts_iff u w

/-- Read the remaining clauses. `none` means a statically impossible
closed conjunct, not that a dynamic shape was unrecognized. -/
def retain {n : Nat} : List (Bound (Fin n)) → Option (List (Bound (Fin n)))
  | [] => some []
  | b::tail =>
    match static b with
    | some false => none
    | some true => retain tail
    | none => (retain tail).map (List.cons b)

def allHolds {n : Nat} (a : Lexical.Assignment n) (bounds : List (Bound (Fin n))) : Prop :=
  ∀ b ∈ bounds, Apply.Holds a b

private theorem consHolds {n : Nat} (a : Lexical.Assignment n)
    (b : Bound (Fin n)) (tail : List (Bound (Fin n))) :
    allHolds a (b::tail) ↔ Apply.Holds a b ∧ allHolds a tail := by
  unfold allHolds
  constructor
  · intro h
    exact ⟨h _ List.mem_cons_self,fun _ hmem => h _ (List.mem_cons_of_mem _ hmem)⟩
  · rintro ⟨head,rest⟩ x used
    exact (List.mem_cons.mp used).elim (fun same => same ▸ head) (rest x)

theorem retain_exact {n : Nat} (a : Lexical.Assignment n) (bounds : List (Bound (Fin n))) :
    (match retain bounds with
      | none => False
      | some checked => allHolds a checked) ↔ allHolds a bounds := by
  induction bounds with
  | nil => exact Iff.rfl
  | cons b tail ih =>
    rw [consHolds]
    cases h : static b with
    | none =>
      cases rest : retain tail with
      | none =>
        simp only [rest] at ih
        simp only [retain,h,rest,Option.map_none]
        exact ⟨False.elim,fun t => ih.mpr t.2⟩
      | some reduced =>
        simp only [rest] at ih
        simp only [retain,h,rest,Option.map_some]
        exact (consHolds _ _ _).trans (and_congr Iff.rfl ih)
    | some verdict =>
      cases verdict
      · simp only [retain,h]
        exact ⟨False.elim,fun t => Bool.noConfusion ((static_exact _ _ h a).mpr t.1)⟩
      · simp only [retain,h]
        exact ⟨fun seen => ⟨(static_exact _ _ h a).mp rfl,ih.mp seen⟩,fun t => ih.mpr t.2⟩

def view (s : Scheme) : Option Scheme :=
  (retain (s.bounds.flatMap GraphStructural.expand)).map
    (fun residual => ⟨s.parameters,residual,s.body⟩)

private theorem instance_written {s : Scheme} {t : MonoTy} :
    s.Instance t ↔ ∃ a : Lexical.Assignment s.parameters,
      Intro.Compatible a ∧ allHolds a s.bounds ∧ s.body.subst a = t := by
  constructor
  · rintro ⟨a,good,all,seen⟩
    refine ⟨a,good,?_,seen⟩
    intro b mem
    cases b <;> exact all _ mem
  · rintro ⟨a,good,all,seen⟩
    refine ⟨a,good,?_,seen⟩
    intro b mem
    cases b <;> exact all _ mem

private def remainingHolds {n : Nat} (a : Lexical.Assignment n) :
    Option (List (Bound (Fin n))) → Prop
  | none => False
  | some rest => allHolds a rest

private theorem transformed_exact {n : Nat} (a : Lexical.Assignment n)
    {bounds : List (Bound (Fin n))} {out : Option (List (Bound (Fin n)))}
    (h : retain bounds = out) : remainingHolds a out ↔ allHolds a bounds := by
  rw [← h]
  exact retain_exact a bounds

theorem view_exact (s : Scheme) (t : MonoTy) :
    (match view s with
      | none => False
      | some normalized => normalized.Instance t) ↔ s.Instance t := by
  rw [← GraphStructural.same_instances s t]
  cases h : retain (s.bounds.flatMap GraphStructural.expand) with
  | none =>
    simp only [view,h,Option.map_none]
    refine ⟨False.elim,?_⟩
    intro saved
    obtain ⟨a,_,seen,_⟩ := instance_written.mp saved
    exact (transformed_exact (n := s.parameters) a h).mpr seen
  | some bounds =>
    simp only [view,h,Option.map_some]
    rw [instance_written,instance_written]
    constructor
    · rintro ⟨a,compatible,holds,body⟩
      exact ⟨a,compatible,(transformed_exact (n := s.parameters) a h).mp holds,body⟩
    · rintro ⟨a,compatible,holds,body⟩
      exact ⟨a,compatible,(transformed_exact (n := s.parameters) a h).mpr holds,body⟩

private def someModel : Option Scheme → Prop
  | none => False
  | some s => ∃ t, s.Instance t

private theorem structural_model (s : Scheme) : someModel (view s) ↔ ∃ t, s.Instance t := by
  cases seen : view s with
  | none =>
    simp only [someModel]
    refine ⟨False.elim,?_⟩
    rintro ⟨t,fits⟩
    have valid := (view_exact s t).mpr fits
    simp only [seen] at valid
  | some r =>
    simp only [someModel]
    constructor
    · rintro ⟨t,fit⟩
      exact ⟨t,(view_exact s t).mp (by simpa only [seen] using fit)⟩
    · rintro ⟨t,fit⟩
      exact ⟨t,by simpa only [seen] using (view_exact s t).mpr fit⟩

/-- Alternate exact structural decomposition and symbolic call relay.
Only an eligible written step triggers another pass. Exhausting fuel or
space leaves residual constraints, never a negative verdict. -/
def saturate : Nat → Scheme → Option Scheme
  | 0,s => some (GraphFreeDemand.shrink s)
  | fuel+1,s =>
    if s.bounds.length ≤ 128 && GraphClosedCall.applicable s then
      match view (GraphClosedCall.prepare s) with
      | none => none
      | some next => saturate fuel next
    else some (GraphFreeDemand.shrink s)

theorem saturate_exact (fuel : Nat) (s : Scheme) :
    someModel (saturate fuel s) ↔ ∃ t, s.Instance t := by
  induction fuel generalizing s with
  | zero => exact GraphFreeDemand.shrink_equisatisfiable s
  | succ fuel ih =>
    by_cases usable : (s.bounds.length ≤ 128 && GraphClosedCall.applicable s) = true
    · have back := (structural_model (GraphClosedCall.prepare s)).trans
        (GraphClosedCall.prepare_equisatisfiable s)
      cases reached : view (GraphClosedCall.prepare s) with
      | none => simpa [saturate,usable,reached] using back
      | some next =>
        have pass : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
          simpa [reached,someModel] using back
        simpa [saturate,usable,reached] using (ih next).trans pass
    · simpa [saturate,usable,someModel] using GraphFreeDemand.shrink_equisatisfiable s

def settle (fuel : Nat) (s : Scheme) : Option Scheme :=
  if GraphDomainClosure.active s then
    match view (GraphDomainClosure.prepare s) with
    | none => none
    | some next => saturate fuel next
  else saturate fuel s

theorem settle_exact (fuel : Nat) (s : Scheme) :
    someModel (settle fuel s) ↔ ∃ t, s.Instance t := by
  by_cases early : GraphDomainClosure.active s = true
  · have back := (structural_model (GraphDomainClosure.prepare s)).trans
      (GraphDomainClosure.prepare_equisatisfiable s early)
    cases seen : view (GraphDomainClosure.prepare s) with
    | none => simpa [settle,early,seen] using back
    | some next =>
      have part : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
        simpa [seen,someModel] using back
      simpa [settle,early,seen] using (saturate_exact fuel next).trans part
  · simpa [settle,early] using saturate_exact fuel s

private def structuralBridge (s : Scheme) : Option Scheme :=
  match GraphFreeDemand.bridge s with
  | some r => some r
  | none =>
    if FiniteGraphPacket.supported s then none else GraphFreeDemand.arrowBridge s

private theorem structural_bridge_exact (s out : Scheme) (ready : structuralBridge s = some out) :
    (∃ t, out.Instance t) ↔ ∃ t, s.Instance t := by
  cases recordBridge : GraphFreeDemand.bridge s with
  | some r =>
    have eq : r = out := by simpa [structuralBridge,recordBridge] using ready
    subst out
    exact GraphFreeDemand.bridge_equisatisfiable s r recordBridge
  | none =>
    by_cases straight : FiniteGraphPacket.supported s = true
    · simp [structuralBridge,recordBridge,straight] at ready
    · exact GraphFreeDemand.arrow_bridge_equisatisfiable s out
        (by simpa [structuralBridge,recordBridge,straight] using ready)

section RelaySupport
open GraphFreeDemand SharedRecordCertificate
open GroundedPort (boundKeys)

def boundRefs {n : Nat} (fs : List (Bound (Fin n))) : List Nat :=
  fs.flatMap boundKeys

private theorem read_field_ref {n : Nat} {p : Polarity} (fs : RecordTy (Fin n) p)
    (l : Nat) (x : Ty (Fin n) p) (got : readField fs l = some x) :
    keys x ⊆ rowKeys fs := by
  revert l x got
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ row => ∀ l x, readField row l = some x → keys x ⊆ rowKeys row)
    (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro p l x got; simp [readField] at got
  case cons =>
    intro p k t rest _ ih l x got
    by_cases atRoot : k = l
    · have same : t = x := Option.some.inj (by simpa [readField,atRoot] using got)
      subst t
      exact fun _ use => List.mem_append_left _ use
    · have nested : readField rest l = some x := by simpa [readField,atRoot] using got
      exact fun _ use => List.mem_append_right _ (ih l x nested use)

private theorem field_clause_refs {n : Nat} (source target : RecordTy (Fin n) .producer)
    (l : Nat) : boundKeys (GraphStructural.fieldClause source target l) ⊆ rowKeys source ++ rowKeys target := by
  intro j used
  cases wanted : readField target l with
  | none => simp [GraphStructural.fieldClause,wanted,boundKeys,keys] at used
  | some need =>
    cases has : readField source l with
    | none => simp [GraphStructural.fieldClause,wanted,has,GraphStructural.missing,boundKeys,keys,rowKeys] at used
    | some give =>
      have mem : j ∈ keys give ++ keys need := by
        simpa [GraphStructural.fieldClause,wanted,has,boundKeys] using used
      exact (List.mem_append.mp mem).elim
        (fun got => List.mem_append_left _ (read_field_ref _ _ _ has got))
        (fun got => List.mem_append_right _ (read_field_ref _ _ _ wanted got))

private theorem field_check_refs {n : Nat} (source : RecordTy (Fin n) .producer)
    (target : RecordTy (Fin n) .demand) (l : Nat) :
    boundKeys (GraphDemandStructure.fieldCheck source target l) ⊆ rowKeys source ++ rowKeys target := by
  intro j used
  cases wanted : readField target l with
  | none => simp [GraphDemandStructure.fieldCheck,wanted,boundKeys,keys] at used
  | some need =>
    cases has : readField source l with
    | none => simp [GraphDemandStructure.fieldCheck,wanted,has,GraphDemandStructure.missing,boundKeys,keys,rowKeys] at used
    | some give =>
      have mem : j ∈ keys give ++ keys need := by
        simpa [GraphDemandStructure.fieldCheck,wanted,has,boundKeys] using used
      exact (List.mem_append.mp mem).elim
        (fun got => List.mem_append_left _ (read_field_ref _ _ _ has got))
        (fun got => List.mem_append_right _ (read_field_ref _ _ _ wanted got))

private theorem alternative_refs {n : Nat} (t u : Ty (Fin n) .producer)
    (seen : u ∈ ProducerBranchBounds.alternatives t) : keys u ⊆ keys t := by
  cases t with
  | union p q =>
    rcases List.mem_append.mp (by simpa only [ProducerBranchBounds.alternatives] using seen) with l | r
    · exact fun _ use => List.mem_append_left _ (alternative_refs p u l use)
    · exact fun _ use => List.mem_append_right _ (alternative_refs q u r use)
  | _ =>
    simp [ProducerBranchBounds.alternatives] at seen
    subst u
    exact fun _ used => used
termination_by sizeOf t

private theorem lift_closed_refs {n : Nat} {p : Polarity} (t : Ty Empty p) :
    keys (MonomorphicCtor.liftClosed (α := Fin n) t) = [] := by
  unfold MonomorphicCtor.liftClosed
  apply Ty.rec (motive_1 := fun _ t =>
      keys (t.subst (α := Empty) (β := Fin n) (fun _ x => x.elim)) = [])
    (motive_2 := fun _ r =>
      rowKeys (r.subst (α := Empty) (β := Fin n) (fun _ x => x.elim)) = []) (t := t)
  all_goals intros <;> simp_all [Ty.subst,RecordTy.subst,keys,rowKeys]
  case param => rename_i _ i; exact nomatch i

private theorem demand_step_refs {n : Nat} (b : Bound (Fin n)) (rows : List (Bound (Fin n)))
    (read : GraphDemandStructure.step b = some rows) (next : Bound (Fin n)) (seen : next ∈ rows) :
    boundKeys next ⊆ boundKeys b := by
  unfold GraphDemandStructure.step at read
  split at read
  · cases read
    intro j used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    all_goals simp only [boundKeys,keys,List.mem_append] at used ⊢
    · rcases used with hp | hneed
      · exact .inl hp
      · exact .inr (.inl hneed)
    · rcases used with hp | hneed
      · exact .inl hp
      · exact .inr (.inr hneed)
  · cases read
    intro j used
    simp only [List.mem_cons,List.not_mem_nil,or_false] at seen
    rcases seen with rfl | rfl
    all_goals simp only [boundKeys,keys,List.mem_append] at used ⊢
    · rcases used with arg | dom
      · exact .inr (.inl arg)
      · exact .inl (.inl dom)
    · rcases used with result | output
      · exact .inl (.inr result)
      · exact .inr (.inr output)
  · cases read
    obtain ⟨label,_,rfl⟩ := List.mem_map.mp seen
    exact field_check_refs _ _ label
  · contradiction

private theorem requirements_refs {n : Nat} (l r : Ty (Fin n) .demand)
    (rs : List (Bound (Fin n))) (h : GraphArrowDomain.requirements l r = some rs)
    (b : Bound (Fin n)) (m : b ∈ rs) : boundKeys b ⊆ keys l := by
  cases seen : CloseWrittenType.close r with
  | none => simp [GraphArrowDomain.requirements,seen] at h
  | some v =>
    cases plan : RecordDecision.domainPlan v with
    | none => simp [GraphArrowDomain.requirements,seen,plan] at h
    | some p =>
      cases p with
      | represented d =>
        simp [GraphArrowDomain.requirements,seen,plan] at h
        subst rs
        simp at m
        subst b
        simp [boundKeys,lift_closed_refs]
      | impossible =>
        simp [GraphArrowDomain.requirements,seen,plan] at h
        subst rs
        simp at m
      | atomic ds =>
        cases rd : CloseWrittenType.close l with
        | none => simp [GraphArrowDomain.requirements,seen,plan,rd] at h
        | some ll =>
          by_cases t : (RecordDecision.DomainPlan.atomic ds).check ll = true
          · simp [GraphArrowDomain.requirements,seen,plan,rd,t] at h
            subst rs
            simp at m
          · simp [GraphArrowDomain.requirements,seen,plan,rd,t] at h
            subst rs
            simp at m
            subst b
            change [] ⊆ keys l
            exact List.nil_subset _

private theorem branch_refs {n : Nat} (b u : Bound (Fin n))
    (m : u ∈ ProducerBranchBounds.divide b) : boundKeys u ⊆ boundKeys b := by
  cases b <;>
    obtain ⟨t,inside,rfl⟩ := List.mem_map.mp m <;>
    intro j used <;>
    exact (List.mem_append.mp used).elim
      (fun l => List.mem_append_left _ (alternative_refs _ _ inside l))
      (fun r => List.mem_append_right _ r)

private theorem structural_step_refs {n : Nat} (b : Bound (Fin n)) (rs : List (Bound (Fin n)))
    (expanded : GraphStructural.step b = some rs) (u : Bound (Fin n)) (m : u ∈ rs) :
    boundKeys u ⊆ boundKeys b := by
  have h := GraphStructural.existing_step_of_member b rs expanded u m
  clear expanded
  unfold GraphStructural.existingStep at h
  split at h
  · cases h
    obtain ⟨label,_,rfl⟩ := List.mem_map.mp m
    exact field_clause_refs _ _ label
  · rename_i l p r q
    split at h
    · cases h
      simp at m
      subst u
      intro j used
      simp only [boundKeys,keys,List.mem_append] at used ⊢
      rcases used with hP | hQ
      · exact .inl (.inr hP)
      · exact .inr (.inr hQ)
    · cases rq : GraphArrowDomain.requirements l r with
      | none => simp [rq] at h
      | some cs =>
        have eq : .subtype p q :: cs = rs := by simpa [rq] using h
        subst rs
        rcases List.mem_cons.mp m with rfl | inside
        · intro j used
          simp only [boundKeys,keys,List.mem_append] at used ⊢
          rcases used with hP | hQ
          · exact .inl (.inr hP)
          · exact .inr (.inr hQ)
        · intro j used
          exact List.mem_append_left _ (List.mem_append_left _ (requirements_refs l r cs rq _ inside used))
  · cases h
    exact branch_refs _ _ m
  · cases h
    exact branch_refs _ _ m
  · exact demand_step_refs _ _ h _ m

private theorem peel_refs {n : Nat} (k : Nat) (b u : Bound (Fin n))
    (h : u ∈ GraphStructural.peel k b) : boundKeys u ⊆ boundKeys b := by
  induction k generalizing b u with
  | zero => simp [GraphStructural.peel] at h; subst u; exact fun _ used => used
  | succ k ih =>
    cases step : GraphStructural.step b with
    | none => simp [GraphStructural.peel,step] at h; subst u; exact fun _ used => used
    | some rows =>
      have p : u ∈ rows.flatMap (GraphStructural.peel k) := by
        simpa only [GraphStructural.peel,step] using h
      obtain ⟨mid,found,child⟩ := List.mem_flatMap.mp p
      exact fun _ used => structural_step_refs b rows step mid found (ih mid u child used)

theorem expand_refs {n : Nat} (b u : Bound (Fin n)) (h : u ∈ GraphStructural.expand b) :
    boundKeys u ⊆ boundKeys b := by
  unfold GraphStructural.expand at h
  split at h
  · simp at h; subst u; exact fun _ used => used
  · exact peel_refs _ _ _ h

private theorem retain_subset {n : Nat} (rows kept : List (Bound (Fin n)))
    (h : retain rows = some kept) : kept ⊆ rows := by
  induction rows generalizing kept with
  | nil => simp [retain] at h; subst kept; exact fun _ used => used
  | cons r rs ih =>
    cases visible : static r with
    | none =>
      cases next : retain rs with
      | none => simp [retain,visible,next] at h
      | some out =>
        simp [retain,visible,next] at h
        subst kept
        intro b used
        exact (List.mem_cons.mp used).elim (by intro eq; subst b; simp) (fun see => List.mem_cons_of_mem _ (ih _ next see))
    | some answer =>
      cases answer
      · simp [retain,visible] at h
      · exact fun b used => List.mem_cons_of_mem _ (ih _ (by simpa [retain,visible] using h) used)

theorem view_refs {s t : Scheme} (h : view s = some t) : boundRefs t.bounds ⊆ boundRefs s.bounds := by
  unfold view at h
  cases reduced : retain (s.bounds.flatMap GraphStructural.expand) with
  | none => simp [reduced] at h
  | some rs =>
    simp [reduced] at h
    subst t
    intro j used
    obtain ⟨b,inRs,key⟩ := List.mem_flatMap.mp used
    obtain ⟨orig,seen,child⟩ := List.mem_flatMap.mp (retain_subset _ _ reduced inRs)
    exact List.mem_flatMap.mpr ⟨orig,seen,expand_refs _ _ child key⟩


open GraphClosedCall

private theorem written_read {n : Nat} (b : Bound (Fin n)) : written (GraphClosedCall.read b) = b := by
  unfold GraphClosedCall.read
  split <;> rfl

private theorem mark_in_source {n : Nat} (c : Clause n) : marked c ⊆ boundKeys (written c) := by
  cases c with
  | call i d l r =>
    intro j m
    simp only [marked,written,boundKeys,keys,List.mem_append,List.mem_singleton] at m ⊢
    rcases m with use | use | use
    · exact .inl (.inl use)
    · exact .inl (.inr use)
    · exact .inr (.inr use)
  | accept i p =>
    intro j m
    exact List.mem_append_left _ m
  | raw b => cases b <;> exact fun _ m => m

private theorem source_refs_of_blocked {n : Nat} (prog : List (Clause n)) :
    blocked prog ⊆ boundRefs (prog.map written) := by
  intro j use
  obtain ⟨c,inProg,markedKey⟩ := List.mem_flatMap.mp use
  exact List.mem_flatMap.mpr ⟨written c,List.mem_map.mpr ⟨c,inProg,rfl⟩,mark_in_source _ markedKey⟩

private theorem reduced_refs_blocked {n : Nat} (prog : List (Clause n))
    (c : Clause n) (h : c ∈ prog) (b : Bound (Fin n)) (got : b ∈ reducedClause prog c) :
    boundKeys b ⊆ blocked prog := by
  cases c with
  | call i d l r =>
    have every (j : Nat) (m : j ∈ keys d ++ (keys l ++ keys r)) : j ∈ blocked prog :=
      List.mem_flatMap.mpr ⟨.call i d l r,h,m⟩
    by_cases pin : i.val ∈ blocked prog
    · simp [reducedClause,pin] at got
      subst b
      intro j use
      simp only [written,boundKeys,keys,List.mem_append,List.mem_singleton] at use
      rcases use with (inD | inL) | (eq | inR)
      · exact every _ (List.mem_append_left _ inD)
      · exact every _ (List.mem_append_right _ (List.mem_append_left _ inL))
      · simpa [eq] using pin
      · exact every _ (List.mem_append_right _ (List.mem_append_right _ inR))
    · simp [reducedClause,pin] at got
      subst b
      intro j use
      exact every _ (List.mem_append_right _ use)
  | accept i p =>
    have left (j : Nat) (m : j ∈ keys p) : j ∈ blocked prog :=
      List.mem_flatMap.mpr ⟨.accept i p,h,m⟩
    by_cases pin : i.val ∈ blocked prog
    · simp [reducedClause,pin] at got
      subst b
      intro j use
      rcases List.mem_append.mp use with hs | eq
      · exact left _ hs
      · simp only [keys,List.mem_singleton] at eq
        simpa [eq] using pin
    · have m : b ∈ (requirements prog i).map (fun d => Bound.accepts p d) := by
        simpa [reducedClause,pin] using got
      obtain ⟨d,needed,rfl⟩ := List.mem_map.mp m
      obtain ⟨l,r,source⟩ := need_has_call prog i d needed
      intro j use
      rcases List.mem_append.mp use with inP | inD
      · exact left _ inP
      · exact List.mem_flatMap.mpr ⟨.call i d l r,source,List.mem_append_left _ inD⟩
  | raw row =>
    simp [reducedClause] at got
    subst b
    intro j use
    refine List.mem_flatMap.mpr ⟨.raw row,h,?_⟩
    cases row <;> exact use

private theorem prepared_refs_blocked (s : Scheme) :
    boundRefs (prepare s).bounds ⊆ blocked (s.bounds.map GraphClosedCall.read) := by
  intro j use
  obtain ⟨b,used,h⟩ := List.mem_flatMap.mp use
  obtain ⟨c,inside,fromClause⟩ := List.mem_flatMap.mp used
  exact reduced_refs_blocked _ c inside b fromClause h

private theorem blocked_refs_source (s : Scheme) :
    blocked (s.bounds.map GraphClosedCall.read) ⊆ boundRefs s.bounds := by
  intro j use
  have h := source_refs_of_blocked _ use
  simpa [List.map_map,Function.comp_def,written_read] using h

private theorem available_ref (s : Scheme) (active : GraphClosedCall.applicable s = true) :
    ∃ j, j < s.parameters ∧ j ∈ boundRefs s.bounds ∧ j ∉ blocked (s.bounds.map GraphClosedCall.read) := by
  obtain ⟨c,inProg,selected⟩ := List.any_eq_true.mp active
  cases c with
  | call i d l r =>
    have lack : i.val ∉ blocked (s.bounds.map GraphClosedCall.read) := by simpa using selected
    obtain ⟨old,seen,proven⟩ := List.mem_map.mp inProg
    have h : written (.call i d l r) = old := by rw [← proven,written_read]
    refine ⟨i.val,i.isLt,List.mem_flatMap.mpr ⟨old,seen,?_⟩,lack⟩
    rw [← h]
    simp [written,boundKeys,keys]
  | accept => contradiction
  | raw => contradiction

def liveRefs (s : Scheme) : List Nat :=
  (List.range s.parameters).filter (fun j => (boundRefs s.bounds).contains j)

def refCount (s : Scheme) : Nat := (liveRefs s).length

private theorem view_parameters (s t : Scheme) (step : view s = some t) :
    t.parameters = s.parameters := by
  unfold view at step
  cases r : retain (s.bounds.flatMap GraphStructural.expand) with
  | none => simp [r] at step
  | some rows => simp [r] at step; subst t; rfl

private theorem lengthNatSubset (xs ys : List Nat) (distinct : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x rest ih =>
    have apart := (List.nodup_cons.mp distinct)
    have hit := sub List.mem_cons_self
    have inside : rest ⊆ ys.filter (· != x) := by
      intro z used
      have ne : z ≠ x := fun e => apart.1 (e ▸ used)
      exact List.mem_filter.mpr ⟨sub (List.mem_cons_of_mem _ used),by simpa using ne⟩
    have fewer : (ys.filter (· != x)).length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,hit,by simp⟩
    have cap := ih _ apart.2 inside
    simp only [List.length_cons]
    omega

private theorem distinct_range (k : Nat) : (List.range k).Nodup := by
  induction k with
  | zero => exact List.Pairwise.nil
  | succ k ih =>
    rw [List.range_succ]
    exact List.pairwise_append.mpr ⟨ih,List.pairwise_singleton _ _
      , fun a ha b hb => by
          have same : b = k := List.mem_singleton.mp hb
          subst b
          exact Nat.ne_of_lt (List.mem_range.mp ha)⟩

theorem relay_view_decreases (s t : Scheme) (active : GraphClosedCall.applicable s = true)
    (step : view (prepare s) = some t) : refCount t < refCount s := by
  let live := liveRefs s
  let tail := liveRefs t
  have sizeEq : t.parameters = s.parameters := view_parameters (prepare s) t step
  obtain ⟨j,inRange,inS,gone⟩ := available_ref s active
  have missing : j ∉ tail := by
    intro used
    have mem : j ∈ boundRefs t.bounds := by simpa [liveRefs,tail] using (List.mem_filter.mp used).2
    exact gone (prepared_refs_blocked s (view_refs step mem))
  have sub : tail ⊆ live.filter (· != j) := by
    intro u h
    have key : u ∈ boundRefs t.bounds := by simpa [liveRefs,tail] using (List.mem_filter.mp h).2
    have range : u ∈ List.range s.parameters := by simpa [sizeEq,liveRefs,tail] using (List.mem_filter.mp h).1
    have old := blocked_refs_source s (prepared_refs_blocked s (view_refs step key))
    have diff : u ≠ j := by intro eq; subst u; exact missing h
    exact List.mem_filter.mpr ⟨List.mem_filter.mpr ⟨range,by simpa using old⟩,by simpa using diff⟩
  have short : (live.filter (· != j)).length < live.length :=
    List.length_filter_lt_length_iff_exists.mpr ⟨j,List.mem_filter.mpr ⟨List.mem_range.mpr inRange,by simpa using inS⟩,by simp⟩
  exact Nat.lt_of_le_of_lt (lengthNatSubset tail (live.filter (· != j)) ((distinct_range _).filter _) sub) short

#print axioms relay_view_decreases


/-- The counter is not a work limit: each written step strictly removes a
live slot, and zero live slots implies the relay is inactive. Keep the
executable recursion structural; semantic termination proofs are separate. -/
def relayWithinMeasure : Nat → Scheme → Option Scheme
  | 0,s => some s
  | k+1,s =>
    if GraphClosedCall.applicable s then
      match view (GraphClosedCall.prepare s) with
      | none => none
      | some next => relayWithinMeasure k next
    else some s

theorem relay_within_measure_exact (k : Nat) (s : Scheme) :
    someModel (relayWithinMeasure k s) ↔ ∃ t, s.Instance t := by
  induction k generalizing s with
  | zero => exact Iff.rfl
  | succ k ih =>
    by_cases active : GraphClosedCall.applicable s = true
    · have back := (structural_model (GraphClosedCall.prepare s)).trans
        (GraphClosedCall.prepare_equisatisfiable s)
      cases step : view (GraphClosedCall.prepare s) with
      | none => simpa [relayWithinMeasure,active,step] using back
      | some next =>
        have preserved : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
          simpa [step,someModel] using back
        simpa [relayWithinMeasure,active,step] using (ih next).trans preserved
    · simp [relayWithinMeasure,active,someModel]

private theorem active_ref_pos (s : Scheme) (active : GraphClosedCall.applicable s = true) :
    0 < refCount s := by
  obtain ⟨i,inRange,used,_⟩ := available_ref s active
  have existsRef : i ∈ liveRefs s :=
    List.mem_filter.mpr ⟨List.mem_range.mpr inRange,by simpa using used⟩
  exact List.length_pos_of_mem existsRef

theorem relay_within_measure_quiescent (k : Nat) (s t : Scheme)
    (enough : refCount s ≤ k) (seen : relayWithinMeasure k s = some t) :
    GraphClosedCall.applicable t = false := by
  induction k generalizing s t with
  | zero =>
    have eq : s = t := Option.some.inj seen
    subst t
    cases e : GraphClosedCall.applicable s
    · rfl
    · have above := active_ref_pos _ e
      omega
  | succ k ih =>
    cases active : GraphClosedCall.applicable s
    · have eq : s = t := by simpa [relayWithinMeasure,active] using seen
      subst t
      exact active
    · cases step : view (GraphClosedCall.prepare s) with
      | none => simp [relayWithinMeasure,active,step] at seen
      | some next =>
        have smaller := relay_view_decreases s next active step
        exact ih next t (by omega) (by simpa [relayWithinMeasure,active,step] using seen)

/-- Relay until no closed call can be decomposed. The live-variable count
occurs only in the termination proof, not in the executable state. -/
def relayNormalized (s : Scheme) : Option Scheme :=
  if _active : GraphClosedCall.applicable s = true then
    match _stepped : view (GraphClosedCall.prepare s) with
    | none => none
    | some next => relayNormalized next
  else some s
termination_by refCount s
decreasing_by exact relay_view_decreases s next _active _stepped

theorem relay_normalized_eq (k : Nat) (s : Scheme) (room : refCount s ≤ k) :
    relayNormalized s = relayWithinMeasure k s := by
  induction k generalizing s with
  | zero =>
    by_cases active : GraphClosedCall.applicable s = true
    · have positive := active_ref_pos s active
      omega
    · rw [relayNormalized,dite_eq_right active]
      rfl
  | succ k ih =>
    rw [relayNormalized,relayWithinMeasure]
    by_cases active : GraphClosedCall.applicable s = true
    · rw [dite_eq_left active,ite_eq_left active]
      cases jumped : view (GraphClosedCall.prepare s) with
      | none => rfl
      | some next =>
        have smaller := relay_view_decreases s next active jumped
        simpa only [jumped] using ih next (by omega)
    · rw [dite_eq_right active,ite_eq_right active]

def saturateMeasured (s : Scheme) : Option Scheme :=
  (relayNormalized s).map GraphFreeDemand.shrink

theorem saturate_measured_exact (s : Scheme) :
    someModel (saturateMeasured s) ↔ ∃ t, s.Instance t := by
  unfold saturateMeasured
  rw [relay_normalized_eq (refCount s) s (Nat.le_refl _)]
  have raw := relay_within_measure_exact (refCount s) s
  cases h : relayWithinMeasure (refCount s) s with
  | none => simpa [h] using raw
  | some reduced =>
    have rest : (∃ t, reduced.Instance t) ↔ ∃ t, s.Instance t := by simpa [h,someModel] using raw
    simpa [h,someModel] using (GraphFreeDemand.shrink_equisatisfiable reduced).trans rest

def settleMeasured (s : Scheme) : Option Scheme :=
  if GraphDomainClosure.active s then
    match view (GraphDomainClosure.prepare s) with
    | none => none
    | some next => saturateMeasured next
  else saturateMeasured s

theorem settle_measured_exact (s : Scheme) :
    someModel (settleMeasured s) ↔ ∃ t, s.Instance t := by
  by_cases early : GraphDomainClosure.active s = true
  · have back := (structural_model (GraphDomainClosure.prepare s)).trans
      (GraphDomainClosure.prepare_equisatisfiable s early)
    cases seen : view (GraphDomainClosure.prepare s) with
    | none => simpa [settleMeasured,early,seen] using back
    | some next =>
      have part : (∃ t, next.Instance t) ↔ ∃ t, s.Instance t := by
        simpa [seen,someModel] using back
      simpa [settleMeasured,early,seen] using (saturate_measured_exact next).trans part
  · simpa [settleMeasured,early] using saturate_measured_exact s

#print axioms relay_within_measure_quiescent
#print axioms saturateMeasured
#print axioms saturate_measured_exact
#print axioms settle_measured_exact


end RelaySupport

/-- Expose one isolated structural seed to its consumers. For a callable
result, all lower seeds (including repeats from a case) are joined before
substitution. The newly exposed call then goes through the same exact
normalizer, not a guessed type or a second heuristic search. -/
def finishRecordBridge (s : Scheme) : Option Scheme :=
  match structuralBridge s with
  | none => some s
  | some bridged =>
    match view bridged with
    | none => none
    | some r => settleMeasured r

theorem finish_record_bridge_exact (s : Scheme) :
    someModel (finishRecordBridge s) ↔ ∃ t, s.Instance t := by
  cases changed : structuralBridge s with
  | none => simp [finishRecordBridge,changed,someModel]
  | some flat =>
    have targets := (structural_model flat).trans (structural_bridge_exact s flat changed)
    cases step : view flat with
    | none => simpa [finishRecordBridge,changed,step,someModel] using targets
    | some residual =>
      have valid : (∃ t, residual.Instance t) ↔ ∃ t, s.Instance t := by
        simpa [step,someModel] using targets
      simpa only [finishRecordBridge,changed,step] using
        (settle_measured_exact residual).trans valid

/-- A positive record path can pin the producer view of a polymorphic
argument variable, even while its demand view is read at a call site.
Reduce both together before asking the final finite graph. -/
def finishSignedProjection (s : Scheme) : Option Scheme :=
  if FiniteGraphPacket.supported s then some s else
    match ProjectionGraph.SignedPaths.prepare s with
    | none => some s
    | some prepared => (view prepared).map GraphFreeDemand.shrink

theorem finish_signed_projection_exact (s : Scheme) :
    someModel (finishSignedProjection s) ↔ ∃ t, s.Instance t := by
  by_cases direct : FiniteGraphPacket.supported s = true
  · simp [finishSignedProjection,direct,someModel]
  · cases tried : ProjectionGraph.SignedPaths.prepare s with
    | none => simp [finishSignedProjection,direct,tried,someModel]
    | some prepared =>
      have transfer := (structural_model prepared).trans
        (ProjectionGraph.SignedPaths.prepare_equisatisfiable s prepared tried)
      cases flat : view prepared with
      | none => simpa [finishSignedProjection,direct,tried,flat,someModel] using transfer
      | some residual =>
        have valid : (∃ t, residual.Instance t) ↔ ∃ t, s.Instance t := by
          simpa [flat,someModel] using transfer
        simpa [finishSignedProjection,direct,tried,flat,someModel] using
          (GraphFreeDemand.shrink_equisatisfiable residual).trans valid

def finishStructure (s : Scheme) : Option Scheme :=
  (finishRecordBridge s).bind finishSignedProjection

theorem finish_structure_exact (s : Scheme) :
    someModel (finishStructure s) ↔ ∃ t, s.Instance t := by
  have bridge := finish_record_bridge_exact s
  cases produced : finishRecordBridge s with
  | none => simpa [finishStructure,produced,someModel] using bridge
  | some residual =>
    have bridgeModel : (∃ t, residual.Instance t) ↔ ∃ t, s.Instance t := by
      simpa [produced,someModel] using bridge
    simpa [finishStructure,produced] using (finish_signed_projection_exact residual).trans bridgeModel

def working (s : Scheme) : Option Scheme :=
  match view s with
  | none => none
  | some r => (settleMeasured r).bind finishStructure

theorem working_exact (s : Scheme) : someModel (working s) ↔ ∃ t, s.Instance t := by
  refine Iff.trans ?_ (structural_model s)
  cases seen : view s with
  | none => simp [working,seen,someModel]
  | some residual =>
    have valid := settle_measured_exact residual
    cases refined : settleMeasured residual with
    | none => simpa [working,seen,refined,someModel] using valid
    | some remaining =>
      have prior : (∃ t, remaining.Instance t) ↔ ∃ t, residual.Instance t := by
        simpa [refined,someModel] using valid
      simpa [working,seen,refined,someModel] using
        (finish_structure_exact remaining).trans prior

private def oldResidualDecision (s : Scheme) : Option Bool :=
  (FiniteGraphPacket.check s).orElse (fun _ =>
    (FiniteRecordNetwork.check s).orElse (fun _ => FiniteRecordNetwork.checkMixed s))

private theorem old_residual_exact (s : Scheme) (answer : Bool)
    (got : oldResidualDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  cases tried : FiniteGraphPacket.check s with
  | none =>
    cases records : FiniteRecordNetwork.check s with
    | none =>
      exact FiniteRecordNetwork.check_mixed_exact s answer
        (by simpa [oldResidualDecision,tried,records] using got)
    | some verdict =>
      exact FiniteRecordNetwork.check_exact s answer (by simpa [oldResidualDecision,tried,records] using got)
  | some written =>
    have equal : written = answer := by simpa [oldResidualDecision,tried] using got
    subst written
    cases answer with
    | false => exact ⟨fun h => by contradiction,
        fun model => False.elim (FiniteGraphPacket.negative_impossibility _ tried model)⟩
    | true => exact ⟨fun _ => FiniteGraphPacket.positive_model _ tried, fun _ => rfl⟩

namespace OutputIntersection

/-- Split intersections only in positive observations of a demand:
the output of an arrow, never its input. -/
def splitDemand {A : Type} [SizeOf A] : Ty A .demand → List (Ty A .demand)
  | .inter a b => splitDemand a ++ splitDemand b
  | .arrow i r => (splitDemand r).map (Ty.arrow (p := .demand) i)
  | t => [t]
termination_by d => sizeOf d

theorem split_nonempty {A : Type} [SizeOf A] (d : Ty A .demand) : ∃ v, v ∈ splitDemand d := by
  cases d with
  | inter a b =>
    obtain ⟨x,m⟩ := split_nonempty a
    exact ⟨x,by simp [splitDemand,m]⟩
  | arrow i r =>
    obtain ⟨x,m⟩ := split_nonempty r
    exact ⟨.arrow i x,by simp [splitDemand,m]⟩
  | _ => simp [splitDemand]
termination_by sizeOf d

private def atCall (c : CastTable) (arg input : MonoTy) : Nat → Prop
  | 0 => True
  | k+1 => ∀ p, Probe.holdsAt CastTable.empty k input p → Probe.holdsAt c k arg p

private theorem observeCall (c : CastTable) (k : Nat) (i arg : MonoTy) (out : Demand) (p : Probe) :
    Probe.holdsAt c k (.arrow (p := .demand) i out) (.call arg p) ↔ atCall c arg i k ∧ Probe.holdsAt c k out p := by
  cases k <;> exact Iff.rfl

theorem probe_split {A : Type} [SizeOf A] (d : Ty A .demand) (a : (p : Polarity) → A → Ty Empty p)
    (c : CastTable) (k : Nat) (p : Probe) :
    Probe.holdsAt c k (d.subst a) p ↔ ∃ v ∈ splitDemand d, Probe.holdsAt c k (v.subst a) p := by
  cases d with
  | inter l r =>
    rw [Ty.subst,Order.demand_inter_probes,probe_split l a c k p,probe_split r a c k p]
    simp only [splitDemand,List.mem_append]
    constructor
    · rintro (⟨x,h,hx⟩ | ⟨x,h,hx⟩)
      · exact ⟨x,.inl h,hx⟩
      · exact ⟨x,.inr h,hx⟩
    · rintro ⟨x,h,hx⟩
      exact h.elim (fun u => .inl ⟨x,u,hx⟩) (fun u => .inr ⟨x,u,hx⟩)
  | arrow i o =>
    simp only [splitDemand,Ty.subst]
    have mapDesc : (∃ v ∈ (splitDemand o).map (Ty.arrow (p := .demand) i), Probe.holdsAt c k (v.subst a) p) ↔
        (∃ v ∈ splitDemand o, Probe.holdsAt c k (.arrow (p := .demand) (i.subst a) (v.subst a)) p) := by
      constructor
      · rintro ⟨v,h,seen⟩
        obtain ⟨x,xm,rfl⟩ := List.mem_map.mp h
        exact ⟨x,xm,seen⟩
      · rintro ⟨v,h,seen⟩
        exact ⟨.arrow i v,List.mem_map.mpr ⟨v,h,rfl⟩,seen⟩
    rw [mapDesc]
    cases p with
    | call arg q =>
      change Probe.holdsAt c k (.arrow (p := .demand) (i.subst a) (o.subst a)) (.call arg q) ↔
        ∃ v ∈ splitDemand o, Probe.holdsAt c k (.arrow (p := .demand) (i.subst a) (v.subst a)) (.call arg q)
      simp only [observeCall c k (i.subst a) arg]
      rw [probe_split o a c k q]
      constructor
      · rintro ⟨h,⟨x,xm,holds⟩⟩
        exact ⟨x,xm,⟨h,holds⟩⟩
      · rintro ⟨x,xm,⟨h,holds⟩⟩
        exact ⟨h,⟨x,xm,holds⟩⟩
    | trivial =>
      cases k <;> simp only [Probe.holdsAt,Probe.step,and_true,true_iff]
      all_goals exact split_nonempty o
    | _ => cases k <;> simp [Probe.holdsAt,Probe.step]
  | _ => simp [splitDemand]
termination_by sizeOf d

theorem accepts_split {A : Type} [SizeOf A] (d : Ty A .demand) (a : (p : Polarity) → A → Ty Empty p)
    (c : CastTable) (v : MonoTy) :
    Accepts c v (d.subst a) ↔ ∀ t ∈ splitDemand d, Accepts c v (t.subst a) := by
  constructor
  · intro full t mt k p seen
    exact full k p ((probe_split d a .empty k p).mpr ⟨t,mt,seen⟩)
  · intro all k p seen
    obtain ⟨t,mt,one⟩ := (probe_split d a .empty k p).mp seen
    exact all t mt k p one


def splitBound {n : Nat} : Bound (Fin n) → List (Bound (Fin n))
  | .accepts src need => (splitDemand need).map (.accepts src)
  | b => [b]

private theorem split_bound_exact {n : Nat} (b : Bound (Fin n)) (a : Lexical.Assignment n) :
    Apply.Holds a b ↔ ∀ t ∈ splitBound b, Apply.Holds a t := by
  cases b with
  | subtype => simp [splitBound]
  | accepts src need =>
    simpa only [splitBound,List.forall_mem_map,Apply.Holds] using
      accepts_split need a .empty (src.subst a)

def expand (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.flatMap splitBound,s.body⟩

theorem expand_same_instances (s : Scheme) (t : MonoTy) :
    (expand s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,compat,rows,out⟩
    refine ⟨a,compat,?_,out⟩
    intro b bm
    have checked : Apply.Holds a b := (split_bound_exact b a).mpr (fun q qm => by
      have wrote : q ∈ (expand s).bounds := List.mem_flatMap.mpr ⟨b,bm,qm⟩
      cases q <;> exact rows _ wrote)
    cases b <;> exact checked
  · rintro ⟨a,compat,rows,out⟩
    refine ⟨a,compat,?_,out⟩
    intro q qm
    obtain ⟨b,bm,qw⟩ := List.mem_flatMap.mp qm
    have wrote : Apply.Holds a b := by cases b <;> exact rows _ bm
    have checked : Apply.Holds a q := (split_bound_exact b a).mp wrote q qw
    cases q <;> exact checked

def hasSplit {A : Type} [SizeOf A] : Ty A .demand → Bool
  | .inter .. => true
  | .arrow _ result => hasSplit result
  | _ => false
termination_by t => sizeOf t

def applicable (s : Scheme) : Bool := s.bounds.any fun b =>
  match b with
  | .accepts _ need => hasSplit need
  | .subtype .. => false

def decideCanonical (s : Scheme) : Option Bool :=
  if applicable s then FiniteRecordNetwork.checkCanonicalOutputs (expand s) else none

theorem decide_canonical_exact (s : Scheme) (ans : Bool) (got : decideCanonical s = some ans) :
    ans = true ↔ ∃ t, s.Instance t := by
  unfold decideCanonical at got
  split at got
  · exact (ConstraintLanguage.canonical_outputs_exact _ _ got).trans
      ⟨fun ⟨t,h⟩ => ⟨t,(expand_same_instances s t).mp h⟩,
       fun ⟨t,h⟩ => ⟨t,(expand_same_instances s t).mpr h⟩⟩
  · contradiction

end OutputIntersection

private def groundedPacketWith (witness : Scheme → Bool) (grounded : Scheme) : Option Bool :=
  if !FiniteRecordNetwork.hasGroundCallArc grounded then none
  else if !FiniteRecordNetwork.groundCallScan grounded then some false
  else if witness grounded then some true else none

private def legacyGroundedPacketDecision (s : Scheme) : Option Bool :=
  groundedPacketWith (fun x => ([2,3,4,1] : List Nat).any (FiniteRecordNetwork.groundCallWitness x)) s

private def measuredGroundedPacketDecision (s : Scheme) : Option Bool :=
  groundedPacketWith
    (FiniteRecordNetwork.GroundHorizon.partitionInputWitnessWith ConstraintLanguage.checkWrittenOutputGraph) s

private theorem grounded_with_exact (witness : Scheme → Bool)
    (sound : ∀ s, witness s = true → ∃ t, s.Instance t)
    (s : Scheme) (answer : Bool)
    (got : groundedPacketWith witness s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  unfold groundedPacketWith at got
  split at got
  · contradiction
  · split at got
    · rename_i failed
      have no : FiniteRecordNetwork.groundCallScan s = false := by
        simpa only [Bool.not_eq_true'] using failed
      have same : false = answer := Option.some.inj got
      subst answer
      exact ⟨fun h => by contradiction,fun model =>
        False.elim (FiniteRecordNetwork.ground_call_scan_refutes _ no model)⟩
    · split at got
      · rename_i pass
        have same : true = answer := Option.some.inj got
        subst answer
        exact ⟨fun _ => sound s pass,fun _ => rfl⟩
      · contradiction

private theorem legacy_grounded_packet_exact (s : Scheme) (answer : Bool)
    (got : legacyGroundedPacketDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  apply grounded_with_exact _ ?_ s answer got
  intro s pass
  obtain ⟨fuel,_,witness⟩ := List.any_eq_true.mp pass
  exact FiniteRecordNetwork.ground_call_witness_sound _ fuel witness

private theorem measured_grounded_packet_exact (s : Scheme) (answer : Bool)
    (got : measuredGroundedPacketDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t :=
  grounded_with_exact _ (FiniteRecordNetwork.GroundHorizon.partition_input_witness_with_sound
    ConstraintLanguage.check_written_output_graph_exact) s answer got

private theorem measured_grounded_keeps (s : Scheme) (answer : Bool)
    (old : legacyGroundedPacketDecision s = some answer) :
    measuredGroundedPacketDecision s = some answer := by
  cases arc : FiniteRecordNetwork.hasGroundCallArc s with
  | false => simp [legacyGroundedPacketDecision,groundedPacketWith,arc] at old
  | true =>
    cases scan : FiniteRecordNetwork.groundCallScan s with
    | false =>
      simpa [legacyGroundedPacketDecision,measuredGroundedPacketDecision,
        groundedPacketWith,arc,scan] using old
    | true =>
      by_cases yes : ([2,3,4,1] : List Nat).any (FiniteRecordNetwork.groundCallWitness s) = true
      · have live := FiniteRecordNetwork.GroundHorizon.partition_input_witness_with_previous
          ConstraintLanguage.check_written_output_graph_exact s
          (FiniteRecordNetwork.GroundHorizon.input_witness_previous s yes)
        simpa [legacyGroundedPacketDecision,measuredGroundedPacketDecision,
          groundedPacketWith,arc,scan,yes,live] using old
      · simp [legacyGroundedPacketDecision,groundedPacketWith,arc,scan,yes] at old

/-- Switching the already active grounded stage does not lose a verdict
even when the preceding measured witness used more than four depths. -/
private theorem partition_grounded_keeps_measured (s : Scheme) (answer : Bool)
    (old : groundedPacketWith FiniteRecordNetwork.GroundHorizon.inputWitness s = some answer) :
    measuredGroundedPacketDecision s = some answer := by
  cases arc : FiniteRecordNetwork.hasGroundCallArc s with
  | false => simp [groundedPacketWith,arc] at old
  | true =>
    cases scan : FiniteRecordNetwork.groundCallScan s with
    | false => simpa [measuredGroundedPacketDecision,groundedPacketWith,arc,scan] using old
    | true =>
      cases previous : FiniteRecordNetwork.GroundHorizon.inputWitness s with
      | false => simp [groundedPacketWith,arc,scan,previous] at old
      | true =>
        have live := FiniteRecordNetwork.GroundHorizon.partition_input_witness_with_previous
          ConstraintLanguage.check_written_output_graph_exact s previous
        simpa [measuredGroundedPacketDecision,groundedPacketWith,arc,scan,previous,live] using old

#print axioms partition_grounded_keeps_measured

namespace OutputPaths
/-- A written output requirement can be named by a fresh positive/negative
pair. The canonical least producer and exact mirror supply a compatible
pair in the forward direction, not a naive polarity conversion. -/
theorem factor_output_demand
    (source arg : MonoTy) (required : Demand) :
    Accepts CastTable.empty source (.arrow arg required) ↔
    ∃ p : MonoTy, ∃ q : Demand,
      (∀ c k probe, Probe.holdsAt c k p probe → Probe.holdsAt c k q probe) ∧
      Accepts CastTable.empty source (.arrow arg q) ∧
      Accepts CastTable.empty p required := by
  constructor
  · intro known
    have best := ConstraintLanguage.canonical_least required
    have compatibility : ∀ c k probe,
        Probe.holdsAt c k (ConstraintLanguage.canonicalLeast required) probe →
        Probe.holdsAt c k (ConstraintLanguage.mirrorLeast required) probe :=
      fun c k probe => (ConstraintLanguage.least_has_exact_mirror required c k probe).mp
    have self : Accepts CastTable.empty (ConstraintLanguage.canonicalLeast required) (ConstraintLanguage.mirrorLeast required) :=
      fun k probe => (ConstraintLanguage.least_has_exact_mirror required CastTable.empty k probe).mpr
    have translate (t : MonoTy) (fits : Accepts CastTable.empty t required) :
        Accepts CastTable.empty t (ConstraintLanguage.mirrorLeast required) :=
      fun k probe observed => best.2 t fits CastTable.empty k probe (self k probe observed)
    exact ⟨_,_,compatibility,FiniteRecordNetwork.map_call_acceptance arg _ _ translate source known,best.1⟩
  · rintro ⟨p,q,compatible,path,last⟩
    have translate (t : MonoTy) (fits : Accepts CastTable.empty t q) :
        Accepts CastTable.empty t required :=
      fun k probe need => fits k probe (compatible _ k probe (last k probe need))
    exact FiniteRecordNetwork.map_call_acceptance arg _ _ translate source path


private def liftTy {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : Ty (Fin (n+1)) p :=
  t.subst (fun _ i => .param i.castSucc)

private abbrev restrict {n : Nat} (a : Lexical.Assignment (n+1)) : Lexical.Assignment n :=
  fun p i => a p i.castSucc

private theorem read_lift {n : Nat} {p : Polarity} (t : Ty (Fin n) p)
    (a : Lexical.Assignment (n+1)) : (liftTy t).subst a = t.subst (restrict a) :=
  Apply.subst_rename Fin.castSucc a t

private def addPort {n : Nat} (a : Lexical.Assignment n) (p : MonoTy) (q : Demand) :
    Lexical.Assignment (n+1) :=
  fun sign i => Fin.lastCases (match sign with | .producer => p | .demand => q) (a sign) i

private theorem restrict_addPort {n : Nat} (a : Lexical.Assignment n) (p : MonoTy) (q : Demand) :
    restrict (addPort a p q) = a := by
  funext sign i
  simp [restrict,addPort]

private theorem addPort_fits {n : Nat} (a : Lexical.Assignment n) (p : MonoTy) (q : Demand)
    (agrees : Intro.Compatible a) (new : ∀ c k probe, Probe.holdsAt c k p probe → Probe.holdsAt c k q probe) :
    Intro.Compatible (addPort a p q) := by
  intro i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simpa [addPort] using new
  · simpa [addPort] using agrees j

abbrev before {n : Nat} (rows : List (Bound (Fin n)))
    (source arg body : Ty (Fin n) .producer) (r : Ty (Fin n) .demand) : Scheme :=
  ⟨n,.accepts source (.arrow arg r)::rows,body⟩

abbrev after {n : Nat} (rows : List (Bound (Fin n)))
    (source arg body : Ty (Fin n) .producer) (r : Ty (Fin n) .demand) : Scheme :=
  ⟨n+1,.accepts (liftTy source) (.arrow (liftTy arg) (.param (Fin.last n))) ::
    .accepts (.param (Fin.last n)) (liftTy r) :: rows.map (Apply.mapBound Fin.castSucc), liftTy body⟩

theorem one_row_factor_same_instance {n : Nat} (rows : List (Bound (Fin n)))
    (source arg body : Ty (Fin n) .producer) (r : Ty (Fin n) .demand) (out : MonoTy) :
    (after rows source arg body r).Instance out ↔ (before rows source arg body r).Instance out := by
  constructor
  · rintro ⟨a,agree,all,returned⟩
    have first : Accepts CastTable.empty (source.subst (restrict a))
        (.arrow (arg.subst (restrict a)) (a .demand (Fin.last n))) := by
      have yes := all _ List.mem_cons_self
      have onArg := read_lift (p := Polarity.demand.flip) arg a
      simpa only [Ty.subst,read_lift,onArg,Polarity.flip] using yes
    have second : Accepts CastTable.empty (a .producer (Fin.last n)) (r.subst (restrict a)) := by
      have yes := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simpa only [Ty.subst,read_lift] using yes
    have combined := (factor_output_demand _ _ _).mpr ⟨_,_,agree (Fin.last n),first,second⟩
    refine ⟨restrict a,fun j => agree j.castSucc,?_,by simpa only [read_lift] using returned⟩
    intro b asked
    rcases List.mem_cons.mp asked with rfl | inRows
    · change Accepts CastTable.empty (source.subst (restrict a))
        (.arrow (arg.subst (restrict a)) (r.subst (restrict a)))
      exact combined
    · have yes := all (Apply.mapBound Fin.castSucc b) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨b,inRows,rfl⟩)))
      have mapped : Apply.Holds a (Apply.mapBound Fin.castSucc b) := by cases b <;> exact yes
      have read := (Apply.holds_mapBound Fin.castSucc a b).mp mapped
      cases b <;> exact read
  · rintro ⟨a,agree,all,returned⟩
    have written : Accepts CastTable.empty (source.subst a) (.arrow (arg.subst a) (r.subst a)) :=
      all _ List.mem_cons_self
    obtain ⟨p,q,compatible,path,last⟩ := (factor_output_demand _ _ _).mp written
    let act := addPort a p q
    have restores : restrict act = a := restrict_addPort _ _ _
    refine ⟨act,addPort_fits a p q agree compatible,?_,by simpa only [read_lift,restores] using returned⟩
    intro b asked
    rcases List.mem_cons.mp asked with rfl | later
    · have onArg := read_lift (p := Polarity.demand.flip) arg act
      simpa only [Ty.subst,read_lift,onArg,Polarity.flip,restores,act,addPort,Fin.lastCases_last] using path
    · rcases List.mem_cons.mp later with rfl | inRows
      · simpa only [Ty.subst,read_lift,restores,act,addPort,Fin.lastCases_last] using last
      · obtain ⟨orig,member,rfl⟩ := List.mem_map.mp inRows
        have yes := all orig (List.mem_cons_of_mem _ member)
        have hit : Apply.Holds a orig := by cases orig <;> exact yes
        have old : Apply.Holds (restrict act) orig := restores.symm ▸ hit
        have mapped := (Apply.holds_mapBound Fin.castSucc act orig).mpr old
        cases orig <;> exact mapped



/-- Factoring a singleton field uses its actual full-cast producer
projection. Merely changing the polarity of a field type would not
justify the new subtype row. -/
theorem factor_field_demand (p : MonoTy) (l : Nat) (d : Demand) :
    Accepts CastTable.empty p (.record (.cons l d .nil)) ↔
    ∃ payload, Subtype p (.record (.cons l payload .nil)) ∧
      Accepts CastTable.empty payload d := by
  constructor
  · intro ok
    have projected := (ConstraintLanguage.producer_field_acceptance _ _ _ _).mp ok
    cases seen : ConstraintLanguage.producerField p l with
    | none =>
      rw [seen] at projected
      exact False.elim projected
    | some value =>
      rw [seen] at projected
      have below := (ConstraintLanguage.raw_field_ceiling_exact p l value).mpr (by
        rw [seen]
        exact Order.subtype_refl _)
      exact ⟨value,below,projected⟩
  · rintro ⟨payload,below,fits⟩
    apply below CastTable.empty
    apply (ConstraintLanguage.producer_field_acceptance _ _ _ _).mpr
    simp only [ConstraintLanguage.producerField,CastExtension.fieldAt,ite_true]
    exact fits

private abbrev beforeField {n : Nat} (rows : List (Bound (Fin n)))
    (source body : Ty (Fin n) .producer) (label : Nat) (r : Ty (Fin n) .demand) : Scheme :=
  ⟨n,.accepts source (.record (.cons label r .nil))::rows,body⟩

private abbrev afterField {n : Nat} (rows : List (Bound (Fin n)))
    (source body : Ty (Fin n) .producer) (label : Nat) (r : Ty (Fin n) .demand) : Scheme :=
  ⟨n+1,.subtype (liftTy source) (.record (.cons label (.param (Fin.last n)) .nil)) ::
    .accepts (.param (Fin.last n)) (liftTy r) :: rows.map (Apply.mapBound Fin.castSucc), liftTy body⟩

theorem field_factor_same_instance {n : Nat} (rows : List (Bound (Fin n)))
    (source body : Ty (Fin n) .producer) (label : Nat) (r : Ty (Fin n) .demand) (out : MonoTy) :
    (afterField rows source body label r).Instance out ↔ (beforeField rows source body label r).Instance out := by
  constructor
  · rintro ⟨a,agree,all,returned⟩
    have first : Subtype (source.subst (restrict a))
        (.record (.cons label (a .producer (Fin.last n)) .nil)) := by
      have yes := all _ List.mem_cons_self
      simpa only [Ty.subst,RecordTy.subst,read_lift] using yes
    have second : Accepts CastTable.empty (a .producer (Fin.last n)) (r.subst (restrict a)) := by
      have yes := all _ (List.mem_cons_of_mem _ List.mem_cons_self)
      simpa only [Ty.subst,read_lift] using yes
    have combined := (factor_field_demand _ _ _).mpr ⟨_,first,second⟩
    refine ⟨restrict a,fun j => agree j.castSucc,?_,by simpa only [read_lift] using returned⟩
    intro b asked
    rcases List.mem_cons.mp asked with rfl | inRows
    · exact combined
    · have yes := all (Apply.mapBound Fin.castSucc b) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_map.mpr ⟨b,inRows,rfl⟩)))
      have mapped : Apply.Holds a (Apply.mapBound Fin.castSucc b) := by cases b <;> exact yes
      have read := (Apply.holds_mapBound Fin.castSucc a b).mp mapped
      cases b <;> exact read
  · rintro ⟨a,agree,all,returned⟩
    have written : Accepts CastTable.empty (source.subst a) (.record (.cons label (r.subst a) .nil)) :=
      all _ List.mem_cons_self
    obtain ⟨payload,first,second⟩ := (factor_field_demand _ _ _).mp written
    let act := addPort a payload (PolarView.demandView payload)
    have restores : restrict act = a := restrict_addPort _ _ _
    refine ⟨act,addPort_fits a payload _ agree (PolarView.demandView_guarantees payload),?_,
      by simpa only [read_lift,restores] using returned⟩
    intro b asked
    rcases List.mem_cons.mp asked with rfl | later
    · simpa only [Ty.subst,RecordTy.subst,read_lift,restores,act,addPort,Fin.lastCases_last] using first
    · rcases List.mem_cons.mp later with rfl | inRows
      · simpa only [Ty.subst,read_lift,restores,act,addPort,Fin.lastCases_last] using second
      · obtain ⟨orig,member,rfl⟩ := List.mem_map.mp inRows
        have yes := all orig (List.mem_cons_of_mem _ member)
        have hit : Apply.Holds a orig := by cases orig <;> exact yes
        have old : Apply.Holds (restrict act) orig := restores.symm ▸ hit
        have mapped := (Apply.holds_mapBound Fin.castSucc act orig).mpr old
        cases orig <;> exact mapped


private def fieldsWritten {A : Type} {p : Polarity} : RecordTy A p → List Nat
  | .nil => []
  | .cons l _ fs => l :: fieldsWritten fs

private theorem fields_written_subst {A B : Type} {p : Polarity} (fs : RecordTy A p)
    (f : (p : Polarity) → A → Ty B p) : fieldsWritten (fs.subst f) = fieldsWritten fs := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => fieldsWritten (fs.subst f) = fieldsWritten fs) (t := fs)
  all_goals intros
  case nil => rfl
  case cons p l t tail _ ih => simp [RecordTy.subst,fieldsWritten,ih]
  all_goals exact True.intro

private def distinctFields {A : Type} {p : Polarity} (fs : RecordTy A p) : Bool :=
  decide (fieldsWritten fs).Nodup

private theorem distinct_fields_subst {A B : Type} {p : Polarity} (fs : RecordTy A p)
    (f : (p : Polarity) → A → Ty B p) : distinctFields (fs.subst f) = distinctFields fs := by
  simp [distinctFields,fields_written_subst]

private theorem split_distinct_field {A : Type} {p : Polarity} (l : Nat) (d : Ty A p) (fs : RecordTy A p)
    (unique : distinctFields (.cons l d fs) = true) :
    l ∉ fieldsWritten fs ∧ distinctFields fs = true := by
  have both : (l :: fieldsWritten fs).Nodup := of_decide_eq_true unique
  exact ⟨(List.nodup_cons.mp both).1,decide_eq_true (List.nodup_cons.mp both).2⟩

private theorem missing_field_subst {A : Type} {p : Polarity} (fs : RecordTy A p)
    (a : (p : Polarity) → A → Ty Empty p) (l : Nat) (away : l ∉ fieldsWritten fs) :
    CastExtension.fieldAt (fs.subst a) l = none := by
  revert away
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => l ∉ fieldsWritten fs → CastExtension.fieldAt (fs.subst a) l = none)
    (t := fs)
  all_goals intros
  case nil => rfl
  case cons p k t tail _ ih away =>
    have notThis : k ≠ l := fun eq => away (by simp [fieldsWritten,eq])
    have notRest : l ∉ fieldsWritten tail := fun h => away (List.mem_cons_of_mem _ h)
    simp [RecordTy.subst,CastExtension.fieldAt,notThis,ih notRest]
  all_goals exact True.intro

private theorem record_cons_probes (l : Nat) (d : Demand) (fs : RecordTy Empty .demand)
    (absent : CastExtension.fieldAt fs l = none) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (.record (.cons l d fs)) q ↔
       Probe.holdsAt c k (.record (.cons l d .nil)) q ∨ Probe.holdsAt c k (.record fs) q := by
  cases q with
  | field j probe =>
    rw [CastExtension.holds_field,CastExtension.holds_field,CastExtension.holds_field]
    by_cases h : l = j
    · subst j
      simp [CastExtension.fieldAt,absent]
    · simp [CastExtension.fieldAt,h]
  | _ => cases k <;> simp [Probe.holdsAt,Probe.step]

private theorem accepts_cons (p : MonoTy) (l : Nat) (d : Demand) (fs : RecordTy Empty .demand)
    (absent : CastExtension.fieldAt fs l = none) :
    Accepts CastTable.empty p (.record (.cons l d fs)) ↔
      Accepts CastTable.empty p (.record (.cons l d .nil)) ∧ Accepts CastTable.empty p (.record fs) := by
  constructor
  · intro ok
    exact ⟨fun k q h => ok k q ((record_cons_probes _ _ _ absent _ _ _).mpr (.inl h)),
      fun k q h => ok k q ((record_cons_probes _ _ _ absent _ _ _).mpr (.inr h))⟩
  · intro both k q h
    exact ((record_cons_probes _ _ _ absent _ _ _).mp h).elim (both.1 k q) (both.2 k q)

private def recordRemainder {n : Nat} (source : Ty (Fin n) .producer) (fs : RecordTy (Fin n) .demand) :
    List (Bound (Fin n)) :=
  match fs with
  | .nil => []
  | .cons .. => [.accepts source (.record fs)]

/-- Keep the other visible fields at the receiver when taking a field
edge. The caller prefix remains shared by all resulting requirements. -/
theorem field_list_factor_same_instance {n : Nat} (rows : List (Bound (Fin n)))
    (source body : Ty (Fin n) .producer) (l : Nat) (r : Ty (Fin n) .demand)
    (fs : RecordTy (Fin n) .demand) (unique : distinctFields (.cons l r fs) = true) (out : MonoTy) :
    (afterField (recordRemainder source fs ++ rows) source body l r).Instance out ↔
      (⟨n,.accepts source (.record (.cons l r fs))::rows,body⟩ : Scheme).Instance out := by
  refine (field_factor_same_instance _ _ _ _ _ _).trans ?_
  cases fs with
  | nil => exact Iff.rfl
  | cons k t rest =>
    have away := (split_distinct_field l r (.cons k t rest) unique).1
    constructor
    · rintro ⟨a,coherent,all,output⟩
      have absent := missing_field_subst (.cons k t rest) a l away
      have first : Accepts CastTable.empty (source.subst a) (.record (.cons l (r.subst a) .nil)) :=
        all _ List.mem_cons_self
      have tail : Accepts CastTable.empty (source.subst a) (.record ((RecordTy.cons k t rest).subst a)) :=
        all _ (List.mem_cons_of_mem _ List.mem_cons_self)
      refine ⟨a,coherent,?_,output⟩
      intro b h
      rcases List.mem_cons.mp h with rfl | other
      · exact (accepts_cons _ _ _ _ absent).mpr ⟨first,tail⟩
      · cases b <;> exact all _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ other))
    · rintro ⟨a,coherent,all,output⟩
      have absent := missing_field_subst (.cons k t rest) a l away
      have original : Accepts CastTable.empty (source.subst a) (.record (.cons l (r.subst a) ((RecordTy.cons k t rest).subst a))) :=
        all _ List.mem_cons_self
      obtain ⟨first,tail⟩ := (accepts_cons _ _ _ _ absent).mp original
      refine ⟨a,coherent,?_,output⟩
      intro b h
      rcases List.mem_cons.mp h with rfl | later
      · exact first
      · rcases List.mem_cons.mp later with rfl | other
        · exact tail
        · cases b <;> exact all _ (List.mem_cons_of_mem _ other)

mutual
/-- Output call/field work with an extra unit for a written terminal.
Distinct record fields carry independent work beneath one shared root. -/
private def spineWeight {A : Type} {p : Polarity} (allowOpen : Bool) : Ty A p → Nat
  | .param _ => 0
  | .arrow _ r => 1 + spineWeight allowOpen r
  | .record fs => if allowOpen then
      if distinctFields fs then 1 + fieldWeight allowOpen fs else 1
    else 0
  | _ => if allowOpen then 1 else 0
termination_by structural t => t

private def fieldWeight {A : Type} {p : Polarity} (allowOpen : Bool) : RecordTy A p → Nat
  | .nil => 0
  | .cons _ child tail => max 1 (spineWeight allowOpen child) + fieldWeight allowOpen tail
termination_by structural fs => fs
end

private theorem weights_rename {A B : Type} (f : A → B) {p : Polarity}
    (allowOpen : Bool) (t : Ty A p) :
    spineWeight allowOpen (t.subst (fun _ i => .param (f i))) = spineWeight allowOpen t := by
  apply Ty.rec (motive_1 := fun _ t => spineWeight allowOpen (t.subst (fun _ i => .param (f i))) = spineWeight allowOpen t)
    (motive_2 := fun _ fs => fieldWeight allowOpen (fs.subst (fun _ i => .param (f i))) =
      fieldWeight allowOpen fs) (t := t)
  all_goals intros <;> cases allowOpen <;> simp_all [spineWeight,Ty.subst,RecordTy.subst,fieldWeight,distinct_fields_subst]

private def inputAllowed {A : Type} {p : Polarity} (allowOpen : Bool) (t : Ty A p) : Bool :=
  allowOpen || (CloseWrittenType.close t).isSome

private theorem input_allowed_rename {A B : Type} (f : A → B) {p : Polarity}
    (allowOpen : Bool) (t : Ty A p) :
    inputAllowed allowOpen (t.subst (fun _ i => .param (f i))) = inputAllowed allowOpen t := by
  simp [inputAllowed,FiniteRecordNetwork.close_written_rename]

mutual
/-- Follow written call outputs and distinct visible record fields.
Unchanged closed leaves still use the existing test for a literal demand. -/
private def namedPath {A : Type} {p : Polarity} (allowOpen : Bool) : Ty A p → Bool
  | .param _ => true
  | .arrow a r => inputAllowed allowOpen a && namedPath allowOpen r
  | .record fs => allowOpen && (if distinctFields fs then fieldLanguage allowOpen fs
      else (CloseWrittenType.close (.record fs)).isSome)
  | t => allowOpen && (CloseWrittenType.close t).isSome
termination_by structural t => t

private def fieldLanguage {A : Type} {p : Polarity} (allowOpen : Bool) : RecordTy A p → Bool
  | .nil => true
  | .cons _ d fs => namedPath allowOpen d && fieldLanguage allowOpen fs
termination_by structural fs => fs
end

private theorem path_rename {A B : Type} (f : A → B) {p : Polarity} (allowOpen : Bool) (t : Ty A p) :
    namedPath allowOpen (t.subst (fun _ i => .param (f i))) = namedPath allowOpen t := by
  apply Ty.rec (motive_1 := fun _ t => namedPath allowOpen (t.subst (fun _ i => .param (f i))) = namedPath allowOpen t)
    (motive_2 := fun _ fs => fieldLanguage allowOpen (fs.subst (fun _ i => .param (f i))) =
      fieldLanguage allowOpen fs) (t := t)
  all_goals intros
  all_goals try rfl
  case arrow => simp_all [namedPath,Ty.subst,input_allowed_rename]
  case union l r _ _ =>
    exact congrArg (fun x => allowOpen && x.isSome)
      (FiniteRecordNetwork.close_written_rename f (.union l r))
  case inter l r _ _ =>
    exact congrArg (fun x => allowOpen && x.isSome)
      (FiniteRecordNetwork.close_written_rename f (.inter l r))
  case record fs ih =>
    have closed := FiniteRecordNetwork.close_written_rename f (.record fs)
    change CloseWrittenType.close (.record (fs.subst (fun _ i => .param (f i)))) =
      CloseWrittenType.close (.record fs) at closed
    simp [namedPath,Ty.subst,distinct_fields_subst,ih,closed]
  case cons => simp_all [fieldLanguage,RecordTy.subst]

private def rowDebt {n : Nat} (allowOpen : Bool) : Bound (Fin n) → Nat
  | .accepts (.param _) need => if namedPath allowOpen need then (spineWeight allowOpen need).pred else 0
  | _ => 0

private def debt {n : Nat} (allowOpen : Bool) (rows : List (Bound (Fin n))) : Nat :=
  (rows.map (rowDebt allowOpen)).sum

private theorem row_debt_map {n : Nat} (allowOpen : Bool) (b : Bound (Fin n)) :
    rowDebt allowOpen (Apply.mapBound Fin.castSucc b) = rowDebt allowOpen b := by
  cases b with
  | subtype => rfl
  | accepts source result =>
    cases source <;> simp [rowDebt,Apply.mapBound,Ty.subst,path_rename,weights_rename]

private theorem debt_map {n : Nat} (allowOpen : Bool) (rows : List (Bound (Fin n))) :
    debt allowOpen (rows.map (Apply.mapBound Fin.castSucc)) = debt allowOpen rows := by
  simp only [debt,List.map_map,Function.comp_def,row_debt_map]

private structure Point (n : Nat) where
  source : Ty (Fin n) .producer
  input : Ty (Fin n) .producer
  result : Ty (Fin n) .demand
  rest : List (Bound (Fin n))
  field : Option Nat := none
  siblings : RecordTy (Fin n) .demand := .nil

private def Point.row {n : Nat} (x : Point n) : Bound (Fin n) :=
  match x.field with
  | none => .accepts x.source (.arrow x.input x.result)
  | some label => .accepts x.source (.record (.cons label x.result x.siblings))

private def Point.Good {n : Nat} (x : Point n) (allowOpen : Bool) : Prop :=
  (∃ i, x.source = .param i) ∧ namedPath allowOpen x.result = true ∧
    match x.field with
    | none => inputAllowed allowOpen x.input = true ∧ 0 < spineWeight allowOpen x.result
    | some l => allowOpen = true ∧ distinctFields (.cons l x.result x.siblings) = true ∧
      fieldLanguage allowOpen x.siblings = true

private def cutRow {n : Nat} (allowOpen : Bool) (b : Bound (Fin n)) (rest : List (Bound (Fin n))) : Option (Point n) :=
  match b with
  | .accepts (.param i) (.arrow a r) =>
    if namedPath allowOpen (.arrow (p := .demand) a r) && decide (0 < spineWeight allowOpen r) then
      some ⟨.param i,a,r,rest,none,.nil⟩
    else none
  | .accepts (.param i) (.record (.cons l r fs)) =>
    if (allowOpen && distinctFields (.cons l r fs)) && fieldLanguage allowOpen (.cons l r fs) then
      some ⟨.param i,.never,r,rest,some l,fs⟩
    else none
  | _ => none

private theorem cut_row_sound {n : Nat} (allowOpen : Bool) (b : Bound (Fin n)) (rows : List (Bound (Fin n))) (p : Point n)
    (selected : cutRow allowOpen b rows = some p) : p.row = b ∧ p.rest = rows ∧ p.Good allowOpen := by
  unfold cutRow at selected
  split at selected
  · split at selected
    · rename_i good
      cases selected
      have outer := Bool.and_eq_true_iff.mp good
      have pair := Bool.and_eq_true_iff.mp outer.1
      exact ⟨rfl,rfl,⟨_,rfl⟩,pair.2,pair.1,of_decide_eq_true outer.2⟩
    · contradiction
  · split at selected
    · rename_i good
      cases selected
      have pair := Bool.and_eq_true_iff.mp good
      have mode := Bool.and_eq_true_iff.mp pair.1
      have langs := Bool.and_eq_true_iff.mp pair.2
      exact ⟨rfl,rfl,⟨_,rfl⟩,langs.1,mode.1,mode.2,langs.2⟩
    · contradiction
  · contradiction

private theorem cut_row_none_debt {n : Nat} (allowOpen : Bool) (b : Bound (Fin n)) (rows : List (Bound (Fin n)))
    (notSelected : cutRow allowOpen b rows = none) : rowDebt allowOpen b = 0 := by
  cases b with
  | subtype => rfl
  | accepts source result =>
    cases source with
    | param i =>
      cases result with
      | arrow a r =>
        cases path : namedPath allowOpen (Ty.arrow (p := .demand) a r) with
        | false => simp [rowDebt,path]
        | true =>
          cases cost : spineWeight allowOpen r with
          | zero => simp [rowDebt,path,spineWeight,cost]
          | succ k => simp [cutRow,path,cost] at notSelected
      | record fs =>
        cases fs with
        | nil => cases allowOpen <;> simp [rowDebt,spineWeight,fieldWeight]
        | cons l r tail =>
          cases allowOpen with
          | false => simp [rowDebt,spineWeight]
          | true =>
            cases unique : distinctFields (RecordTy.cons l r tail) with
            | false => simp [rowDebt,spineWeight,unique]
            | true =>
              cases yes : fieldLanguage true (RecordTy.cons l r tail) with
              | false => simp [rowDebt,namedPath,unique,yes]
              | true => simp [cutRow,unique,yes] at notSelected
      | _ => cases allowOpen <;> simp [rowDebt,spineWeight]
    | _ => rfl

private def select {n : Nat} (allowOpen : Bool) : List (Bound (Fin n)) → Option (Point n)
  | [] => none
  | b::tail =>
    match cutRow allowOpen b tail with
    | some p => some p
    | none => (select allowOpen tail).map (fun x => { x with rest := b::x.rest })

private theorem select_sound {n : Nat} (allowOpen : Bool) (rows : List (Bound (Fin n))) (x : Point n)
    (picked : select allowOpen rows = some x) :
    rows.Perm (x.row::x.rest) ∧ x.Good allowOpen := by
  induction rows generalizing x with
  | nil => contradiction
  | cons hd tl ih =>
    cases h : cutRow allowOpen hd tl with
    | some p =>
      have pEq : p = x := by simpa [select,h] using picked
      subst x
      obtain ⟨hr,ht,hg⟩ := cut_row_sound allowOpen hd tl p h
      exact ⟨by rw [hr,ht],hg⟩
    | none =>
      cases restPick : select allowOpen tl with
      | none => simp [select,h,restPick] at picked
      | some y =>
        have hit := ih y restPick
        have eq : {y with rest := hd::y.rest} = x := by simpa [select,h,restPick] using picked
        subst x
        exact ⟨(hit.1.cons hd).trans (List.Perm.swap _ _ _),hit.2⟩

private theorem before_perm {n : Nat} (rows alt : List (Bound (Fin n)))
    (same : rows.Perm alt) (body : Ty (Fin n) .producer) (t : MonoTy) :
    (⟨n,rows,body⟩ : Scheme).Instance t ↔ (⟨n,alt,body⟩ : Scheme).Instance t := by
  constructor
  · rintro ⟨a,compatible,all,found⟩
    refine ⟨a,compatible,?_,found⟩
    intro b h
    cases b <;> exact all _ ((same.mem_iff).mpr h)
  · rintro ⟨a,compatible,all,found⟩
    refine ⟨a,compatible,?_,found⟩
    intro b h
    cases b <;> exact all _ ((same.mem_iff).mp h)

private def Point.edge {n : Nat} (p : Point n) : Bound (Fin (n+1)) :=
  match p.field with
  | none => .accepts (liftTy p.source) (.arrow (liftTy p.input) (.param (Fin.last n)))
  | some l => .subtype (liftTy p.source) (.record (.cons l (.param (Fin.last n)) .nil))

private def Point.remaining {n : Nat} (p : Point n) : List (Bound (Fin n)) :=
  match p.field with
  | none => p.rest
  | some _ => recordRemainder p.source p.siblings ++ p.rest

private def next (s : Scheme) (p : Point s.parameters) : Scheme :=
  ⟨s.parameters+1,p.edge :: .accepts (.param (Fin.last s.parameters)) (liftTy p.result) ::
        p.remaining.map (Apply.mapBound Fin.castSucc),liftTy s.body⟩

private theorem next_exact (allowOpen : Bool) (s : Scheme) (p : Point s.parameters)
    (picked : select allowOpen s.bounds = some p) (t : MonoTy) : (next s p).Instance t ↔ s.Instance t := by
  obtain ⟨order,_,_,kind⟩ := select_sound allowOpen s.bounds p picked
  have order := (before_perm s.bounds (p.row::p.rest) order s.body t).symm
  refine Iff.trans ?_ order
  cases step : p.field with
  | none =>
    simpa only [next,Point.edge,Point.row,Point.remaining,step] using
      one_row_factor_same_instance p.rest p.source p.input s.body p.result t
  | some l =>
    have h : allowOpen = true ∧ distinctFields (.cons l p.result p.siblings) = true ∧
        fieldLanguage allowOpen p.siblings = true := by simpa only [step] using kind
    simpa only [next,Point.edge,Point.row,Point.remaining,step] using
      field_list_factor_same_instance p.rest p.source s.body l p.result p.siblings h.2.1 t

private theorem next_slots (s : Scheme) (p : Point s.parameters) :
    (next s p).parameters = s.parameters + 1 := rfl

private theorem perm_debt {n : Nat} (allowOpen : Bool) {l r : List (Bound (Fin n))} (h : l.Perm r) :
    debt allowOpen l = debt allowOpen r := by
  induction h with
  | nil => rfl
  | cons hd _ ih =>
    exact congrArg (fun m => rowDebt allowOpen hd + m) ih
  | swap x y l =>
    change rowDebt allowOpen y + (rowDebt allowOpen x + debt allowOpen l) = rowDebt allowOpen x + (rowDebt allowOpen y + debt allowOpen l)
    omega
  | trans _ _ l r => exact l.trans r

private theorem debt_append {n : Nat} (mode : Bool) (a b : List (Bound (Fin n))) :
    debt mode (a++b) = debt mode a + debt mode b := by
  simp [debt,List.map_append,List.sum_append]

private theorem record_debt {n : Nat} (i : Fin n) (fs : RecordTy (Fin n) .demand)
    (unique : distinctFields fs = true) (written : fieldLanguage true fs = true) :
    rowDebt true (.accepts (.param i) (.record fs)) = fieldWeight true fs := by
  have path : namedPath true (.record fs) = true := by
    simp [namedPath,unique,written]
  simp only [rowDebt,path,ite_true,spineWeight,unique]
  rw [Nat.add_comm 1]
  rfl

private theorem next_debt (allowOpen : Bool) (s : Scheme) (p : Point s.parameters)
    (picked : select allowOpen s.bounds = some p) : debt allowOpen (next s p).bounds + 1 = debt allowOpen s.bounds := by
  obtain ⟨before,⟨i,si⟩,result,kind⟩ := select_sound allowOpen s.bounds p picked
  have permDebt : debt allowOpen s.bounds = debt allowOpen (p.row::p.rest) := perm_debt allowOpen before
  have sameDepth : spineWeight allowOpen (liftTy p.result) = spineWeight allowOpen p.result :=
    weights_rename Fin.castSucc allowOpen p.result
  have samePath : namedPath allowOpen (liftTy p.result) = true :=
    (path_rename Fin.castSucc allowOpen p.result).trans result
  have second : rowDebt allowOpen (.accepts (.param (Fin.last s.parameters)) (liftTy p.result)) =
      (spineWeight allowOpen p.result).pred := by
    simp only [rowDebt,samePath,ite_true,sameDepth]
  rw [permDebt]
  cases step : p.field with
  | none =>
    have tested : inputAllowed allowOpen p.input = true ∧ 0 < spineWeight allowOpen p.result := by
      simpa only [step] using kind
    have first : rowDebt allowOpen (.accepts (liftTy p.source)
        (.arrow (liftTy p.input) (.param (Fin.last s.parameters)))) = 0 := by
      simp [si,liftTy,Ty.subst,rowDebt,spineWeight]
    have ci : inputAllowed (p := Polarity.demand.flip) allowOpen p.input = true := tested.1
    have goodPath : namedPath allowOpen (Ty.arrow (p := .demand) p.input p.result) = true := by
      change (inputAllowed (p := Polarity.demand.flip) allowOpen p.input && namedPath allowOpen p.result) = true
      rw [ci,result]
      rfl
    change debt allowOpen (next s p).bounds + 1 = rowDebt allowOpen p.row + debt allowOpen p.rest
    simp only [next,Point.edge,Point.remaining,step]
    change rowDebt allowOpen (.accepts (liftTy p.source)
      (.arrow (liftTy p.input) (.param (Fin.last s.parameters)))) +
      (rowDebt allowOpen (.accepts (.param (Fin.last s.parameters)) (liftTy p.result)) +
      debt allowOpen (p.rest.map (Apply.mapBound Fin.castSucc))) + 1 = _
    rw [first,second,debt_map]
    have old : rowDebt allowOpen p.row = spineWeight allowOpen p.result := by
      simp only [Point.row,step,si,rowDebt,goodPath,ite_true,spineWeight]
      rw [Nat.add_comm 1]
      rfl
    rw [old]
    have pred := Nat.succ_pred_eq_of_pos tested.2
    omega
  | some l =>
    have mode : allowOpen = true ∧ distinctFields (.cons l p.result p.siblings) = true ∧
        fieldLanguage allowOpen p.siblings = true := by simpa only [step] using kind
    have eq := mode.1
    subst allowOpen
    have certain := (split_distinct_field _ _ _ mode.2.1).2
    change debt true (next s p).bounds + 1 = rowDebt true p.row + debt true p.rest
    simp only [next,Point.edge,Point.remaining,step]
    change 0 + (rowDebt true (.accepts (.param (Fin.last s.parameters)) (liftTy p.result)) +
      debt true ((recordRemainder p.source p.siblings ++ p.rest).map (Apply.mapBound Fin.castSucc))) + 1 = _
    rw [second,debt_map,debt_append,Nat.zero_add]
    have rest : debt true (recordRemainder p.source p.siblings) = fieldWeight true p.siblings := by
      cases sib : p.siblings with
      | nil => rfl
      | cons k d tail =>
        rw [si]
        change rowDebt true (.accepts (.param i) (.record (.cons k d tail))) + 0 = _
        rw [Nat.add_zero]
        exact record_debt i _ (sib ▸ certain) (sib ▸ mode.2.2)
    rw [rest]
    have old : rowDebt true p.row = max 1 (spineWeight true p.result) + fieldWeight true p.siblings := by
      rw [Point.row,step,si,record_debt i _ mode.2.1 (Bool.and_eq_true_iff.mpr ⟨result,mode.2.2⟩)]
      rfl
    rw [old]
    have cost (k : Nat) : k.pred + 1 = max 1 k := by
      cases k with
      | zero => rfl
      | succ k =>
        change k + 1 = max 1 (k + 1)
        exact (Nat.max_eq_right (Nat.succ_le_succ (Nat.zero_le k))).symm
    calc
      (spineWeight true p.result).pred + (fieldWeight true p.siblings + debt true p.rest) + 1 =
          ((spineWeight true p.result).pred + 1) + fieldWeight true p.siblings + debt true p.rest := by omega
      _ = _ := by rw [cost]

private theorem next_decreases (allowOpen : Bool) (s : Scheme) (p : Point s.parameters)
    (picked : select allowOpen s.bounds = some p) : debt allowOpen (next s p).bounds < debt allowOpen s.bounds := by
  rw [←next_debt allowOpen s p picked]
  exact Nat.lt_succ_self _

private theorem debt_of_no_selection {n : Nat} (allowOpen : Bool) (rows : List (Bound (Fin n)))
    (noneFound : select allowOpen rows = none) : debt allowOpen rows = 0 := by
  induction rows with
  | nil => rfl
  | cons b tail ih =>
    cases h : cutRow allowOpen b tail with
    | some p => simp [select,h] at noneFound
    | none =>
      have rest : select allowOpen tail = none := by simpa [select,h] using noneFound
      change rowDebt allowOpen b + debt allowOpen tail = 0
      rw [cut_row_none_debt allowOpen b tail h,ih rest]

private def normalizeBy (allowOpen : Bool) (s : Scheme) : Scheme :=
  match _h : select allowOpen s.bounds with
  | none => s
  | some p => normalizeBy allowOpen (next s p)
termination_by debt allowOpen s.bounds
decreasing_by exact next_decreases _ _ _ _h

private theorem normalize_by_exact (allowOpen : Bool) (s : Scheme) (t : MonoTy) :
    (normalizeBy allowOpen s).Instance t ↔ s.Instance t := by
  generalize h : debt allowOpen s.bounds = measure
  induction measure using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [normalizeBy]
    split
    · exact Iff.rfl
    · rename_i p picked
      have lt := next_decreases allowOpen s p picked
      rw [h] at lt
      exact (ih _ lt _ rfl).trans (next_exact allowOpen s p picked t)

private theorem normalize_by_finishes (allowOpen : Bool) (s : Scheme) :
    debt allowOpen (normalizeBy allowOpen s).bounds = 0 ∧
      (normalizeBy allowOpen s).parameters = s.parameters + debt allowOpen s.bounds := by
  generalize h : debt allowOpen s.bounds = measure
  induction measure using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [normalizeBy]
    split
    · rename_i noFound
      have zero := debt_of_no_selection allowOpen s.bounds noFound
      have hk := h.symm.trans zero
      exact ⟨zero,by rw [hk,Nat.add_zero]⟩
    · rename_i p picked
      have lt := next_decreases allowOpen s p picked
      have debtEq := next_debt allowOpen s p picked
      have slots : (next s p).parameters = s.parameters+1 := next_slots s p
      have done := ih _ (h ▸ lt) (next s p) rfl
      refine ⟨done.1,?_⟩
      calc
        (normalizeBy allowOpen (next s p)).parameters =
            (next s p).parameters + debt allowOpen (next s p).bounds := done.2
        _ = (s.parameters+1) + debt allowOpen (next s p).bounds := congrArg (fun z => z + debt allowOpen (next s p).bounds) slots
        _ = s.parameters + (debt allowOpen (next s p).bounds+1) := by omega
        _ = s.parameters+k := congrArg (fun z => s.parameters+z) (debtEq.trans h)

/-- The closed-only spelling is kept for clients of the original path grammar. -/
def normalize (s : Scheme) : Scheme := normalizeBy false s

theorem normalize_exact (s : Scheme) (t : MonoTy) : (normalize s).Instance t ↔ s.Instance t :=
  normalize_by_exact false s t

theorem normalize_finishes (s : Scheme) :
    debt false (normalize s).bounds = 0 ∧ (normalize s).parameters = s.parameters + debt false s.bounds :=
  normalize_by_finishes false s

/-- The common path language extends rows already readable under freshening
by a named sequence of written, closed-input calls. These are constraints,
not extra surface-language tests or exceptional example branches. -/
inductive RowClass {n : Nat} : Bound (Fin n) → Prop
  | old (b : Bound (Fin n))
      (read : FiniteRecordNetwork.coversJointBound b = true) : RowClass b
  | path (i : Fin n) (r : Ty (Fin n) .demand)
      (written : namedPath false r = true) : RowClass (.accepts (.param i) r)

private theorem row_class_rename {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n))
    (h : RowClass b) : RowClass (Apply.mapBound f b) := by
  cases h with
  | old b read =>
    apply RowClass.old
    exact (FiniteRecordNetwork.covers_joint_rename f b).trans read
  | path i r closed =>
    apply RowClass.path (f i)
    exact (path_rename f false r).trans closed

private theorem next_class (s : Scheme) (p : Point s.parameters)
    (picked : select false s.bounds = some p) (all : ∀ b ∈ s.bounds, RowClass b) :
    ∀ b ∈ (next s p).bounds, RowClass b := by
  obtain ⟨order,⟨i,si⟩,result,mode⟩ := select_sound false s.bounds p picked
  cases step : p.field with
  | some l => simp [step] at mode
  | none =>
    have cm : inputAllowed false p.input = true ∧ 0 < spineWeight false p.result := by
      simpa only [step] using mode
    have ci := cm.1
    intro b mem
    simp only [next,Point.edge,Point.remaining,step] at mem
    change b ∈ .accepts (liftTy p.source) (.arrow (liftTy p.input) (.param (Fin.last s.parameters))) ::
      .accepts (.param (Fin.last s.parameters)) (liftTy p.result) ::
      p.rest.map (Apply.mapBound Fin.castSucc) at mem
    rcases List.mem_cons.mp mem with rfl | later
    · rw [si]
      apply RowClass.path i.castSucc
      have seen : inputAllowed (p := Polarity.demand.flip) false (liftTy (p := Polarity.demand.flip) p.input) = true := by
        exact (input_allowed_rename Fin.castSucc false p.input).trans ci
      simp only [namedPath,seen,Bool.true_and]
    · rcases List.mem_cons.mp later with rfl | other
      · apply RowClass.path (Fin.last s.parameters)
        exact (path_rename Fin.castSucc false p.result).trans result
      · obtain ⟨original,origMem,eq⟩ := List.mem_map.mp other
        subst b
        exact row_class_rename Fin.castSucc original
          (all original (order.mem_iff.mpr (List.mem_cons_of_mem _ origMem)))
  

theorem normalize_stays_in_class (s : Scheme) (all : ∀ b ∈ s.bounds, RowClass b) :
    ∀ b ∈ (normalize s).bounds, RowClass b := by
  generalize h : debt false s.bounds = measure
  induction measure using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [normalize,normalizeBy]
    split
    · exact all
    · rename_i p picked
      exact ih _ (h ▸ next_decreases false s p picked) (next s p) (next_class s p picked all) rfl

private theorem row_debt_le {n : Nat} (allowOpen : Bool) (rows : List (Bound (Fin n))) (b : Bound (Fin n))
    (mem : b ∈ rows) : rowDebt allowOpen b ≤ debt allowOpen rows := by
  induction rows with
  | nil => contradiction
  | cons hd rest ih =>
    change rowDebt allowOpen b ≤ rowDebt allowOpen hd + debt allowOpen rest
    rcases List.mem_cons.mp mem with rfl | mem
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih mem) (Nat.le_add_left _ _)

private theorem flat_path_read {n : Nat} (i : Fin n) (r : Ty (Fin n) .demand)
    (written : namedPath false r = true) (small : (spineWeight false r).pred = 0) :
    FiniteRecordNetwork.coversJointBound (.accepts (.param i) r) = true := by
  cases r with
  | param j => exact FiniteRecordNetwork.covers_named_demand i j
  | arrow a r =>
    have parsed := Bool.and_eq_true_iff.mp written
    have closed : (CloseWrittenType.close a).isSome = true := by simpa [inputAllowed] using parsed.1
    cases r with
    | param j => exact FiniteRecordNetwork.covers_closed_call i j a closed
    | arrow b d =>
      have impossible : (1 + (1 + spineWeight false d)).pred = 0 := small
      have additive (k : Nat) : (1 + (1+k)).pred = Nat.succ k := by
        rw [Nat.add_comm 1 k, Nat.add_comm 1 (k+1)]
        rfl
      rw [additive] at impossible
      exact False.elim (Nat.succ_ne_zero _ impossible)
    | record fs =>
      have bad := parsed.2
      cases fs with
      | nil => simp [namedPath] at bad
      | cons l d tail => cases tail <;> simp [namedPath] at bad
    | _ => simp [namedPath] at parsed
  | record fs =>
    cases fs with
    | nil => simp [namedPath] at written
    | cons l d tail => cases tail <;> simp [namedPath] at written
  | _ => simp [namedPath] at written

private theorem read_flat_row {n : Nat} (b : Bound (Fin n)) (known : RowClass b)
    (small : rowDebt false b = 0) : FiniteRecordNetwork.coversJointBound b = true := by
  cases known with
  | old _ read => exact read
  | path i r written =>
    exact flat_path_read i r written (by simpa only [rowDebt,written,ite_true] using small)

theorem canonical_reader_covers_normal_form (s : Scheme)
    (all : ∀ b ∈ s.bounds, RowClass b) :
    FiniteRecordNetwork.canonicalOutputGrammar (normalize s) = true := by
  unfold FiniteRecordNetwork.canonicalOutputGrammar
  apply List.all_eq_true.mpr
  intro b mem
  have limit := row_debt_le false (normalize s).bounds b mem
  rw [(normalize_finishes s).1] at limit
  exact read_flat_row b (normalize_stays_in_class s all b mem) (Nat.eq_zero_of_le_zero limit)

/-- On the entire stated language the canonical solver is decisive, not a
bounded proposal. The original result type and its instances are retained. -/
theorem canonical_reader_decides_original (s : Scheme)
    (all : ∀ b ∈ s.bounds, RowClass b) :
    FiniteRecordNetwork.checkCanonicalOutputs (normalize s) =
        some (FiniteRecordNetwork.groundCallScan (normalize s)) ∧
      (FiniteRecordNetwork.groundCallScan (normalize s) = true ↔ ∃ t, s.Instance t) := by
  have witness := FiniteRecordNetwork.canonical_output_grammar_decides _
    (canonical_reader_covers_normal_form s all)
  refine ⟨witness,(ConstraintLanguage.canonical_outputs_exact _ _ witness).trans ?_⟩
  exact exists_congr (normalize_exact s)


namespace VisibleOutput

mutual
def trimOut {A : Type} {p : Polarity} : Ty A p → Ty A p
  | .arrow a r => .arrow a (trimOut r)
  | .inter x y => .inter (trimOut x) (trimOut y)
  | .record fs => .record (trimRows [] fs)
  | t => t
termination_by structural t => t

def trimRows {A : Type} {p : Polarity} (seen : List Nat) : RecordTy A p → RecordTy A p
  | .nil => .nil
  | .cons l d fs =>
    if l ∈ seen then trimRows seen fs
    else .cons l (trimOut d) (trimRows (l::seen) fs)
termination_by structural fs => fs
end

private theorem observe_cons {p : Polarity} (c : CastTable) (k l j : Nat)
    (d : Ty Empty p) (fs : RecordTy Empty p) (q : Probe) :
    Probe.holdsAt c k (.record (.cons l d fs)) (.field j q) ↔
      if l = j then Probe.holdsAt c k d q else
        Probe.holdsAt c k (.record fs) (.field j q) := by
  rw [CastExtension.holds_field,CastExtension.holds_field]
  by_cases h : l = j
  · subst j
    simp [CastExtension.fieldAt]
  · simp [CastExtension.fieldAt,h]

theorem trim_probes {A : Type} {p : Polarity} (t : Ty A p)
    (assign : (p : Polarity) → A → Ty Empty p) :
    ∀ (c : CastTable) (k : Nat) (q : Probe),
      Probe.holdsAt c k ((trimOut t).subst assign) q ↔ Probe.holdsAt c k (t.subst assign) q := by
  apply Ty.rec (motive_1 := fun _ t => ∀ c k q,
     Probe.holdsAt c k ((trimOut t).subst assign) q ↔ Probe.holdsAt c k (t.subst assign) q)
    (motive_2 := fun p fs => ∀ seen c k j q,
      Probe.holdsAt c k (.record (p := p) ((trimRows seen fs).subst assign)) (.field j q) ↔
      j ∉ seen ∧ Probe.holdsAt c k (.record (fs.subst assign)) (.field j q)) (t := t)
  case param => intros; rfl
  case int => intros; rfl
  case bool => intros; rfl
  case unit => intros; rfl
  case never => intros; rfl
  case any => intros; rfl
  case union => intros; rfl
  case nominal => intros; rfl
  case arrow =>
    intro pol a r ia ir c k q
    cases q with
    | call actual probe =>
      cases k with
      | zero =>
        change (True ∧ Probe.holdsAt c 0 ((trimOut r).subst assign) probe) ↔
          (True ∧ Probe.holdsAt c 0 (r.subst assign) probe)
        exact and_congr Iff.rfl (ir c 0 probe)
      | succ d =>
        change ((∀ test, Probe.holdsAt CastTable.empty d (a.subst assign) test →
          Probe.holdsAt c d actual test) ∧ Probe.holdsAt c (d+1) ((trimOut r).subst assign) probe) ↔
          ((∀ test, Probe.holdsAt CastTable.empty d (a.subst assign) test →
          Probe.holdsAt c d actual test) ∧ Probe.holdsAt c (d+1) (r.subst assign) probe)
        exact and_congr Iff.rfl (ir c (d+1) probe)
    | _ => cases k <;> rfl
  case inter =>
    intro a b ia ib c k q
    simp only [trimOut,Ty.subst,Order.demand_inter_probes,ia,ib]
  case record =>
    intro pol fs ih c k q
    cases q with
    | field j probe => simpa [trimOut,Ty.subst] using ih [] c k j probe
    | _ => cases k <;> rfl
  case nil =>
    intro seen c k j q
    simp [trimRows,RecordTy.subst,CastExtension.holds_field,CastExtension.fieldAt]
  case cons =>
    intro pol l d fs head tail seen c k j q
    by_cases visited : l ∈ seen
    · by_cases same : l = j
      · subst j
        simp only [trimRows,visited,ite_true,tail,RecordTy.subst,observe_cons,not_true_eq_false,false_and]
      · simp [trimRows,visited,tail,RecordTy.subst,observe_cons,same]
    · by_cases same : l = j
      · subst j
        simp [trimRows,visited,RecordTy.subst,observe_cons,head]
      · simp [trimRows,visited,tail,RecordTy.subst,observe_cons,same,Ne.symm same]

theorem trim_rows_distinct_and_fresh {A : Type} {p : Polarity} (fs : RecordTy A p) :
    ∀ used, (fieldsWritten (trimRows used fs)).Nodup ∧
      ∀ l ∈ fieldsWritten (trimRows used fs), l ∉ used := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => ∀ used, (fieldsWritten (trimRows used fs)).Nodup ∧
        ∀ l ∈ fieldsWritten (trimRows used fs), l ∉ used) (t := fs)
  case nil => intro used; simp [trimRows,fieldsWritten]
  case cons =>
    intro p label d fs _ tail used
    by_cases visited : label ∈ used
    · simpa [trimRows,visited] using tail used
    · obtain ⟨distinct,fresh⟩ := tail (label::used)
      simp only [trimRows,visited,ite_false,fieldsWritten,List.nodup_cons]
      refine ⟨⟨fun found => fresh label found (by simp),distinct⟩,?_⟩
      intro j usedJ
      rcases List.mem_cons.mp usedJ with rfl | rest
      · exact visited
      · exact fun before => fresh j rest (List.mem_cons_of_mem _ before)
  all_goals intros; exact True.intro

private def bound {n : Nat} : Bound (Fin n) → Bound (Fin n)
  | .accepts p d => .accepts p (trimOut d)
  | b => b

private theorem bound_preserves {n : Nat} (a : Lexical.Assignment n) (b : Bound (Fin n)) :
    Apply.Holds a (bound b) ↔ Apply.Holds a b := by
  cases b with
  | subtype => rfl
  | accepts p d =>
    change Accepts CastTable.empty (p.subst a) ((trimOut d).subst a) ↔
      Accepts CastTable.empty (p.subst a) (d.subst a)
    constructor
    · intro fits k q read
      exact fits k q ((trim_probes d a CastTable.empty k q).mpr read)
    · intro fits k q read
      exact fits k q ((trim_probes d a CastTable.empty k q).mp read)

def trimScheme (s : Scheme) : Scheme := ⟨s.parameters,s.bounds.map bound,s.body⟩

/-- This is an exact change of written observations, not a change to
record types stored in the returned scheme or in call inputs. -/
theorem trim_scheme_instances (s : Scheme) (t : MonoTy) :
    (trimScheme s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,agree,rows,found⟩
    refine ⟨a,agree,?_,found⟩
    intro b used
    have valid : Apply.Holds a (bound b) := by
      have done := rows (bound b) (List.mem_map.mpr ⟨b,used,rfl⟩)
      cases b <;> exact done
    have old := (bound_preserves a b).mp valid
    cases b <;> exact old
  · rintro ⟨a,agree,rows,found⟩
    refine ⟨a,agree,?_,found⟩
    intro b used
    obtain ⟨old,mem,rfl⟩ := List.mem_map.mp used
    have valid : Apply.Holds a old := by cases old <;> exact rows _ mem
    have changed := (bound_preserves a old).mpr valid
    cases old <;> exact changed

end VisibleOutput

private def expose (s : Scheme) : Scheme :=
  if Yulang.Goal.GraphNormalize.OutputIntersection.applicable s then
    Yulang.Goal.GraphNormalize.OutputIntersection.expand s
  else s

private theorem expose_exact (s : Scheme) (t : MonoTy) : (expose s).Instance t ↔ s.Instance t := by
  unfold expose
  split
  · exact Yulang.Goal.GraphNormalize.OutputIntersection.expand_same_instances _ _
  · exact Iff.rfl

private def exposeOpen (s : Scheme) : Scheme := expose (VisibleOutput.trimScheme s)

private theorem expose_open_exact (s : Scheme) (t : MonoTy) : (exposeOpen s).Instance t ↔ s.Instance t :=
  (expose_exact _ _).trans (VisibleOutput.trim_scheme_instances _ _)

/-- The existing exact graph solver only consumes the temporary normalized
scheme; inference itself does not return the additional output slots. -/
private def decideClosed (s : Scheme) : Option Bool :=
  let work := expose s
  if (select false work.bounds).isSome then
    FiniteRecordNetwork.checkCanonicalOutputs (normalize work)
  else none

private theorem decide_closed_exact (s : Scheme) (v : Bool) (seen : decideClosed s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  unfold decideClosed at seen
  dsimp only at seen
  split at seen
  · refine (ConstraintLanguage.canonical_outputs_exact _ _ seen).trans ?_
    constructor
    · rintro ⟨t,has⟩
      exact ⟨t,(expose_exact s t).mp ((normalize_exact _ t).mp has)⟩
    · rintro ⟨t,has⟩
      exact ⟨t,(normalize_exact _ t).mpr ((expose_exact s t).mpr has)⟩
  · contradiction

/-- Both readers use the same decreasing exact factorization. Open
arguments themselves are not approximated or grounded by this step. -/
def normalizeWithOpen (s : Scheme) : Scheme := normalizeBy true s

theorem normalize_with_open_exact (s : Scheme) (t : MonoTy) :
    (normalizeWithOpen s).Instance t ↔ s.Instance t :=
  normalize_by_exact true s t

theorem normalize_with_open_finishes (s : Scheme) :
    debt true (normalizeWithOpen s).bounds = 0 ∧
      (normalizeWithOpen s).parameters = s.parameters + debt true s.bounds :=
  normalize_by_finishes true s


/-- The native grammar plus arbitrary authored argument spines ending
at a named boundary. This declaration describes the input language
before normalizing, not a test of a solver answer or of a constructed model. -/
inductive NativeRowClass {n : Nat} : Bound (Fin n) → Prop
  | native (b : Bound (Fin n)) (read : OpenOutputTrace.nativeBound b = true) : NativeRowClass b
  | output (i : Fin n) (r : Ty (Fin n) .demand)
      (path : namedPath true r = true) : NativeRowClass (.accepts (.param i) r)

private theorem native_class_rename {n m : Nat} (f : Fin n → Fin m) (b : Bound (Fin n))
    (h : NativeRowClass b) : NativeRowClass (Apply.mapBound f b) := by
  cases h with
  | native b read => exact .native _ ((OpenOutputTrace.native_bound_rename f b).trans read)
  | output i r path => exact .output (f i) _ ((path_rename f true r).trans path)

private theorem next_native_class (s : Scheme) (p : Point s.parameters)
    (picked : select true s.bounds = some p) (all : ∀ b ∈ s.bounds, NativeRowClass b) :
    ∀ b ∈ (next s p).bounds, NativeRowClass b := by
  obtain ⟨order,⟨i,si⟩,path,kind⟩ := select_sound true s.bounds p picked
  intro b used
  have old : ∀ row ∈ p.rest, NativeRowClass row := by
    intro row chosen
    exact all row (order.mem_iff.mpr (List.mem_cons_of_mem _ chosen))
  have tail : ∀ row ∈ (.accepts (.param (Fin.last s.parameters)) (liftTy p.result) ::
      p.remaining.map (Apply.mapBound Fin.castSucc)), NativeRowClass row := by
    intro row mem
    rcases List.mem_cons.mp mem with rfl | other
    · exact .output _ _ ((path_rename Fin.castSucc true p.result).trans path)
    · obtain ⟨orig,member,rfl⟩ := List.mem_map.mp other
      apply native_class_rename Fin.castSucc orig
      cases step : p.field with
      | none => exact old _ (by simpa only [Point.remaining,step] using member)
      | some l =>
        simp only [Point.remaining,step,List.mem_append] at member
        rcases member with added | previous
        · have m : true = true ∧ distinctFields (.cons l p.result p.siblings) = true ∧
              fieldLanguage true p.siblings = true := by simpa only [step] using kind
          have unique := (split_distinct_field _ _ _ m.2.1).2
          have retain : namedPath true (.record p.siblings) = true := by simp [namedPath,unique,m.2.2]
          cases sib : p.siblings with
          | nil => simp [recordRemainder,sib] at added
          | cons l₂ d rest =>
            simp only [recordRemainder,sib,List.mem_singleton] at added
            rw [added,si]
            apply NativeRowClass.output
            simpa only [sib] using retain
        · exact old _ previous
  cases step : p.field with
  | none =>
    simp only [next,Point.edge,step] at used
    rcases List.mem_cons.mp used with first | rest
    · rw [first,si]
      exact .native _ (OpenOutputTrace.native_named_call i.castSucc (Fin.last s.parameters) (liftTy p.input))
    · exact tail _ rest
  | some l =>
    simp only [next,Point.edge,step] at used
    rcases List.mem_cons.mp used with first | rest
    · rw [first,si]
      exact .native _ (OpenOutputTrace.native_named_field i.castSucc (Fin.last s.parameters) l)
    · exact tail _ rest

private theorem normalize_open_stays_in_class (s : Scheme)
    (all : ∀ b ∈ s.bounds, NativeRowClass b) :
    ∀ b ∈ (normalizeWithOpen s).bounds, NativeRowClass b := by
  generalize size : debt true s.bounds = measure
  induction measure using Nat.strongRecOn generalizing s with
  | ind k ih =>
    rw [normalizeWithOpen,normalizeBy]
    split
    · exact all
    · rename_i p picked
      exact ih _ (size ▸ next_decreases true s p picked) (next s p)
        (next_native_class s p picked all) rfl

private theorem native_flat_output {n : Nat} (i : Fin n) (r : Ty (Fin n) .demand)
    (written : namedPath true r = true) (small : (spineWeight true r).pred = 0) :
    OpenOutputTrace.nativeBound (.accepts (.param i) r) = true := by
  cases r with
  | param j => exact OpenOutputTrace.native_named_acceptance i j
  | arrow a r =>
    cases r with
    | param j => exact OpenOutputTrace.native_named_call i j a
    | arrow b d => simp [spineWeight] at small
    | record fs =>
      cases unique : distinctFields fs <;> simp [spineWeight,unique] at small
    | _ => simp [spineWeight] at small
  | record fs =>
    cases fs with
    | nil =>
      apply OpenOutputTrace.native_closed_limit
      rfl
    | cons l d tail =>
      cases unique : distinctFields (RecordTy.cons l d tail) with
      | false =>
        apply OpenOutputTrace.native_closed_limit
        simpa [namedPath,unique] using written
      | true =>
        simp [spineWeight,unique,fieldWeight] at small
  | _ =>
    apply OpenOutputTrace.native_closed_limit
    simpa [namedPath] using written

/-- The native reader must cover the resulting packet on this whole
written language, including when some of its graph edges form cycles. -/
theorem normalized_native_is_readable (s : Scheme)
    (native : ∀ b ∈ s.bounds, NativeRowClass b) :
    (OpenOutputTrace.readPacket (normalizeWithOpen s)).isSome = true := by
  apply (OpenOutputTrace.read_packet_iff_native_bounds _).mpr
  intro b used
  have minimal := row_debt_le true (normalizeWithOpen s).bounds b used
  rw [(normalize_with_open_finishes s).1] at minimal
  cases normalize_open_stays_in_class s native b used with
  | native b read => exact read
  | output i r known =>
    exact native_flat_output i r known (by
      simpa only [rowDebt,known,ite_true] using Nat.eq_zero_of_le_zero minimal)

private def openWorkNeeded (s : Scheme) : Bool :=
  decide (debt false s.bounds < debt true s.bounds)

/-- Only unread factored packets go through the already proved signed cut.
The same native scan reads either packet; the cut is an existence-level
projection and is never used to produce the scheme returned to callers. -/
private def nativeAfterFactor (s : Scheme) : Option Bool :=
  let flat := normalizeWithOpen s
  match OpenOutputTrace.decideOpenPacket flat with
  | some b => some b
  | none => OpenOutputTrace.decideOpenPacket (ConstraintLanguage.prepareOutputDecision flat)

private theorem native_after_factor_exact (s : Scheme) (v : Bool)
    (seen : nativeAfterFactor s = some v) : v = true ↔ ∃ t, s.Instance t := by
  let flat := normalizeWithOpen s
  have factor : (∃ t, flat.Instance t) ↔ ∃ t, s.Instance t :=
    exists_congr (normalize_with_open_exact s)
  cases first : OpenOutputTrace.decideOpenPacket flat with
  | some b =>
    exact (OpenOutputTrace.decide_open_packet_exact flat v
      (first.trans (by simpa [nativeAfterFactor,flat,first] using seen))).trans factor
  | none =>
    have picked : OpenOutputTrace.decideOpenPacket (ConstraintLanguage.prepareOutputDecision flat) = some v :=
      by simpa [nativeAfterFactor,flat,first] using seen
    exact (OpenOutputTrace.decide_open_packet_exact _ _ picked).trans
      ((ConstraintLanguage.prepare_output_decision_exact flat).trans factor)

/-- Prefer the existing closed reader. If there is unresolved authored
open output nesting, use the same factoring and the existing native
open graph scan. An unread packet still has no verdict here. -/
def decideCanonical (s : Scheme) : Option Bool :=
  (decideClosed s).orElse (fun _ =>
    let work := exposeOpen s
    if openWorkNeeded work then
      nativeAfterFactor work
    else none)

theorem decide_canonical_exact (s : Scheme) (v : Bool) (seen : decideCanonical s = some v) :
    v = true ↔ ∃ t, s.Instance t := by
  cases closed : decideClosed s with
  | some b =>
    exact decide_closed_exact s v (by simpa [decideCanonical,closed] using seen)
  | none =>
    simp only [decideCanonical,closed,Option.orElse_none] at seen
    split at seen
    · exact (native_after_factor_exact _ _ seen).trans (exists_congr (expose_open_exact s))
    · contradiction

/-- A readable open normalization has a genuine finite answer without
ground trials. No success is asserted for rows the existing reader rejects. -/
theorem open_normal_decides_if_readable (s : Scheme)
    (needed : openWorkNeeded (exposeOpen s) = true)
    (readable : (OpenOutputTrace.readPacket (normalizeWithOpen (exposeOpen s))).isSome = true) :
    ∃ ans, decideCanonical s = some ans := by
  cases prior : decideClosed s with
  | some b => exact ⟨b,by simp [decideCanonical,prior]⟩
  | none =>
    cases found : OpenOutputTrace.readPacket (normalizeWithOpen (exposeOpen s)) with
    | none => simp [found] at readable
    | some rows =>
      exact ⟨OpenOutputTrace.decideEdges rows,by simp [decideCanonical,prior,needed,nativeAfterFactor,OpenOutputTrace.decideOpenPacket,found]⟩

/-- With real open nesting, native readability follows from the written
row language, so an exact answer does not depend on a proposed witness. -/
theorem open_language_decides (s : Scheme)
    (needed : openWorkNeeded (exposeOpen s) = true)
    (wellFormed : ∀ b ∈ (exposeOpen s).bounds, NativeRowClass b) :
    ∃ v, decideCanonical s = some v ∧ (v = true ↔ ∃ t, s.Instance t) := by
  obtain ⟨v,read⟩ := open_normal_decides_if_readable s needed
    (normalized_native_is_readable _ wellFormed)
  exact ⟨v,read,decide_canonical_exact s v read⟩

/-- A syntax-only certificate for the broad named-output grammar. It
does not run the finite model scan or an old trial. -/
def nativeRowInLanguage {n : Nat} (b : Bound (Fin n)) : Bool :=
  OpenOutputTrace.nativeBound b ||
    match b with
    | .accepts (.param _) need => namedPath true need
    | _ => false

theorem native_row_language_iff {n : Nat} (b : Bound (Fin n)) :
    nativeRowInLanguage b = true ↔ NativeRowClass b := by
  constructor
  · intro yes
    rcases Bool.or_eq_true_iff.mp yes with native | path
    · exact .native _ native
    · cases b with
      | subtype => contradiction
      | accepts p d =>
        cases p with
        | param i => exact .output i d path
        | _ => contradiction
  · intro row
    apply Bool.or_eq_true_iff.mpr
    cases row with
    | native b read => exact .inl read
    | output i r yes => exact .inr yes

/-- The symbolic cut is allowed to change the temporary result
family. It emits another written packet, and readability of that packet
is a syntax condition, separate from all model tests. -/
def openLanguageCheck (s : Scheme) : Bool :=
  let ready := exposeOpen s
  openWorkNeeded ready &&
    (ready.bounds.all nativeRowInLanguage ||
     (OpenOutputTrace.readPacket
       (ConstraintLanguage.prepareOutputDecision (normalizeWithOpen ready))).isSome)

private theorem canonical_after_cut_if_readable (s : Scheme)
    (needed : openWorkNeeded (exposeOpen s) = true)
    (ready : (OpenOutputTrace.readPacket
      (ConstraintLanguage.prepareOutputDecision (normalizeWithOpen (exposeOpen s)))).isSome = true) :
    ∃ ans, decideCanonical s = some ans := by
  cases closed : decideClosed s with
  | some b => exact ⟨b,by simp [decideCanonical,closed]⟩
  | none =>
    cases native : OpenOutputTrace.decideOpenPacket (normalizeWithOpen (exposeOpen s)) with
    | some b => exact ⟨b,by simp [decideCanonical,closed,needed,nativeAfterFactor,native]⟩
    | none =>
      cases cut : OpenOutputTrace.readPacket (ConstraintLanguage.prepareOutputDecision
          (normalizeWithOpen (exposeOpen s))) with
      | none => simp [cut] at ready
      | some rows =>
        refine ⟨OpenOutputTrace.decideEdges rows,?_⟩
        simp only [decideCanonical,closed,Option.orElse_none,needed,ite_true,nativeAfterFactor,native]
        simp [OpenOutputTrace.decideOpenPacket,cut]

theorem open_language_check_decides (s : Scheme) (seen : openLanguageCheck s = true) :
    ∃ answer, decideCanonical s = some answer ∧ (answer = true ↔ ∃ t, s.Instance t) := by
  have ⟨nested,rows⟩ := Bool.and_eq_true_iff.mp seen
  rcases Bool.or_eq_true_iff.mp rows with direct | afterCut
  · exact open_language_decides s nested (fun b mem =>
      (native_row_language_iff b).mp (List.all_eq_true.mp direct b mem))
  · obtain ⟨answer,read⟩ := canonical_after_cut_if_readable s nested afterCut
    exact ⟨answer,read,decide_canonical_exact _ _ read⟩

/-- A proof-facing language predicate; the executable does not use a proof or
a term-structure classifier to choose its answer. -/
def Ready (s : Scheme) : Prop :=
  ∀ b ∈ (expose s).bounds, RowClass b

/-- Executable vocabulary audit, not an additional inference procedure. -/
def rowInLanguage {n : Nat} (b : Bound (Fin n)) : Bool :=
  FiniteRecordNetwork.coversJointBound b ||
    match b with
    | .accepts (.param _) r => namedPath false r
    | _ => false

theorem row_in_language_iff {n : Nat} (b : Bound (Fin n)) :
    rowInLanguage b = true ↔ RowClass b := by
  constructor
  · intro seen
    rcases Bool.or_eq_true_iff.mp seen with old | new
    · exact RowClass.old b old
    · cases b with
      | subtype => contradiction
      | accepts source out =>
        cases source with
        | param i => exact RowClass.path i out new
        | _ => contradiction
  · intro inClass
    apply Bool.or_eq_true_iff.mpr
    cases inClass with
    | old b read => exact .inl read
    | path _ _ named => exact .inr named

def readyCheck (s : Scheme) : Bool := (expose s).bounds.all rowInLanguage

theorem ready_check_iff (s : Scheme) : readyCheck s = true ↔ Ready s := by
  simp only [readyCheck,List.all_eq_true,Ready,row_in_language_iff]

theorem ready_has_canonical_route (s : Scheme) (ready : Ready s) :
    (((FiniteRecordNetwork.checkCanonicalOutputs s).isSome ||
        (OutputIntersection.decideCanonical s).isSome) ||
      (decideCanonical s).isSome) = true := by
  have read := canonical_reader_covers_normal_form (expose s) ready
  cases found : select false (expose s).bounds with
  | none =>
    have same : normalize (expose s) = expose s := by rw [normalize,normalizeBy,found]
    rw [same] at read
    by_cases expanded : OutputIntersection.applicable s = true
    · have covers : FiniteRecordNetwork.canonicalOutputGrammar (OutputIntersection.expand s) = true :=
        by simpa [expose,expanded] using read
      have got := FiniteRecordNetwork.canonical_output_grammar_decides _ covers
      simp [OutputIntersection.decideCanonical,expanded,got]
    · have covers : FiniteRecordNetwork.canonicalOutputGrammar s = true :=
        by simpa [expose,expanded] using read
      have got := FiniteRecordNetwork.canonical_output_grammar_decides _ covers
      simp [got]
  | some point =>
    have got := FiniteRecordNetwork.canonical_output_grammar_decides _ read
    simp [decideCanonical,decideClosed,found,got]

end OutputPaths

private def canonicalWithSplit (s : Scheme) : Option Bool :=
  (FiniteRecordNetwork.checkCanonicalOutputs s).orElse (fun _ =>
    (OutputIntersection.decideCanonical s).orElse (fun _ => OutputPaths.decideCanonical s))

private theorem canonical_with_split_exact (s : Scheme) (v : Bool)
    (found : canonicalWithSplit s = some v) : v = true ↔ ∃ t, s.Instance t := by
  cases prior : FiniteRecordNetwork.checkCanonicalOutputs s with
  | none =>
    cases expanded : OutputIntersection.decideCanonical s with
    | none =>
      exact OutputPaths.decide_canonical_exact s v
        (by simpa [canonicalWithSplit,prior,expanded] using found)
    | some b =>
      have eq : b = v := by simpa [canonicalWithSplit,prior,expanded] using found
      subst b
      exact OutputIntersection.decide_canonical_exact s v expanded
  | some b =>
    have eq : b = v := by simpa [canonicalWithSplit,prior] using found
    subst b
    exact ConstraintLanguage.canonical_outputs_exact s v prior

/-- Exact graph routes share the canonical reader, even if old scanning sees
no literal one-step call. The original candidate fallback is used only on
undecided packets and carries its own authored call-edge guard. -/
private def groundedPacketDecision (s : Scheme) : Option Bool :=
  (canonicalWithSplit s).orElse (fun _ => measuredGroundedPacketDecision s)

private theorem grounded_packet_exact (s : Scheme) (answer : Bool)
    (got : groundedPacketDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  cases canonical : canonicalWithSplit s with
  | none =>
    exact measured_grounded_packet_exact s answer
      (by simpa [groundedPacketDecision,canonical] using got)
  | some v =>
    have same : v = answer := by simpa [groundedPacketDecision,canonical] using got
    subst v
    exact canonical_with_split_exact s answer canonical

private theorem grounded_packet_preserves_verdict (s : Scheme) (b : Bool)
    (old : legacyGroundedPacketDecision s = some b) : groundedPacketDecision s = some b := by
  cases canonical : canonicalWithSplit s with
  | none => simpa [groundedPacketDecision,canonical] using measured_grounded_keeps s b old
  | some v =>
    have agree := (canonical_with_split_exact s v canonical).trans
      (legacy_grounded_packet_exact s b old).symm
    have same := Bool.eq_iff_iff.mpr agree
    simp [groundedPacketDecision,canonical,same]

private theorem grounded_packet_decides_covered (s : Scheme)
    (_arc : FiniteRecordNetwork.hasGroundCallArc s = true)
    (all : FiniteRecordNetwork.canonicalOutputGrammar s = true) :
    groundedPacketDecision s = some (FiniteRecordNetwork.groundCallScan s) := by
  simp [groundedPacketDecision,canonicalWithSplit,FiniteRecordNetwork.canonical_output_grammar_decides s all]

#print axioms grounded_packet_preserves_verdict
#print axioms grounded_packet_decides_covered

private def afterGrounding (grounded : Scheme) : Option Bool :=
  (FiniteRecordNetwork.checkFixedOutputs grounded).orElse (fun _ =>
    (oldResidualDecision grounded).orElse (fun _ => groundedPacketDecision grounded))

private theorem after_grounding_exact (s : Scheme) (answer : Bool)
    (got : afterGrounding s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  cases fixed : FiniteRecordNetwork.checkFixedOutputs s with
  | some v =>
    have eq : v = answer := by simpa [afterGrounding,fixed] using got
    subst v
    exact FiniteRecordNetwork.check_fixed_outputs_exact _ _ fixed
  | none =>
    cases h : oldResidualDecision s with
    | none => exact grounded_packet_exact s answer (by simpa [afterGrounding,fixed,h] using got)
    | some v =>
      have equal : v = answer := by simpa [afterGrounding,fixed,h] using got
      subst v
      exact old_residual_exact s answer h

def groundedDecision (s : Scheme) : Option Bool :=
  match GroundedPort.groundAny s with
  | none => groundedPacketDecision s
  | some first => afterGrounding (GroundedPort.groundToQuiescence first)

private theorem grounded_exact (s : Scheme) (answer : Bool)
    (got : groundedDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  unfold groundedDecision at got
  cases initial : GroundedPort.groundAny s with
  | none => exact grounded_packet_exact s answer (by simpa only [initial] using got)
  | some first =>
    exact (after_grounding_exact _ answer (by simpa only [initial] using got)).trans
      ((GroundedPort.grounding_full_exact first).trans (GroundedPort.ground_any_exact s first initial))


private theorem grounded_packet_ready (s : Scheme) (ready : OutputPaths.Ready s) :
    ∃ v, groundedPacketDecision s = some v := by
  have found := OutputPaths.ready_has_canonical_route s ready
  cases raw : FiniteRecordNetwork.checkCanonicalOutputs s with
  | some b => exact ⟨b,by simp [groundedPacketDecision,canonicalWithSplit,raw]⟩
  | none =>
    cases exposed : OutputIntersection.decideCanonical s with
    | some b => exact ⟨b,by simp [groundedPacketDecision,canonicalWithSplit,raw,exposed]⟩
    | none =>
      cases normalized : OutputPaths.decideCanonical s with
      | some b => exact ⟨b,by simp [groundedPacketDecision,canonicalWithSplit,raw,exposed,normalized]⟩
      | none => simp [raw,exposed,normalized] at found

/-- Completeness hypothesis on the packet that the real grounding route uses
after its ordinary, already proved input preparation. -/
def GroundedOutputPathsReady (s : Scheme) : Prop :=
  match GroundedPort.groundAny s with
  | none => OutputPaths.Ready s
  | some first => OutputPaths.Ready (GroundedPort.groundToQuiescence first)

theorem grounded_output_paths_ready (s : Scheme) (ready : GroundedOutputPathsReady s) :
    ∃ v, groundedDecision s = some v := by
  unfold GroundedOutputPathsReady at ready
  cases pre : GroundedPort.groundAny s with
  | none =>
    obtain ⟨v,got⟩ := grounded_packet_ready s (by simpa only [pre] using ready)
    exact ⟨v,by simpa [groundedDecision,pre] using got⟩
  | some first =>
    let g := GroundedPort.groundToQuiescence first
    obtain ⟨v,got⟩ := grounded_packet_ready g (by simpa only [pre,g] using ready)
    change ∃ w, groundedDecision s = some w
    rw [groundedDecision,pre]
    change ∃ w, afterGrounding g = some w
    cases fixed : FiniteRecordNetwork.checkFixedOutputs g with
    | some b => exact ⟨b,by simp [afterGrounding,fixed]⟩
    | none =>
      cases earlier : oldResidualDecision g with
      | some b => exact ⟨b,by simp [afterGrounding,fixed,earlier]⟩
      | none => exact ⟨v,by simp [afterGrounding,fixed,earlier,got]⟩

/-- Keep both earlier exact readers, then prefer the common exact path
normal form before any legacy candidate search. -/
def residualDecision (s : Scheme) : Option Bool :=
  (FiniteRecordNetwork.checkFixedOutputs s).orElse (fun _ =>
    (OpenOutputTrace.decision s).orElse (fun _ =>
      (canonicalWithSplit s).orElse (fun _ =>
        (oldResidualDecision s).orElse (fun _ => groundedDecision s))))

private theorem residual_exact (s : Scheme) (answer : Bool)
    (got : residualDecision s = some answer) : answer = true ↔ ∃ t, s.Instance t := by
  cases fixed : FiniteRecordNetwork.checkFixedOutputs s with
  | some v =>
    have eq : v = answer := by simpa [residualDecision,fixed] using got
    subst v
    exact FiniteRecordNetwork.check_fixed_outputs_exact _ _ fixed
  | none =>
    cases openCall : OpenOutputTrace.decision s with
    | some v =>
      have eq : v = answer := by simpa [residualDecision,fixed,openCall] using got
      subst v
      exact OpenOutputTrace.decision_exact _ _ openCall
    | none =>
      cases common : canonicalWithSplit s with
      | some v =>
        have eq : v = answer := by simpa [residualDecision,fixed,openCall,common] using got
        subst v
        exact canonical_with_split_exact s answer common
      | none =>
        cases h : oldResidualDecision s with
        | none =>
          exact grounded_exact s answer (by simpa [residualDecision,fixed,openCall,common,h] using got)
        | some v =>
          have equal : v = answer := by simpa [residualDecision,fixed,openCall,common,h] using got
          subst v
          exact old_residual_exact s answer h

theorem residual_from_grounded (s : Scheme) (v : Bool)
    (hit : groundedDecision s = some v) : residualDecision s = some v := by
  have trueIff := grounded_exact s v hit
  cases checked : residualDecision s with
  | none =>
    cases direct : FiniteRecordNetwork.checkFixedOutputs s with
    | some w => simp [residualDecision,direct] at checked
    | none =>
      cases openCall : OpenOutputTrace.decision s with
      | some w => simp [residualDecision,direct,openCall] at checked
      | none =>
        cases common : canonicalWithSplit s with
        | some w => simp [residualDecision,direct,openCall,common] at checked
        | none =>
          cases earlier : oldResidualDecision s with
          | some w => simp [residualDecision,direct,openCall,common,earlier] at checked
          | none => simp [residualDecision,direct,openCall,common,earlier,hit] at checked
  | some w =>
    have agrees := (residual_exact s w checked).trans trueIff.symm
    have eq : w = v := by cases v <;> cases w <;> simp_all
    rw [eq]

/-- An already readable residual keeps its exact verdict through the public
selection order. If the earlier two readers abstain, no older candidate is
consulted on this language. -/
theorem residual_ready_uses_exact_branch (s : Scheme) (ready : OutputPaths.Ready s)
    (fixed : FiniteRecordNetwork.checkFixedOutputs s = none)
    (openc : OpenOutputTrace.decision s = none) :
    ∃ v, canonicalWithSplit s = some v ∧ residualDecision s = some v := by
  have found := OutputPaths.ready_has_canonical_route s ready
  have existsRoute : ∃ v, canonicalWithSplit s = some v := by
    cases raw : FiniteRecordNetwork.checkCanonicalOutputs s with
    | some v => exact ⟨v,by simp [canonicalWithSplit,raw]⟩
    | none =>
      cases split : OutputIntersection.decideCanonical s with
      | some v => exact ⟨v,by simp [canonicalWithSplit,raw,split]⟩
      | none =>
        cases path : OutputPaths.decideCanonical s with
        | some v => exact ⟨v,by simp [canonicalWithSplit,raw,split,path]⟩
        | none => simp [raw,split,path] at found
  obtain ⟨v,known⟩ := existsRoute
  exact ⟨v,known,by simp [residualDecision,fixed,openc,known]⟩

private def jointOutputGrammar (s : Scheme) : Bool :=
  FiniteRecordNetwork.hasGroundCallArc s && FiniteRecordNetwork.canonicalOutputGrammar s

private theorem joint_output_packet_passes (s : Scheme)
    (belongs : jointOutputGrammar s = true) (model : ∃ t, s.Instance t) :
    groundedPacketDecision s = some true := by
  obtain ⟨arc,all⟩ := Bool.and_eq_true_iff.mp belongs
  have got := FiniteRecordNetwork.canonical_output_grammar_decides s all
  rw [grounded_packet_decides_covered _ arc all,
    (ConstraintLanguage.canonical_outputs_exact _ _ got).mpr model]

private theorem grounded_after_passes (s : Scheme)
    (later : groundedPacketDecision s = some true) :
    afterGrounding s = some true := by
  have model : ∃ t, s.Instance t := (grounded_packet_exact _ _ later).mp rfl
  cases fixed : FiniteRecordNetwork.checkFixedOutputs s with
  | some v =>
    have h := (FiniteRecordNetwork.check_fixed_outputs_exact s v fixed).mpr model
    simp [afterGrounding,fixed,h]
  | none =>
    cases legacy : oldResidualDecision s with
    | some v =>
      have h := (old_residual_exact s v legacy).mpr model
      simp [afterGrounding,fixed,legacy,h]
    | none => simp [afterGrounding,fixed,legacy,later]

/-- Classify readable residuals without running a satisfiability test.
Closed field/call packets now join the exact grammar whether they used
an already closed input or that input was exposed by grounding. -/
private def previousExactOutputGrammar (s : Scheme) : Bool :=
  if FiniteRecordNetwork.fixedOutputGrammar s then true
  else if OpenOutputTrace.recognized s then true
  else match GroundedPort.groundAny s with
    | none => jointOutputGrammar s
    | some first =>
      let residual := GroundedPort.groundToQuiescence first
      FiniteRecordNetwork.fixedOutputGrammar residual || jointOutputGrammar residual

private theorem previous_exact_output_residual_complete (s : Scheme) (belongs : previousExactOutputGrammar s = true)
    (model : ∃ t, s.Instance t) : residualDecision s = some true := by
  by_cases direct : FiniteRecordNetwork.fixedOutputGrammar s = true
  · simp only [residualDecision,FiniteRecordNetwork.fixed_output_passes_of_model s direct model,Option.orElse_some]
  · by_cases openCall : OpenOutputTrace.recognized s = true
    · have accepted := OpenOutputTrace.recognized_model_accepted s openCall model
      cases earlier : FiniteRecordNetwork.checkFixedOutputs s with
      | none => simp only [residualDecision,earlier,accepted,Option.orElse_none,Option.orElse_some]
      | some v =>
        have eq := (FiniteRecordNetwork.check_fixed_outputs_exact _ _ earlier).mpr model
        subst v
        simp only [residualDecision,earlier,Option.orElse_some]
    · cases h : GroundedPort.groundAny s with
      | none =>
        have ready : jointOutputGrammar s = true := by
          simpa [previousExactOutputGrammar,direct,openCall,h] using belongs
        exact residual_from_grounded s true (by
          simpa only [groundedDecision,h] using joint_output_packet_passes s ready model)
      | some first =>
        let rewritten := GroundedPort.groundToQuiescence first
        have grammar : (FiniteRecordNetwork.fixedOutputGrammar rewritten || jointOutputGrammar rewritten) = true := by
          simpa [previousExactOutputGrammar,direct,openCall,h,rewritten] using belongs
        have existsModel : ∃ t, rewritten.Instance t :=
          ((GroundedPort.grounding_full_exact first).trans (GroundedPort.ground_any_exact s first h)).mpr model
        apply residual_from_grounded
        have turned : afterGrounding rewritten = some true := by
          rcases Bool.or_eq_true_iff.mp grammar with old | joint
          · have passes := FiniteRecordNetwork.fixed_output_passes_of_model rewritten old existsModel
            simp only [afterGrounding,passes,Option.orElse_some]
          · exact grounded_after_passes _ (joint_output_packet_passes _ joint existsModel)
        simpa [groundedDecision,h,rewritten] using turned

/-- The proof-facing classifier now includes open input spines, while
the native scan and its actual soundness theorem remain the same. -/
def exactOutputGrammar (s : Scheme) : Bool :=
  previousExactOutputGrammar s || OutputPaths.openLanguageCheck s

theorem exact_output_residual_complete (s : Scheme) (belongs : exactOutputGrammar s = true)
    (model : ∃ t, s.Instance t) : residualDecision s = some true := by
  rcases Bool.or_eq_true_iff.mp belongs with prior | openRows
  · exact previous_exact_output_residual_complete s prior model
  · obtain ⟨v,read,correct⟩ := OutputPaths.open_language_check_decides s openRows
    have yes : v = true := correct.mpr model
    subst v
    cases fixed : FiniteRecordNetwork.checkFixedOutputs s with
    | some first =>
      have same := (FiniteRecordNetwork.check_fixed_outputs_exact s first fixed).mpr model
      subst first
      simp only [residualDecision,fixed,Option.orElse_some]
    | none =>
      cases openCall : OpenOutputTrace.decision s with
      | some first =>
        have same := (OpenOutputTrace.decision_exact s first openCall).mpr model
        subst first
        simp only [residualDecision,fixed,openCall,Option.orElse_none,Option.orElse_some]
      | none =>
        have canonical : canonicalWithSplit s = some true := by
          cases original : FiniteRecordNetwork.checkCanonicalOutputs s with
          | some first =>
            have same := (ConstraintLanguage.canonical_outputs_exact s first original).mpr model
            subst first
            simp only [canonicalWithSplit,original,Option.orElse_some]
          | none =>
            cases split : OutputIntersection.decideCanonical s with
            | some first =>
              have same := (OutputIntersection.decide_canonical_exact s first split).mpr model
              subst first
              simp only [canonicalWithSplit,original,split,Option.orElse_none,Option.orElse_some]
            | none =>
              simp only [canonicalWithSplit,original,split,read,Option.orElse_none]
        simp only [residualDecision,fixed,openCall,canonical,Option.orElse_none,Option.orElse_some]

/-- Keep every definite answer from the direct reader or the normal form.
If the normal form abstains, the original rows still carry a local exact
composition: preprocessing may have erased a closed call whose independent
component was already solved, leaving the residual route without a guard. -/
def decision (s : Scheme) : Option Bool :=
  match FiniteRecordNetwork.check s with
  | some answer => some answer
  | none =>
    match working s with
    | none => some false
    | some residual => (residualDecision residual).orElse (fun _ => measuredGroundedPacketDecision s)

/-- Once the actual preprocessing has finished, a certified result
can be lifted without replaying a direct solver inside the proof. -/
theorem decision_from_working (s residual : Scheme) (v : Bool)
    (seen : working s = some residual) (certified : residualDecision residual = some v) :
    decision s = some v := by
  cases direct : FiniteRecordNetwork.check s with
  | none => simp only [decision,direct,seen,certified,Option.orElse_some]
  | some first =>
    have agree : first = true ↔ v = true := by
      have equivalence : (∃ t, residual.Instance t) ↔ ∃ t, s.Instance t := by
        simpa only [seen,someModel] using working_exact s
      exact (FiniteRecordNetwork.check_exact s first direct).trans
        (equivalence.symm.trans (residual_exact residual v certified).symm)
    have eq : first = v := by cases first <;> cases v <;> simp_all
    simp only [decision,direct,eq]

/-- With a finite model, exact preprocessing cannot make the packet
disappear. A syntactic output grammar on its residual therefore
suffices for a real positive decision, with no witness predicate in the
grammar hypothesis. -/
theorem output_grammar_accepts (s : Scheme)
    (grammar : ∀ r, working s = some r → exactOutputGrammar r = true)
    (model : ∃ t, s.Instance t) : decision s = some true := by
  have survived := (working_exact s).mpr model
  cases ready : working s with
  | none => simp only [ready,someModel] at survived
  | some r =>
    apply decision_from_working s r true ready
    exact exact_output_residual_complete r (grammar r ready)
      (by simpa only [ready,someModel] using survived)

#print axioms output_grammar_accepts

/-- The prepared residual has a definitive exact graph answer on the
named-output language, independently of candidate successes. This does not assume that
the full surface generator always produces that language. -/
theorem output_paths_accepts (s : Scheme)
    (covered : ∀ r, working s = some r → GroundedOutputPathsReady r)
    (model : ∃ t, s.Instance t) : decision s = some true := by
  have survived := (working_exact s).mpr model
  cases state : working s with
  | none => simp only [state,someModel] at survived
  | some r =>
    have modelOf : ∃ t, r.Instance t := by simpa only [state,someModel] using survived
    obtain ⟨v,got⟩ := grounded_output_paths_ready r (covered r state)
    have yes := (grounded_exact r v got).mpr modelOf
    subst v
    exact decision_from_working s r true state (residual_from_grounded r true got)

def supported (s : Scheme) : Bool := (decision s).isSome

theorem supported_is_decided (s : Scheme) : (decision s).isSome = supported s := rfl

theorem yes_has_model (s : Scheme) (hit : decision s = some true) : ∃ t, s.Instance t := by
  cases direct : FiniteRecordNetwork.check s with
  | some v =>
    have right : v = true := by simpa [decision,direct] using hit
    exact (FiniteRecordNetwork.check_exact s v direct).mp right
  | none =>
    cases shape : working s with
    | none => simp [decision,direct,shape] at hit
    | some residual =>
      cases normalized : residualDecision residual with
      | none =>
        exact (measured_grounded_packet_exact s true (by
          simpa only [decision,direct,shape,normalized,Option.orElse_none] using hit)).mp rfl
      | some answer =>
        have equal : answer = true := by simpa [decision,direct,shape,normalized] using hit
        apply (working_exact s).mp
        rw [shape]
        exact (residual_exact residual answer normalized).mp equal

theorem no_has_no_model (s : Scheme) (hit : decision s = some false) : ¬ ∃ t, s.Instance t := by
  intro model
  cases direct : FiniteRecordNetwork.check s with
  | some v =>
    have h : v = false := by simpa [decision,direct] using hit
    exact Bool.false_ne_true (h ▸ (FiniteRecordNetwork.check_exact s v direct).mpr model)
  | none =>
    have valid := (working_exact s).mpr model
    cases shape : working s with
    | none => rw [shape] at valid; exact valid
    | some residual =>
      cases normalized : residualDecision residual with
      | none =>
        have failed : measuredGroundedPacketDecision s = some false := by
          simpa only [decision,direct,shape,normalized,Option.orElse_none] using hit
        exact Bool.false_ne_true ((measured_grounded_packet_exact s false failed).mpr model)
      | some answer =>
        have equal : answer = false := by simpa [decision,direct,shape,normalized] using hit
        rw [shape] at valid
        exact Bool.false_ne_true (equal ▸ (residual_exact residual answer normalized).mpr valid)

theorem positive_complete (s : Scheme) (ready : supported s = true)
    (real : ∃ t, s.Instance t) : decision s = some true := by
  cases h : decision s with
  | none => simpa [h,ready] using supported_is_decided s
  | some answer =>
    cases answer
    · exact False.elim (no_has_no_model s h real)
    · rfl

#print axioms static_exact
#print axioms view_exact
#print axioms saturate_exact
#print axioms settle_exact
#print axioms finish_record_bridge_exact
#print axioms working_exact
#print axioms yes_has_model
#print axioms no_has_no_model

end Yulang.Goal.GraphNormalize
