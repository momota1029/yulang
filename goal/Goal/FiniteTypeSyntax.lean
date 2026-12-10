import Goal.FiniteNames
import Goal.ArrowOrderExact
import Goal.Apply
import Goal.DemandContainment
import Goal.ExactRecord
import Goal.SharedFields
import Goal.GraphDemandStructure
import Goal.GraphStructural
import Goal.CloseWrittenType
import Goal.PolarView
import Goal.FiniteGraphPacket
import Goal.ProjectionGraph

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.FiniteTypeSyntax

open TypeRelabel GroundCheck

def cross {α β γ : Type} (f : α → β → γ) (l : List α) (r : List β) : List γ :=
  l.flatMap fun x => r.map (f x)

theorem cross_mem {α β γ : Type} (f : α → β → γ)
    {xs : List α} {ys : List β} {x : α} {y : β} (sx : x ∈ xs) (sy : y ∈ ys) :
    f x y ∈ cross f xs ys :=
  List.mem_flatMap.mpr ⟨x,sx,List.mem_map.mpr ⟨y,sy,rfl⟩⟩

def atoms (K : Nat) (p : Polarity) : List (Ty Empty p) :=
  [.any,.never,.int,.bool,.unit] ++ (List.range K).map Ty.nominal

mutual
  /-- Enumerate finite pure syntax by exact node count. All recursive
  branches split the remaining node budget, including record spines. -/
  def types (K : Nat) : (size : Nat) → (p : Polarity) → List (Ty Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then atoms K p else []) ++
      (rows K n p).map Ty.record ++
      (List.finRange (n+1)).flatMap (fun i =>
        cross Ty.arrow (types K i.val p.flip) (types K (n-i.val) p)) ++
      match p with
      | .producer => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.union (types K i.val .producer) (types K (n-i.val) .producer)
      | .demand => (List.finRange (n+1)).flatMap fun i =>
          cross Ty.inter (types K i.val .demand) (types K (n-i.val) .demand)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)

  def rows (K : Nat) : (size : Nat) → (p : Polarity) → List (RecordTy Empty p)
    | 0,_ => []
    | n+1,p =>
      (if n=0 then [.nil] else []) ++
      (List.range K).flatMap fun label =>
        (List.finRange (n+1)).flatMap fun i =>
          cross (RecordTy.cons label) (types K i.val p) (rows K (n-i.val) p)
  termination_by size _ => size
  decreasing_by all_goals first | omega | (have h := i.isLt; omega)
end

private theorem member_atom (K : Nat) {p : Polarity} {t : Ty Empty p}
    (h : t ∈ atoms K p) : t ∈ types K 1 p := by
  rw [types.eq_def]
  apply List.mem_append_left
  apply List.mem_append_left
  apply List.mem_append_left
  simpa using h

private theorem member_pair {α β γ : Type} {l : Nat → List α} {r : Nat → List β}
    (f : α → β → γ) (i j : Nat) {x : α} {y : β} (sx : x ∈ l i) (sy : y ∈ r j) :
    f x y ∈ (List.finRange (i+j+1)).flatMap (fun k => cross f (l k.val) (r (i+j-k.val))) := by
  refine List.mem_flatMap.mpr ⟨⟨i,by omega⟩,by simp,?_⟩
  have same : i+j-i=j := by omega
  change f x y ∈ cross f (l i) (r (i+j-i))
  rw [same]
  exact cross_mem f sx sy

private def Fits (K : Nat) (used : List Nat) : Prop := ∀ k ∈ used, k<K

private theorem Fits.left {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K xs :=
  fun k used => h k (List.mem_append_left _ used)

private theorem Fits.right {K : Nat} {xs ys : List Nat} (h : Fits K (xs++ys)) : Fits K ys :=
  fun k used => h k (List.mem_append_right _ used)

/-- Every ground type over the fixed finite alphabet is generated at its
exact node count, in either polarity. No assignment shape is assumed. -/
theorem syntax_complete (K : Nat) {p : Polarity} (t : Ty Empty p) :
    Fits K (names t) → t ∈ types K (nodeCount t) p := by
  apply Ty.rec
    (motive_1 := fun p t => Fits K (names t) → t ∈ types K (nodeCount t) p)
    (motive_2 := fun p fs => Fits K (rowNames fs) → fs ∈ rows K (fieldCount fs) p) (t := t)
  case param => intro _ x; exact nomatch x
  case int | bool | unit | never | any =>
    intro p _
    apply member_atom
    simp [atoms]
  case nominal =>
    intro q f bound
    have inside := bound f List.mem_cons_self
    apply member_atom
    exact List.mem_append_right _ (List.mem_map.mpr ⟨f,List.mem_range.mpr inside,rfl⟩)
  case arrow =>
    intro q a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.arrow a b ∈ types K (1+nodeCount a+nodeCount b) q
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    apply List.mem_append_left
    exact List.mem_append_right _ (member_pair (l := fun i => types K i q.flip) (r := fun i => types K i q)
      Ty.arrow (nodeCount a) (nodeCount b) lh rh)
  case union =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.union a b ∈ types K (1+nodeCount a+nodeCount b) .producer
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .producer) (r := fun i => types K i .producer)
      Ty.union (nodeCount a) (nodeCount b) lh rh)
  case inter =>
    intro a b left right fits
    have lh := left fits.left
    have rh := right fits.right
    change Ty.inter a b ∈ types K (1+nodeCount a+nodeCount b) .demand
    rw [show 1+nodeCount a+nodeCount b = (nodeCount a+nodeCount b)+1 by omega,types.eq_def]
    exact List.mem_append_right _ (member_pair (l := fun i => types K i .demand) (r := fun i => types K i .demand)
      Ty.inter (nodeCount a) (nodeCount b) lh rh)
  case record =>
    intro q fs ih fits
    have picked := ih fits
    change Ty.record fs ∈ types K (1+fieldCount fs) q
    rw [Nat.add_comm 1,types.eq_def]
    apply List.mem_append_left
    apply List.mem_append_left
    exact List.mem_append_right _ (List.mem_map.mpr ⟨fs,picked,rfl⟩)
  case nil =>
    intro q _
    change RecordTy.nil ∈ rows K 1 q
    rw [rows]
    exact List.mem_append_left _ (by simp)
  case cons =>
    intro q label t rest val tail fits
    have labelFit := fits label List.mem_cons_self
    have pairs : Fits K (names t++rowNames rest) :=
      fun k h => fits k (List.mem_cons_of_mem _ h)
    have lh := val pairs.left
    have rh := tail pairs.right
    change RecordTy.cons label t rest ∈ rows K (1+nodeCount t+fieldCount rest) q
    rw [show 1+nodeCount t+fieldCount rest = (nodeCount t+fieldCount rest)+1 by omega,rows]
    exact List.mem_append_right _ (List.mem_flatMap.mpr
      ⟨label,List.mem_range.mpr labelFit,member_pair (l := fun i => types K i q) (r := fun i => rows K i q)
        (RecordTy.cons label) (nodeCount t) (fieldCount rest) lh rh⟩)

def boundedTypes (K cap : Nat) (p : Polarity) : List (Ty Empty p) :=
  ((List.range (cap+1)).flatMap (fun size => types K size p)).filter
    fun t => decide (nodeCount t ≤ cap) && (names t).all (fun k => decide (k<K))

theorem bounded_types_exact (K cap : Nat) {p : Polarity} (t : Ty Empty p) :
    t ∈ boundedTypes K cap p ↔ nodeCount t ≤ cap ∧ ∀ k ∈ names t, k<K := by
  unfold boundedTypes
  rw [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · intro h
    exact ⟨h.2.1,fun k hk => of_decide_eq_true (h.2.2 k hk)⟩
  · rintro ⟨small,valid⟩
    exact ⟨List.mem_flatMap.mpr ⟨nodeCount t,List.mem_range.mpr (by omega),syntax_complete K t valid⟩,
      small,fun k hk => decide_eq_true (valid k hk)⟩

#print axioms syntax_complete
#print axioms bounded_types_exact
namespace ClosedPaired

open ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation

private def rootProbes (labels : List Nat) : List Probe :=
  [.trivial,.int,.bool,.unit,.records] ++ labels.map Probe.nominal

private def enumerate (labels : List Nat) (actuals : List MonoTy) : Nat → List Probe
  | 0 => rootProbes labels
  | n+1 =>
    let children := enumerate labels actuals n
    rootProbes labels ++
      labels.flatMap (fun l => children.map (Probe.field l)) ++
      actuals.flatMap (fun a => children.map (Probe.call a))

private def onMenu (labels : List Nat) (actuals : List MonoTy) : Nat → Probe → Prop
  | _,.nominal n => n ∈ labels
  | 0,.field _ _ | 0,.call _ _ => False
  | n+1,.field l p => l ∈ labels ∧ onMenu labels actuals n p
  | n+1,.call a p => a ∈ actuals ∧ onMenu labels actuals n p
  | _,_=> True

private theorem enumerate_exact (labels : List Nat) (actuals : List MonoTy) (n : Nat) (q : Probe) :
    q ∈ enumerate labels actuals n ↔ onMenu labels actuals n q := by
  induction n generalizing q with
  | zero => cases q <;> simp [enumerate,rootProbes,onMenu]
  | succ n ih =>
    cases q
    all_goals simp only [enumerate,onMenu,List.mem_append,List.mem_flatMap,List.mem_map]
    all_goals simp [rootProbes,ih]

def boundedProbes (names nodes depth : Nat) : List Probe :=
  enumerate (List.range names) (boundedTypes names nodes .producer) depth

theorem bounded_probes_exact (names nodes depth : Nat) (q : Probe) :
    q ∈ boundedProbes names nodes depth ↔
    observationSpine q≤depth ∧
      (∀ a ∈ probeActuals q, GroundCheck.nodeCount a≤nodes) ∧
      (∀ l ∈ wholeProbeNames q, l<names) := by
  rw [boundedProbes,enumerate_exact]
  induction depth generalizing q with
  | zero => cases q <;> simp [onMenu,observationSpine,wholeProbeNames,probeActuals]
  | succ n ih =>
    cases q with
    | field l p =>
      simp only [onMenu,ih,List.mem_range,wholeProbeNames,List.forall_mem_cons,
        probeActuals,observationSpine]
      constructor
      · rintro ⟨lBound,s,actual,allNames⟩
        exact ⟨by omega,actual,lBound,allNames⟩
      · rintro ⟨s,actual,lBound,allNames⟩
        exact ⟨lBound,by omega,actual,allNames⟩
    | call a p =>
      rw [onMenu,ih,bounded_types_exact]
      simp only [wholeProbeNames,List.forall_mem_append,probeActuals,List.forall_mem_cons,observationSpine]
      constructor
      · rintro ⟨⟨sizeA,namesA⟩,sizeQ,actualQ,namesQ⟩
        exact ⟨by omega,⟨sizeA,actualQ⟩,namesA,namesQ⟩
      · rintro ⟨sizeQ,⟨sizeA,actualQ⟩,namesA,namesQ⟩
        exact ⟨⟨sizeA,namesA⟩,by omega,actualQ,namesQ⟩
    | _ => simp [onMenu,observationSpine,wholeProbeNames,probeActuals]

#print axioms boundedProbes
#print axioms bounded_probes_exact
private def eraseArgs (q : Probe) : Probe :=
  replaceActuals (fun _ => .never) q

private theorem eraseArgs_onMenu (names depth : Nat) (q : Probe)
    (steps : observationSpine q ≤ depth) (nameOK : ∀ l ∈ wholeProbeNames q, l < names) :
    onMenu (List.range names) [.never] depth (eraseArgs q) := by
  induction depth generalizing q with
  | zero =>
    cases q <;> simp_all [eraseArgs,replaceActuals,onMenu,observationSpine,wholeProbeNames]
  | succ n ih =>
    cases q with
    | field l child =>
      have tail : observationSpine child ≤ n := by simp [observationSpine] at steps; omega
      have root : l < names := nameOK _ List.mem_cons_self
      exact ⟨List.mem_range.mpr root,ih child tail (fun i h => nameOK i (List.mem_cons_of_mem _ h))⟩
    | call _ child =>
      have tail : observationSpine child ≤ n := by simp [observationSpine] at steps; omega
      exact ⟨List.mem_cons_self,ih child tail (fun i h => nameOK i (List.mem_append_right _ h))⟩
    | _ => simp_all [eraseArgs,replaceActuals,onMenu,wholeProbeNames]

private theorem gateFree_probes_exact (d : Demand) (p : MonoTy) (k names nodes depth : Nat)
    (room : 1 ≤ nodes) (freeD : argumentFree d = true) (freeP : argumentFree p = true) :
    (enumerate (List.range names) [.never] depth).all (checkProbePair d p k) = true ↔
      (boundedProbes names nodes depth).all (checkProbePair d p k) = true := by
  have allowed : (.never : MonoTy) ∈ boundedTypes names nodes .producer :=
    (bounded_types_exact _ _ _).mpr ⟨room,by simp [TypeRelabel.names]⟩
  have subset : ∀ q ∈ enumerate (List.range names) [.never] depth, q ∈ boundedProbes names nodes depth := by
    intro q h
    rw [enumerate_exact] at h
    rw [boundedProbes,enumerate_exact]
    induction depth generalizing q with
    | zero => cases q <;> exact h
    | succ n ih =>
      cases q with
      | call a child =>
        obtain ⟨here,tail⟩ := h
        simp only [List.mem_singleton] at here
        subst a
        exact ⟨allowed,ih child tail⟩
      | field l child => exact ⟨h.1,ih child h.2⟩
      | _ => exact h
  rw [List.all_eq_true,List.all_eq_true]
  constructor
  · intro all q present
    obtain ⟨steps,_,nameOK⟩ := (bounded_probes_exact names nodes depth q).mp present
    have small : eraseArgs q ∈ enumerate (List.range names) [.never] depth :=
      (enumerate_exact ..).mpr (eraseArgs_onMenu _ _ _ steps nameOK)
    have exactSmall := (check_probe_pair_exact _ _ _ _).mp (all _ small)
    apply (check_probe_pair_exact _ _ _ _).mpr
    intro c value
    exact (ignored_actuals c k d freeD _ q).mp
      (exactSmall c ((ignored_actuals c k p freeP _ q).mpr value))
  · exact fun all q present => all q (subset q present)

private def checkAt (d : Demand) (p : MonoTy) (names nodes horizon k : Nat) : Bool :=
  let menu :=
    if argumentFree d && argumentFree p && decide (1 ≤ nodes) then
      enumerate (List.range names) [.never] horizon
    else boundedProbes names nodes horizon
  menu.all (checkProbePair d p k)

private theorem checkAt_exact (d : Demand) (p : MonoTy) (names nodes horizon k : Nat) :
    checkAt d p names nodes horizon k = true ↔
      (boundedProbes names nodes horizon).all (checkProbePair d p k) = true := by
  by_cases canErase : (argumentFree d && argumentFree p && decide (1 ≤ nodes)) = true
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at canErase
    obtain ⟨⟨hd,hp⟩,count⟩ := canErase
    simpa only [checkAt,hd,hp,decide_eq_true count,Bool.and_self,ite_true] using
      gateFree_probes_exact d p k names nodes horizon count hd hp
  · rw [checkAt,ite_eq_right canErase]

/-- Exact finite reference decision; the executable representation is
independent of the argument about finite inference assignments. -/
def check (d : Demand) (p : MonoTy) : Bool :=
  let r := coherencePacking d p
  let wanted := TypeRelabel.relabelTy r d
  let value := TypeRelabel.relabelTy r p
  let horizon := referenceHorizon d p
  (List.range (horizon + 2)).all fun k =>
    checkAt wanted value (referenceNamesBound d p) (referenceArgumentBound d p) horizon k

theorem check_exact (d : Demand) (p : MonoTy) :
    check d p = true ↔ ∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d := by
  rw [closed_paired_coherence_reference]
  simp only [check,List.all_eq_true,List.mem_range,checkAt_exact]
  constructor
  · intro every k depth q spine used names
    exact every k (by omega) q ((bounded_probes_exact _ _ _ _).mpr ⟨spine,used,names⟩)
  · intro test k depth q onMenu
    exact test k (by omega) q ((bounded_probes_exact _ _ _ _).mp onMenu).1
      ((bounded_probes_exact _ _ _ _).mp onMenu).2.1
      ((bounded_probes_exact _ _ _ _).mp onMenu).2.2

#print axioms check
#print axioms check_exact

end ClosedPaired

end Yulang.Goal.FiniteTypeSyntax

namespace Yulang.Goal.ConstraintLanguage

/-- Atomic probes share their syntax across both signed views. -/
def headProbe : Head → Probe
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal k => .nominal k

def headType (p : Polarity) : Head → Ty Empty p
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal k => .nominal k

theorem atom_probe_exact (c : CastTable) (k : Nat) (p : Polarity) (x y : Head) :
    Probe.holdsAt c k (headType p x) (headProbe y) ↔ x = y ∨ c x y := by
  cases k <;> cases x <;> cases y <;> simp [Probe.holdsAt,Probe.step,headType,headProbe]

private theorem demand_atom_basis (c : CastTable) (k : Nat) (x h : Head) :
    Probe.holdsAt c k (headType .demand x) (headProbe h) ↔
    ∃ base, Probe.holdsAt CastTable.empty k (headType .demand x) (headProbe base) ∧
      (base = h ∨ c base h) := by
  rw [atom_probe_exact]
  constructor
  · intro e
    exact ⟨x,(atom_probe_exact _ _ _ _ _).mpr (.inl rfl),e⟩
  · rintro ⟨base,got,allows⟩
    have same := ((atom_probe_exact _ _ _ _ _).mp got).resolve_right (fun impossible => impossible)
    subst base
    exact allows

/-- Exact atomic footprint of every finite demand, regardless of how
deeply it contains records, arrows or intersections. A cast can move a
single supported source head; it cannot manufacture a common empty-table
head for a producer union. -/
theorem demand_atomic_basis (c : CastTable) (k : Nat) (d : Demand) (h : Head) :
    Probe.holdsAt c k d (headProbe h) ↔
      ∃ base, Probe.holdsAt CastTable.empty k d (headProbe base) ∧ (base = h ∨ c base h) := by
  cases d with
  | param i => exact nomatch i
  | int => exact demand_atom_basis c k .int h
  | bool => exact demand_atom_basis c k .bool h
  | unit => exact demand_atom_basis c k .unit h
  | nominal family => exact demand_atom_basis c k (.nominal family) h
  | never =>
    exact ⟨fun _ => ⟨h,FunctionOrder.neverProbe _ _ _,.inl rfl⟩,
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | inter l r =>
    rw [Order.demand_inter_probes,demand_atomic_basis c k l h,demand_atomic_basis c k r h]
    constructor
    · rintro (⟨base,has,rel⟩ | ⟨base,has,rel⟩)
      · exact ⟨base,(Order.demand_inter_probes _ _ _ _ _).mpr (.inl has),rel⟩
      · exact ⟨base,(Order.demand_inter_probes _ _ _ _ _).mpr (.inr has),rel⟩
    · rintro ⟨base,both,rel⟩
      rcases (Order.demand_inter_probes _ _ _ _ _).mp both with inLeft | inRight
      · exact .inl ⟨base,inLeft,rel⟩
      · exact .inr ⟨base,inRight,rel⟩
  | _ =>
    constructor
    · intro falseProbe
      cases k <;> cases h <;> cases falseProbe
    · rintro ⟨base,absurdProbe,_⟩
      cases k <;> cases base <;> cases absurdProbe
termination_by sizeOf d

/-- Combining empty-table acceptance with all-cast coherence preserves
a witnessed originating head, even though it need not preserve the
target head in the empty table. -/
theorem coherent_atomic_lift {source available : MonoTy} {requirement : Demand}
    (given : Accepts CastTable.empty source requirement)
    (cohere : ∀ c k probe, Probe.holdsAt c k available probe → Probe.holdsAt c k requirement probe)
    (c : CastTable) (k : Nat) (head : Head) (shown : Probe.holdsAt c k available (headProbe head)) :
    ∃ origin, Probe.holdsAt CastTable.empty k source (headProbe origin) ∧ (origin = head ∨ c origin head) := by
  obtain ⟨origin,atom,related⟩ := (demand_atomic_basis c k requirement head).mp (cohere c k _ shown)
  exact ⟨origin,given k _ atom,related⟩

deriving instance DecidableEq for Head

/-- Producer unions require every written head. An empty list imposes no
condition; none means that one branch gives no atomic observation at all. -/
def producerHeads {p : Polarity} (t : Ty Empty p) : Option (List Head) :=
  match t with
  | .param n => nomatch n
  | .int => some [.int]
  | .bool => some [.bool]
  | .unit => some [.unit]
  | .nominal f => some [.nominal f]
  | .never => some []
  | .union l r => do
    let x ← producerHeads l
    let y ← producerHeads r
    some (x++y)
  | _ => none
termination_by structural t

theorem producer_heads_exact (c : CastTable) (k : Nat) (t : MonoTy) (head : Head) :
    Probe.holdsAt c k t (headProbe head) ↔ ∃ hints, producerHeads t = some hints ∧
      ∀ a ∈ hints, a = head ∨ c a head := by
  cases t with
  | param x => exact nomatch x
  | int =>
    simpa [producerHeads,headType] using (atom_probe_exact c k .producer .int head)
  | bool =>
    simpa [producerHeads,headType] using (atom_probe_exact c k .producer .bool head)
  | unit =>
    simpa [producerHeads,headType] using (atom_probe_exact c k .producer .unit head)
  | nominal f =>
    simpa [producerHeads,headType] using (atom_probe_exact c k .producer (.nominal f) head)
  | never =>
    exact ⟨fun _ => ⟨[],rfl,fun _ bad => False.elim (List.not_mem_nil bad)⟩,
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | union l r =>
    rw [DemandContainment.union_probe,producer_heads_exact c k l head,producer_heads_exact c k r head]
    constructor
    · rintro ⟨⟨ls,atL,hl⟩,⟨rs,atR,hr⟩⟩
      exact ⟨ls++rs,by simp [producerHeads,atL,atR],
        fun h used => (List.mem_append.mp used).elim (hl h) (hr h)⟩
    · rintro ⟨both,found,rules⟩
      cases p : producerHeads l <;> cases q : producerHeads r <;> simp [producerHeads,p,q] at found
      subst both
      exact ⟨⟨_,rfl,fun h used => rules h (List.mem_append_left _ used)⟩,
        ⟨_,rfl,fun h used => rules h (List.mem_append_right _ used)⟩⟩
  | _ =>
    cases k <;> cases head <;> simp [producerHeads,headProbe,Probe.holdsAt,Probe.step]
termination_by sizeOf t

private theorem empty_head_list_accepts (t : MonoTy) (basis : producerHeads t = some [])
    (c : CastTable) (d : Demand) : Accepts c t d := by
  cases t with
  | param x => exact nomatch x
  | never => exact Order.never_accepts_all_demands _ _
  | union l r =>
    cases left : producerHeads l <;> cases right : producerHeads r <;>
      simp [producerHeads,left,right,List.append_eq_nil_iff] at basis
    obtain ⟨rfl,rfl⟩ := basis
    exact (Order.accepts_union_iff _ _ _ _).mpr
      ⟨empty_head_list_accepts l left c d,empty_head_list_accepts r right c d⟩
  | _ => simp [producerHeads] at basis
termination_by sizeOf t

private theorem atom_demand_observes (k : Nat) (h : Head) (test : Probe)
    (seen : Probe.holdsAt CastTable.empty k (headType .demand h) test) :
    test = .trivial ∨ test = headProbe h := by
  cases k <;> cases h <;> cases test <;>
    simp_all [headType,headProbe,Probe.holdsAt,Probe.step,CastTable.empty]

theorem atomic_acceptance_iff (c : CastTable) (k : Nat) (t : MonoTy) (h : Head) :
    Accepts c t (headType .demand h) ↔ Probe.holdsAt c k t (headProbe h) := by
  constructor
  · intro accept
    exact accept k _ ((atom_probe_exact _ _ _ _ _).mpr (.inl rfl))
  · intro has j test seen
    rcases atom_demand_observes j h test seen with rfl | rfl
    · exact CastExtension.triv _ _ _
    · exact (producer_heads_exact c j t h).mpr ((producer_heads_exact c k t h).mp has)

theorem subtype_keeps_head {small large : MonoTy} (below : Subtype small large)
    (c : CastTable) (k : Nat) (h : Head) (target : Probe.holdsAt c k large (headProbe h)) :
    Probe.holdsAt c k small (headProbe h) :=
  (atomic_acceptance_iff c k small h).mp (below c _ ((atomic_acceptance_iff c k large h).mpr target))

def AtomCoherent (d : Demand) (producer : MonoTy) : Prop :=
  ∀ c k h, Probe.holdsAt c k producer (headProbe h) → Probe.holdsAt c k d (headProbe h)

/-- Construct a demand witnessing the atomic projection of a bridge.
The empty-head producer can pass any requirement. Otherwise the only
available empty-table head must occur among the target conjuncts. -/
def atomicDemand (input target : MonoTy) : Option Demand :=
  match producerHeads target with
  | none => some .any
  | some required =>
    match producerHeads input with
    | none => none
    | some [] => some .never
    | some (chosen::tail) =>
      if tail.all (fun h => decide (h = chosen)) && required.contains chosen
      then some (headType .demand chosen) else none

theorem atomic_demand_constructs {input target : MonoTy} {result : Demand}
    (computed : atomicDemand input target = some result) :
    Accepts CastTable.empty input result ∧ AtomCoherent result target := by
  cases wants : producerHeads target with
  | none =>
    simp [atomicDemand,wants] at computed
    subst result
    refine ⟨FunctionOrder.acceptsAny _ _,?_⟩
    intro c k h present
    obtain ⟨xs,found,_⟩ := (producer_heads_exact c k target h).mp present
    rw [wants] at found
    contradiction
  | some required =>
    cases offers : producerHeads input with
    | none => simp [atomicDemand,wants,offers] at computed
    | some actual =>
      cases actual with
      | nil =>
        simp [atomicDemand,wants,offers] at computed
        subst result
        exact ⟨empty_head_list_accepts _ offers _ _,fun c k h _ => FunctionOrder.neverProbe c k _⟩
      | cons first tail =>
        simp only [atomicDemand,wants,offers] at computed
        split at computed
        · rename_i ok
          cases computed
          obtain ⟨same,inside⟩ := Bool.and_eq_true_iff.mp ok
          refine ⟨(atomic_acceptance_iff CastTable.empty 0 input first).mpr ?_,?_⟩
          · apply (producer_heads_exact _ _ _ _).mpr
            refine ⟨first::tail,offers,?_⟩
            intro h used
            rcases List.mem_cons.mp used with rfl | old
            · exact Or.inl rfl
            · exact Or.inl (of_decide_eq_true ((List.all_eq_true.mp same) h old))
          · intro c k h observed
            obtain ⟨basis,read,relation⟩ := (producer_heads_exact c k target h).mp observed
            rw [wants] at read
            cases read
            exact (atom_probe_exact c k .demand first h).mpr
              (relation first (List.contains_iff_mem.mp inside))
        · contradiction

private def different : Head → Head
  | .int => .bool
  | _ => .int

private theorem different_ne (h : Head) : h ≠ different h := by cases h <;> simp [different]

/-- Every atomic bridge allowed by the original semantics yields the
constructive recipe, even if its original demand has arbitrary structure. -/
theorem atomic_demand_complete {input target : MonoTy}
    (witness : ∃ d, Accepts CastTable.empty input d ∧ AtomCoherent d target) :
    (atomicDemand input target).isSome = true := by
  rcases witness with ⟨d,accepts,cohere⟩
  cases wanted : producerHeads target with
  | none => simp [atomicDemand,wanted]
  | some required =>
    have trace (test : Head) : ∃ base,
        Probe.holdsAt CastTable.empty 0 input (headProbe base) ∧ (base = test ∨ base ∈ required) := by
      let c : CastTable := fun x h => x ∈ required ∧ h = test
      have possible : Probe.holdsAt c 0 target (headProbe test) :=
        (producer_heads_exact _ _ _ _).mpr ⟨required,wanted,fun x h => .inr ⟨h,rfl⟩⟩
      have observation := cohere c 0 test possible
      obtain ⟨base,src,w⟩ := (demand_atomic_basis c 0 d test).mp observation
      exact ⟨base,accepts 0 _ src,w.elim Or.inl (fun edge => .inr edge.1)⟩
    cases given : producerHeads input with
    | none =>
      obtain ⟨base,observed,_⟩ := trace .int
      obtain ⟨basis,impossible,_⟩ := (producer_heads_exact _ _ _ _).mp observed
      rw [given] at impossible
      contradiction
    | some offered =>
      cases offered with
      | nil => simp [atomicDemand,wanted,given]
      | cons first rest =>
        obtain ⟨base,visible,ok⟩ := trace (different first)
        obtain ⟨basis,selected,each⟩ := (producer_heads_exact _ _ _ _).mp visible
        rw [given] at selected
        cases selected
        have firstIsBase : first = base := (each first List.mem_cons_self).resolve_right id
        subst base
        have within : first ∈ required := ok.resolve_left (different_ne first)
        have every : rest.all (fun h => decide (h = first)) = true :=
          List.all_eq_true.mpr fun h old =>
            decide_eq_true ((each h (List.mem_cons_of_mem _ old)).resolve_right id)
        simp [atomicDemand,wanted,given,every,within]

theorem atomic_demand_exact (input target : MonoTy) :
    (atomicDemand input target).isSome = true ↔
      ∃ d, Accepts CastTable.empty input d ∧ AtomCoherent d target := by
  constructor
  · intro has
    cases decision : atomicDemand input target with
    | none => simp [decision] at has
    | some found => exact ⟨found,atomic_demand_constructs decision⟩
  · exact atomic_demand_complete

private def joinLower : List MonoTy → MonoTy
  | [] => .never
  | f::rs => .union f (joinLower rs)

private theorem join_lower_exact (xs : List MonoTy) (required : Demand) :
    Accepts CastTable.empty (joinLower xs) required ↔
      ∀ p ∈ xs, Accepts CastTable.empty p required := by
  induction xs with
  | nil =>
    exact ⟨fun _ _ clash => False.elim (List.not_mem_nil clash),
      fun _ => Order.never_accepts_all_demands _ _⟩
  | cons f rs ih =>
    change Accepts CastTable.empty (.union f (joinLower rs)) required ↔ _
    rw [Order.accepts_union_iff,ih]
    simp [or_imp,forall_and]

private def meetAtomic (input : MonoTy) : List MonoTy → Option Demand
  | [] => some .any
  | h::tail => do
    let first ← atomicDemand input h
    let rest ← meetAtomic input tail
    some (.inter first rest)

private theorem meet_atomic_sound (input : MonoTy) (upper : List MonoTy) {d : Demand}
    (got : meetAtomic input upper = some d) :
    Accepts CastTable.empty input d ∧ ∀ t ∈ upper, AtomCoherent d t := by
  induction upper generalizing d with
  | nil =>
    cases got
    exact ⟨FunctionOrder.acceptsAny _ _,fun _ clash => False.elim (List.not_mem_nil clash)⟩
  | cons t rest ih =>
    cases first : atomicDemand input t <;> cases remaining : meetAtomic input rest <;>
      simp [meetAtomic,first,remaining] at got
    subst d
    obtain ⟨accepts,visible⟩ := atomic_demand_constructs first
    obtain ⟨other,all⟩ := ih remaining
    refine ⟨(Order.accepts_inter_iff _ _ _ _).mpr ⟨accepts,other⟩,?_⟩
    intro x used c k head seen
    apply (Order.demand_inter_probes _ _ _ _ _).mpr
    rcases List.mem_cons.mp used with rfl | earlier
    · exact .inl (visible c k head seen)
    · exact .inr (all x earlier c k head seen)

private theorem meet_atomic_complete (input : MonoTy) (upper : List MonoTy) (d : Demand)
    (supply : Accepts CastTable.empty input d) (demanded : ∀ t ∈ upper, AtomCoherent d t) :
    (meetAtomic input upper).isSome = true := by
  induction upper with
  | nil => rfl
  | cons t rest ih =>
    have head := atomic_demand_complete ⟨d,supply,demanded t List.mem_cons_self⟩
    have tail := ih (fun q used => demanded q (List.mem_cons_of_mem _ used))
    cases found : atomicDemand input t <;> cases also : meetAtomic input rest <;>
      simp_all [meetAtomic]

/-- A single finite demand for all lower inputs and all atomic
observations of all upper producers. This constructs the common demand,
rather than checking the boundaries pair by pair. -/
def atomicBounds (lower upper : List MonoTy) : Option Demand :=
  meetAtomic (joinLower lower) upper

theorem atomic_bounds_exact (lower upper : List MonoTy) :
    (atomicBounds lower upper).isSome = true ↔
      ∃ d, (∀ p ∈ lower, Accepts CastTable.empty p d) ∧ (∀ t ∈ upper, AtomCoherent d t) := by
  constructor
  · intro yes
    cases got : atomicBounds lower upper with
    | none => simp [got] at yes
    | some d =>
      obtain ⟨checked,covers⟩ := meet_atomic_sound (joinLower lower) upper got
      exact ⟨d,(join_lower_exact _ _).mp checked,covers⟩
  · rintro ⟨d,present,needed⟩
    exact meet_atomic_complete (joinLower lower) upper d ((join_lower_exact _ _).mpr present) needed

/-- An emitted comparison is not always pointwise inclusion of probes.
Keep the all-cast producer order, empty acceptance, cross-polarity
coherence and arrow-domain order as distinct obligations. -/
inductive Fact (n : Nat) where
  | below (source target : Ty (Fin n) .producer)
  | emptyBelow (source target : Ty (Fin n) .producer)
  | atomicFrom (source target : Ty (Fin n) .producer)
  | accepts (source : Ty (Fin n) .producer) (target : Ty (Fin n) .demand)
  | observes (available : Ty (Fin n) .demand) (required : Ty (Fin n) .producer)
  | domain (source target : Ty (Fin n) .demand)
  | emptyDomain (source target : Ty (Fin n) .demand)
  | callArgument (callee argument : Ty (Fin n) .producer)
  | callOutput (callee observation : Ty (Fin n) .producer)
  deriving DecidableEq

abbrev Assignment (n : Nat) := (p : Polarity) → Fin n → Ty Empty p

def Fact.holds {n : Nat} (a : Assignment n) : Fact n → Prop
  | .below s t => Subtype (s.subst a) (t.subst a)
  | .emptyBelow s t => ∀ d, Accepts CastTable.empty (t.subst a) d → Accepts CastTable.empty (s.subst a) d
  | .atomicFrom s t => ∃ d, Accepts CastTable.empty (s.subst a) d ∧ AtomCoherent d (t.subst a)
  | .accepts s t => Accepts CastTable.empty (s.subst a) (t.subst a)
  | .observes d p =>
    ∀ casts depth test, Probe.holdsAt casts depth (p.subst a) test →
      Probe.holdsAt casts depth (d.subst a) test
  | .domain s t => ArrowOrderExact.DomainOrder (s.subst a) (t.subst a)
  | .emptyDomain s t => ∀ arg,
    Accepts CastTable.empty arg (t.subst a) → Accepts CastTable.empty arg (s.subst a)

  | .callArgument s x => Accepts CastTable.empty (s.subst a) (.arrow (x.subst a) .any)
  | .callOutput s t => ∀ k (q : Probe), q.holdsAt CastTable.empty k (t.subst a) →
    Probe.holdsAt CastTable.empty k (s.subst a) (.call .never q)

/-- Translate every possible asynchronous or compositional emission, including
un-normalized, open structural endpoints. No classifier can fail here. -/
def ofBound {n : Nat} : Bound (Fin n) → Fact n
  | .subtype s t => .below s t
  | .accepts s t => .accepts s t

@[simp] theorem ofBound_exact {n : Nat} (a : Assignment n) (row : Bound (Fin n)) :
    (ofBound row).holds a ↔ Apply.Holds a row := by
  cases row <;> rfl

def coherence {n : Nat} (i : Fin n) : Fact n := .observes (.param i) (.param i)

def facts (s : Scheme) : List (Fact s.parameters) :=
  s.bounds.map ofBound ++ (List.finRange s.parameters).map coherence

def Model {n : Nat} (rows : List (Fact n)) (a : Assignment n) : Prop :=
  ∀ f ∈ rows, f.holds a

theorem model_exact (s : Scheme) (a : Assignment s.parameters) :
    Model (facts s) a ↔ Intro.Compatible a ∧ ∀ f ∈ s.bounds, Apply.Holds a f := by
  constructor
  · intro model
    refine ⟨fun i => ?_,fun row mem => ?_⟩
    · exact model (coherence i) (List.mem_append_right _
        (List.mem_map.mpr ⟨i,by simp,rfl⟩))
    · exact (ofBound_exact a row).mp
        (model (ofBound row) (List.mem_append_left _ (List.mem_map.mpr ⟨row,mem,rfl⟩)))
  · rintro ⟨compatible,written⟩ fact mem
    rcases List.mem_append.mp mem with h | h
    · obtain ⟨row,inside,rfl⟩ := List.mem_map.mp h
      exact (ofBound_exact a row).mpr (written row inside)
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
      exact compatible i

/-- The new constraint language preserves exactly the old assignments and
all public instantiations, not just the existence of one accepted type. -/
theorem instance_exact (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ a : Assignment s.parameters, Model (facts s) a ∧ s.body.subst a = t := by
  constructor
  · rintro ⟨a,compatible,written,rfl⟩
    exact ⟨a,(model_exact s a).mpr ⟨compatible,fun r mem => by cases r <;> exact written _ mem⟩,rfl⟩
  · rintro ⟨a,model,rfl⟩
    obtain ⟨compatible,written⟩ := (model_exact s a).mp model
    exact ⟨a,compatible,fun r mem => by cases r <;> exact written _ mem,rfl⟩

theorem emission_covered (s : Scheme) {r : Bound (Fin s.parameters)} (emitted : r ∈ s.bounds) :
    ofBound r ∈ facts s :=
  List.mem_append_left _ (List.mem_map.mpr ⟨r,emitted,rfl⟩)

/-- The codomain is covariant, but source and target formals are related
by frozen all-cast domain order, not by equal signed variables. -/
theorem below_arrow {n : Nat} (a : Assignment n)
    (i j : Ty (Fin n) .demand) (u v : Ty (Fin n) .producer) :
    (Fact.below (.arrow i u) (.arrow j v)).holds a ↔
      (Fact.domain i j).holds a ∧ (Fact.below u v).holds a :=
  ArrowOrderExact.subtype_iff _ _ _ _

theorem accepts_arrow {n : Nat} (a : Assignment n)
    (i : Ty (Fin n) .demand) (j u : Ty (Fin n) .producer) (v : Ty (Fin n) .demand) :
    (Fact.accepts (.arrow i u) (.arrow j v)).holds a ↔
      (Fact.accepts j i).holds a ∧ (Fact.accepts u v).holds a := by
  change Accepts CastTable.empty (.arrow (i.subst a) (u.subst a))
      (.arrow (j.subst a) (v.subst a)) ↔ _
  refine ⟨fun full => ⟨?_,FunctionOrder.arrow_output _ _ _ _ _ full⟩,
    fun ⟨domain,output⟩ => FunctionOrder.arrow_accepts_intro _ _ _ _ _ domain output⟩
  intro k test observation
  have arrow := full (k+1) (.call (j.subst a) .trivial)
    ⟨fun _ x => x,CastExtension.triv CastTable.empty (k+1) (v.subst a)⟩
  exact arrow.1 test observation

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintWorklist

variable {α : Type} [DecidableEq α]

/-- Select distinct consequences that are in the remaining universe and
not already known. Selection does not depend on an external budget. -/
def next (derive : List α → List α) (remaining seen : List α) : List α :=
  (derive seen).eraseDups.filter fun f => !seen.contains f && remaining.contains f

theorem next_exact (derive : List α → List α) (remaining seen : List α) (f : α) :
    f ∈ next derive remaining seen ↔ f ∈ derive seen ∧ f ∉ seen ∧ f ∈ remaining := by
  simp [next,List.contains_eq_mem]

def retire (remaining picked : List α) : List α :=
  remaining.filter fun f => !picked.contains f

theorem retire_exact (remaining picked : List α) (f : α) :
    f ∈ retire remaining picked ↔ f ∈ remaining ∧ f ∉ picked := by
  simp [retire,List.contains_eq_mem]

private theorem retire_shorter (derive : List α → List α) (remaining seen : List α)
    (f : α) (fs : List α) (h : next derive remaining seen = f::fs) :
    (retire remaining (f::fs)).length < remaining.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  have mem : f ∈ next derive remaining seen := h ▸ List.mem_cons_self
  refine ⟨f,((next_exact _ _ _ _).mp mem).2.2,?_⟩
  simp

/-- Every nonempty round retires at least one fact from the finite
universe. The executable recursion follows that strict decrease. -/
def close (derive : List α → List α) (remaining seen : List α) : List α :=
  match _h : next derive remaining seen with
  | [] => seen
  | f::fs => close derive (retire remaining (f::fs)) ((f::fs) ++ seen)
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

theorem closed (derive : List α → List α) (remaining seen : List α) :
    let result := close derive remaining seen
    (seen ⊆ result) ∧ (result ⊆ seen ++ remaining) ∧
      ∀ f, f ∈ derive result → f ∈ seen ++ remaining → f ∈ result := by
  rw [close]
  split
  · rename_i absent
    refine ⟨fun _ h => h,fun _ h => List.mem_append_left _ h,?_⟩
    intro f generated inside
    rcases List.mem_append.mp inside with already | available
    · exact already
    · by_cases mem : f ∈ seen
      · exact mem
      · have impossible := (next_exact derive remaining seen f).mpr ⟨generated,mem,available⟩
        rw [absent] at impossible
        cases impossible
  · rename_i h hs found
    let selection := h::hs
    have picked : ∀ f ∈ selection, f ∈ remaining :=
      fun f mem => ((next_exact derive remaining seen f).mp (found ▸ mem)).2.2
    have ih := closed derive (retire remaining selection) (selection ++ seen)
    refine ⟨fun _ old => ih.1 (List.mem_append_right _ old),?_,?_⟩
    · intro f present
      rcases List.mem_append.mp (ih.2.1 present) with head | tail
      · rcases List.mem_append.mp head with new | old
        · exact List.mem_append_right _ (picked f new)
        · exact List.mem_append_left _ old
      · exact List.mem_append_right _ ((retire_exact _ _ _).mp tail).1
    · intro f consequence possible
      apply ih.2.2 f consequence
      rcases List.mem_append.mp possible with placed | notYet
      · exact List.mem_append_left _ (List.mem_append_right _ placed)
      · by_cases chosen : f ∈ selection
        · exact List.mem_append_left _ (List.mem_append_left _ chosen)
        · exact List.mem_append_right _ ((retire_exact _ _ _).mpr ⟨notYet,chosen⟩)
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

/-- The closure lies in any invariant containing the original facts and
closed under generation of consequences. -/
theorem preserves (derive : List α → List α) (remaining seen : List α) (P : α → Prop)
    (ready : ∀ f ∈ seen, P f)
    (rule : ∀ xs, (∀ f ∈ xs, P f) → ∀ f ∈ derive xs, P f) :
    ∀ f ∈ close derive remaining seen, P f := by
  rw [close]
  split
  · exact ready
  · rename_i h hs found
    apply preserves derive (retire remaining (h::hs)) ((h::hs)++seen) P _ rule
    intro f member
    rcases List.mem_append.mp member with new | old
    · exact rule seen ready _ ((next_exact derive _ _ _).mp (found ▸ new)).1
    · exact ready _ old
termination_by remaining.length
decreasing_by apply retire_shorter derive remaining seen; assumption

end Yulang.Goal.ConstraintWorklist
namespace Yulang.Goal.ConstraintLanguage

/-- Written type occurrences, keeping the two signs physically distinct. -/
inductive Part (n : Nat) where
  | pos : Ty (Fin n) .producer → Part n
  | neg : Ty (Fin n) .demand → Part n
  deriving DecidableEq

def pack {n : Nat} : (p : Polarity) → Ty (Fin n) p → Part n
  | .producer, t => .pos t
  | .demand, t => .neg t

def directFields {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List (Part n)
  | .nil => []
  | .cons _ t rest => pack p t :: directFields rest

def direct {n : Nat} {p : Polarity} : Ty (Fin n) p → List (Part n)
  | .arrow i o => [pack p.flip i, pack p o]
  | .union l r => [.pos l,.pos r]
  | .inter l r => [.neg l,.neg r]
  | .record fields => directFields fields
  | _ => []

def Part.children {n : Nat} : Part n → List (Part n)
  | .pos t => direct t
  | .neg t => direct t

theorem pack_children {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    (pack p t).children = direct t := by cases p <;> rfl

mutual
  def subterms {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : List (Part n) :=
    pack p t :: (match t with
      | .arrow i o => subterms i ++ subterms o
      | .union l r => subterms l ++ subterms r
      | .inter l r => subterms l ++ subterms r
      | .record fields => fieldTerms fields
      | _ => [])
  termination_by structural t

  def fieldTerms {n : Nat} {p : Polarity} (fields : RecordTy (Fin n) p) : List (Part n) :=
    match fields with
    | .nil => []
    | .cons _ t rest => subterms t ++ fieldTerms rest
  termination_by structural fields
end

theorem root_mem {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    pack p t ∈ subterms t := by
  rw [subterms.eq_def]
  exact List.mem_cons_self

def Stable {n : Nat} (xs : List (Part n)) : Prop :=
  ∀ a ∈ xs, a.children ⊆ xs

private theorem stable_empty {n : Nat} : Stable ([] : List (Part n)) := by
  intro _ h
  cases h

private theorem stable_cons {n : Nat} (a : Part n) (xs : List (Part n))
    (children : a.children ⊆ xs) (stable : Stable xs) : Stable (a :: xs) := by
  intro x mem q child
  rcases List.mem_cons.mp mem with rfl | old
  · exact List.mem_cons.mpr (.inr (children child))
  · exact List.mem_cons.mpr (.inr (stable _ old child))

private theorem stable_append {n : Nat} {xs ys : List (Part n)}
    (left : Stable xs) (right : Stable ys) : Stable (xs ++ ys) := by
  intro x mem y one
  rcases List.mem_append.mp mem with l | r
  · exact List.mem_append_left _ (left _ l one)
  · exact List.mem_append_right _ (right _ r one)

private theorem stable_flatMap {α : Type} {n : Nat} (xs : List α) (f : α → List (Part n))
    (ok : ∀ a ∈ xs, Stable (f a)) : Stable (xs.flatMap f) := by
  intro x mem y child
  obtain ⟨root,used,below⟩ := List.mem_flatMap.mp mem
  exact List.mem_flatMap.mpr ⟨root,used,ok root used x below child⟩

private theorem fields_roots {n : Nat} {p : Polarity} (fields : RecordTy (Fin n) p) :
    directFields fields ⊆ fieldTerms fields := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ fs => directFields fs ⊆ fieldTerms fs) (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro p; simp [directFields,fieldTerms]
  case cons =>
    intro p label t rest _ ih x used
    rcases List.mem_cons.mp used with rfl | other
    · exact List.mem_append_left _ (root_mem t)
    · exact List.mem_append_right _ (ih other)

private theorem direct_pair {n : Nat} {p q : Polarity}
    (a : Ty (Fin n) p) (b : Ty (Fin n) q) :
    [pack p a,pack q b] ⊆ subterms a ++ subterms b := by
  intro x h
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl | rfl
  · exact List.mem_append_left _ (root_mem a)
  · exact List.mem_append_right _ (root_mem b)

/-- The alphabet is closed under immediate children, including all fields
of a record and the opposite-sign domain of each arrow. -/
theorem subterms_stable {n : Nat} {p : Polarity} (t : Ty (Fin n) p) :
    Stable (subterms t) := by
  apply Ty.rec
    (motive_1 := fun _ t => Stable (subterms t))
    (motive_2 := fun _ fs => Stable (fieldTerms fs)) (t := t)
  case param | int | bool | unit | never | any | nominal =>
    intros
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; simp [direct]) stable_empty
  case arrow =>
    intro p d o id io
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair d o) (stable_append id io)
  case union =>
    intro l r il ir
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair l r) (stable_append il ir)
  case inter =>
    intro l r il ir
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact direct_pair l r) (stable_append il ir)
  case record =>
    intro p f ih
    rw [subterms.eq_def]
    exact stable_cons _ _ (by rw [pack_children]; exact fields_roots f) ih
  case nil => intro p; exact stable_empty
  case cons => intro p l t f it ir; exact stable_append it ir

def Part.subterms {n : Nat} : Part n → List (Part n)
  | .pos t => ConstraintLanguage.subterms t
  | .neg t => ConstraintLanguage.subterms t

theorem part_root {n : Nat} (a : Part n) : a ∈ a.subterms := by
  cases a <;> exact root_mem _

theorem part_stable {n : Nat} (a : Part n) : Stable a.subterms := by
  cases a <;> exact subterms_stable _

def Fact.left {n : Nat} : Fact n → Part n
  | .below x _ | .emptyBelow x _ | .atomicFrom x _ | .accepts x _ | .callArgument x _ | .callOutput x _ => .pos x
  | .domain x _ | .emptyDomain x _ | .observes x _ => .neg x

def Fact.right {n : Nat} : Fact n → Part n
  | .below _ y | .emptyBelow _ y | .atomicFrom _ y | .observes _ y | .callArgument _ y | .callOutput _ y => .pos y
  | .domain _ y | .emptyDomain _ y | .accepts _ y => .neg y

def comparisons {n : Nat} : Part n → Part n → List (Fact n)
  | .pos x, .pos y => [.below x y,.emptyBelow x y,.atomicFrom x y,.callArgument x y,.callOutput x y]
  | .pos x, .neg y => [.accepts x y]
  | .neg x, .pos y => [.observes x y]
  | .neg x, .neg y => [.domain x y,.emptyDomain x y]

theorem comparisons_exact {n : Nat} (x y : Part n) (f : Fact n) :
    f ∈ comparisons x y ↔ f.left = x ∧ f.right = y := by
  cases x <;> cases y <;> cases f <;>
    simp [comparisons,Fact.left,Fact.right,and_comm]

def alphabet (s : Scheme) : List (Part s.parameters) :=
  subterms s.body ++ (facts s).flatMap fun f => f.left.subterms ++ f.right.subterms

def catalog {n : Nat} (xs : List (Part n)) : List (Fact n) :=
  let named := xs.eraseDups
  named.flatMap fun x => named.flatMap (comparisons x)

theorem alphabet_stable (s : Scheme) : Stable (alphabet s) :=
  stable_append (subterms_stable s.body)
    (stable_flatMap (facts s) _ fun f _ => stable_append (part_stable f.left) (part_stable f.right))

theorem catalog_exact {n : Nat} (xs : List (Part n)) (f : Fact n) :
    f ∈ catalog xs ↔ f.left ∈ xs ∧ f.right ∈ xs := by
  unfold catalog
  constructor
  · intro h
    obtain ⟨x,l,rest⟩ := List.mem_flatMap.mp h
    obtain ⟨y,r,found⟩ := List.mem_flatMap.mp rest
    obtain ⟨rfl,rfl⟩ := (comparisons_exact _ _ _).mp found
    exact ⟨List.mem_eraseDups.mp l,List.mem_eraseDups.mp r⟩
  · rintro ⟨l,r⟩
    exact List.mem_flatMap.mpr ⟨f.left,List.mem_eraseDups.mpr l,List.mem_flatMap.mpr
      ⟨f.right,List.mem_eraseDups.mpr r,(comparisons_exact _ _ _).mpr ⟨rfl,rfl⟩⟩⟩

theorem every_fact_written (s : Scheme) {f : Fact s.parameters} (h : f ∈ facts s) :
    f ∈ catalog (alphabet s) := by
  apply (catalog_exact _ _).mpr
  exact ⟨List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,List.mem_append_left _ (part_root f.left)⟩),
    List.mem_append_right _ (List.mem_flatMap.mpr ⟨f,h,List.mem_append_right _ (part_root f.right)⟩)⟩

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

private theorem empty_arrow_acceptance {i j : Demand} {u v : MonoTy}
    (domain : ∀ arg, Accepts CastTable.empty arg j → Accepts CastTable.empty arg i)
    (result : ∀ d, Accepts CastTable.empty v d → Accepts CastTable.empty u d)
    (test : Demand) (seen : Accepts CastTable.empty (.arrow j v) test) :
    Accepts CastTable.empty (.arrow i u) test := by
  cases test with
  | param x => exact nomatch x
  | any => exact FunctionOrder.acceptsAny _ _
  | never => exact False.elim (seen 0 .int True.intro)
  | int => exact False.elim (seen 0 .int (Or.inl rfl))
  | bool => exact False.elim (seen 0 .bool (Or.inl rfl))
  | unit => exact False.elim (seen 0 .unit (Or.inl rfl))
  | nominal family => exact False.elim (seen 0 (.nominal family) (Or.inl rfl))
  | record row => exact False.elim (seen 0 .records True.intro)
  | inter l r =>
    obtain ⟨a,b⟩ := (Order.accepts_inter_iff _ _ _ _).mp seen
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨empty_arrow_acceptance domain result l a,empty_arrow_acceptance domain result r b⟩
  | arrow input output =>
    obtain ⟨fit,returns⟩ := (GraphDemandStructure.arrow_acceptance _ _ _ _).mp seen
    exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mpr ⟨domain _ fit,result _ returns⟩
termination_by sizeOf test

/-- The exact fixed-table decomposition: checking producer
arrows at the empty table yields the fixed-empty implication on all
arguments, not the all-cast domain order. -/
theorem empty_arrow_order_iff (i j : Demand) (u v : MonoTy) :
    (∀ d, Accepts CastTable.empty (.arrow j v) d → Accepts CastTable.empty (.arrow i u) d) ↔
      (∀ arg, Accepts CastTable.empty arg j → Accepts CastTable.empty arg i) ∧
      (∀ d, Accepts CastTable.empty v d → Accepts CastTable.empty u d) := by
  constructor
  · intro comparison
    constructor
    · intro arg fit
      have someCall : Accepts CastTable.empty (.arrow j v) (.arrow arg .any) :=
        FunctionOrder.arrow_accepts_intro _ _ _ _ _ fit (FunctionOrder.acceptsAny _ _)
      exact ((GraphDemandStructure.arrow_acceptance _ _ _ _).mp (comparison _ someCall)).1
    · intro d exposed
      have callable : Accepts CastTable.empty (.arrow j v) (.arrow .never d) :=
        FunctionOrder.arrow_accepts_intro _ _ _ _ _ (Order.never_accepts_all_demands _ _) exposed
      exact FunctionOrder.arrow_output _ _ _ _ _ (comparison _ callable)
  · rintro ⟨domain,result⟩
    exact empty_arrow_acceptance domain result

/-- Uniform structural decomposition of a comparison, regardless of which
source construct produced it. An opaque obligation remains in the state. -/
def split {n : Nat} : Fact n → Option (List (Fact n))
  | .below (.union l r) t => some [.below l t, .below r t]
  | .emptyBelow (.union l r) t => some [.emptyBelow l t, .emptyBelow r t]
  | .below (.arrow i o) (.arrow j v) => some [.domain i j,.below o v]
  | .emptyBelow (.arrow i o) (.arrow j v) => some [.emptyDomain i j,.emptyBelow o v]
  | .accepts (.union l r) d => some [.accepts l d,.accepts r d]
  | .accepts p (.inter l r) => some [.accepts p l,.accepts p r]
  | .accepts (.arrow i o) (.arrow j v) => some [.accepts j i,.accepts o v]
  | _ => none

private theorem model_pair {n : Nat} (a : Assignment n) (x y : Fact n) :
    Model [x,y] a ↔ x.holds a ∧ y.holds a := by
  simp [Model,or_imp,forall_and]

theorem split_exact {n : Nat} (a : Assignment n) {f : Fact n} {out : List (Fact n)}
    (got : split f = some out) : f.holds a ↔ Model out a := by
  unfold split at got
  split at got <;> cases got
  · rw [model_pair]
    exact Order.union_is_join _ _ _
  · rw [model_pair]
    exact ⟨fun h => ⟨fun d need => ((Order.accepts_union_iff _ _ _ _).mp (h d need)).1,
      fun d need => ((Order.accepts_union_iff _ _ _ _).mp (h d need)).2⟩,
      fun ⟨l,r⟩ d need => (Order.accepts_union_iff _ _ _ _).mpr ⟨l d need,r d need⟩⟩
  · rw [model_pair]
    exact below_arrow a _ _ _ _
  · rw [model_pair]
    exact empty_arrow_order_iff _ _ _ _
  · rw [model_pair]
    exact Order.accepts_union_iff _ _ _ _
  · rw [model_pair]
    exact Order.accepts_inter_iff _ _ _ _
  · rw [model_pair]
    exact accepts_arrow a _ _ _ _

def Supported {n : Nat} (xs : List (Part n)) (f : Fact n) : Prop :=
  f.left ∈ xs ∧ f.right ∈ xs

theorem split_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} {out : List (Fact n)} (input : Supported xs f)
    (got : split f = some out) (member : k ∈ out) : Supported xs k := by
  have l : f.left.children ⊆ xs := stable _ input.1
  have r : f.right.children ⊆ xs := stable _ input.2
  unfold split at got
  split at got <;> cases got
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl | rfl
  all_goals
    constructor
    all_goals
      first
      | exact input.1
      | exact input.2
      | (apply l; simp [Fact.left,Fact.right,Part.children,direct,pack,Polarity.flip]; done)
      | (apply r; simp [Fact.left,Fact.right,Part.children,direct,pack,Polarity.flip]; done)

open SharedRecordCertificate (readField fieldLabels read_walks_with_subst read_label)

private def fieldPairs {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) :
    List (Ty (Fin n) .producer × Ty (Fin n) q) :=
  (fieldLabels target).filterMap fun l => do
    let s ← readField source l
    let t ← readField target l
    some (s,t)

private theorem fieldPairs_mem {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q)
    (s : Ty (Fin n) .producer) (t : Ty (Fin n) q) :
    (s,t) ∈ fieldPairs source target ↔
      ∃ l, readField source l = some s ∧ readField target l = some t := by
  unfold fieldPairs
  constructor
  · intro h
    obtain ⟨l,_,hit⟩ := List.mem_filterMap.mp h
    cases left : readField source l <;> cases right : readField target l <;>
      simp [left,right] at hit
    obtain ⟨rfl,rfl⟩ := hit
    exact ⟨l,left,right⟩
  · rintro ⟨l,left,right⟩
    exact List.mem_filterMap.mpr ⟨l,read_label _ _ _ right,by simp [left,right]⟩

/-- Some visible required label is absent on the source. This syntactic
contradiction is not encoded by inventing a type outside the alphabet. -/
def missingVisible {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) : Bool :=
  (fieldLabels target).any fun l => (readField target l).isSome && (readField source l).isNone

theorem missingVisible_iff {n : Nat} {q : Polarity}
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q) :
    missingVisible source target = true ↔
      ∃ l t, readField target l = some t ∧ readField source l = none := by
  unfold missingVisible
  rw [List.any_eq_true]
  constructor
  · rintro ⟨l,_,checked⟩
    obtain ⟨visible,absent⟩ := Bool.and_eq_true_iff.mp checked
    cases found : readField target l with
    | none => simp [found] at visible
    | some t =>
      exact ⟨l,t,found,by cases find : readField source l <;> simp_all⟩
  · rintro ⟨l,t,found,absent⟩
    exact ⟨l,read_label _ _ _ found,by simp [found,absent]⟩

private theorem field_supported {n : Nat} {q : Polarity} (r : RecordTy (Fin n) q) (l : Nat)
    (x : Ty (Fin n) q) (h : readField r l = some x) : pack q x ∈ directFields r := by
  revert x h
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => ∀ x, readField fs l = some x → pack p x ∈ directFields fs) (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro p x bad; simp [readField] at bad
  case cons =>
    intro p key t tail _ ih x found
    by_cases eq : key = l
    · have same : t = x := by simpa [readField,eq] using found
      subst x
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih _ (by simpa [readField,eq] using found))

private theorem field_semantics {n : Nat} {q : Polarity} (a : Assignment n)
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) q)
    (relation : MonoTy → Ty Empty q → Prop) :
    (∀ l t, CastExtension.fieldAt (target.subst a) l = some t →
      ∃ s, CastExtension.fieldAt (source.subst a) l = some s ∧ relation s t) ↔
    missingVisible source target = false ∧
      ∀ z ∈ fieldPairs source target, relation (z.1.subst a) (z.2.subst a) := by
  constructor
  · intro all
    refine ⟨?_,?_⟩
    · cases miss : missingVisible source target with
      | false => rfl
      | true =>
        obtain ⟨l,t,need,absent⟩ := (missingVisible_iff source target).mp miss
        obtain ⟨s,present,_⟩ := all l (t.subst a)
          (by rw [read_walks_with_subst,need]; rfl)
        rw [read_walks_with_subst,absent] at present
        contradiction
    · rintro ⟨s,t⟩ seen
      obtain ⟨l,avail,need⟩ := (fieldPairs_mem source target s t).mp seen
      obtain ⟨z,got,rel⟩ := all l (t.subst a)
        (by rw [read_walks_with_subst,need]; rfl)
      rw [read_walks_with_subst,avail] at got
      cases got
      exact rel
  · rintro ⟨noMissing,relations⟩ l t need
    rw [read_walks_with_subst] at need
    cases targetField : readField target l with
    | none => simp [targetField] at need
    | some tt =>
      simp only [targetField,Option.map_some,Option.some.injEq] at need
      subst t
      cases sourceField : readField source l with
      | none =>
        have bad := (missingVisible_iff source target).mpr ⟨l,tt,targetField,sourceField⟩
        rw [noMissing] at bad
        contradiction
      | some ss =>
        exact ⟨ss.subst a,by rw [read_walks_with_subst,sourceField]; rfl,
          relations (ss,tt) ((fieldPairs_mem source target ss tt).mpr ⟨l,sourceField,targetField⟩)⟩

open CastExtension

private def EmptyOrder (p q : MonoTy) := ∀ d, Accepts CastTable.empty q d →
  Accepts CastTable.empty p d

private def EmptyPairs (p q : RecordTy Empty .producer) :=
  ∀ label target, fieldAt q label = some target →
    ∃ source, fieldAt p label = some source ∧ EmptyOrder source target

private theorem accepts_singleton_if_field {record : RecordTy Empty .producer} {l : Nat}
    {p : MonoTy} {d : Demand} (visible : fieldAt record l = some p)
    (data : Accepts CastTable.empty p d) :
    Accepts CastTable.empty (.record record) (.record (.cons l d .nil)) := by
  apply (RecordOrder.record_acceptance _ _ _).mpr
  intro label ty found
  by_cases eq : l = label
  · subst label
    have same : d = ty := by simpa [fieldAt] using found
    subst ty
    exact ⟨p,visible,data⟩
  · simp [fieldAt,eq] at found

private theorem empty_pairs_accepts {p q : RecordTy Empty .producer} (cmp : EmptyPairs p q)
    (d : Demand) (target : Accepts CastTable.empty (.record q) d) :
    Accepts CastTable.empty (.record p) d := by
  cases d with
  | param x => exact nomatch x
  | any => exact FunctionOrder.acceptsAny _ _
  | never => exact False.elim (target 0 .int True.intro)
  | int => exact False.elim (target 0 .int (Or.inl rfl))
  | bool => exact False.elim (target 0 .bool (Or.inl rfl))
  | unit => exact False.elim (target 0 .unit (Or.inl rfl))
  | nominal f => exact False.elim (target 0 (.nominal f) (Or.inl rfl))
  | arrow input output =>
    exact False.elim (target 0 (.call .never .trivial) ⟨True.intro,triv CastTable.empty 0 output⟩)
  | inter l r =>
    obtain ⟨a,b⟩ := (Order.accepts_inter_iff _ _ _ _).mp target
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨empty_pairs_accepts cmp l a,empty_pairs_accepts cmp r b⟩
  | record demand =>
    apply (RecordOrder.record_acceptance _ _ _).mpr
    intro label need visible
    obtain ⟨ready,read,ok⟩ := (RecordOrder.record_acceptance _ _ _).mp target label need visible
    obtain ⟨source,found,included⟩ := cmp label ready read
    exact ⟨source,found,included need ok⟩
termination_by sizeOf d

/-- Empty-table producer order decomposes exactly on first-visible
record fields, without promoting consequence to the all-cast order. -/
theorem empty_record_iff (p q : RecordTy Empty .producer) :
    EmptyOrder (.record p) (.record q) ↔ EmptyPairs p q := by
  refine ⟨?_,fun fields => empty_pairs_accepts fields⟩
  intro cmp l payload atQ
  have existsSource := cmp (.record (.cons l .any .nil))
    (accepts_singleton_if_field atQ (FunctionOrder.acceptsAny _ _))
  obtain ⟨x,atP,_⟩ := (RecordOrder.record_acceptance _ _ _).mp existsSource
    l .any (by simp [fieldAt])
  refine ⟨x,atP,?_⟩
  intro d accepted
  have whole := cmp (.record (.cons l d .nil)) (accepts_singleton_if_field atQ accepted)
  obtain ⟨y,here,ok⟩ := (RecordOrder.record_acceptance _ _ _).mp whole l d (by simp [fieldAt])
  rw [atP] at here
  cases here
  exact ok


def projection {n : Nat} : Fact n → List (Fact n)
  | .below (.record x) (.record y) => (fieldPairs x y).map (fun (s,t) => .below s t)
  | .emptyBelow (.record x) (.record y) => (fieldPairs x y).map (fun (s,t) => .emptyBelow s t)
  | .accepts (.record x) (.record y) => (fieldPairs x y).map (fun (s,t) => .accepts s t)
  | _ => []

theorem record_below_exact {n : Nat} (a : Assignment n)
    (source target : RecordTy (Fin n) .producer) :
    (Fact.below (.record source) (.record target)).holds a ↔
      missingVisible source target = false ∧ Model (projection (.below (.record source) (.record target))) a := by
  change Subtype (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [ExactRecord.subtype_iff]
  change (∀ l t, CastExtension.fieldAt (target.subst a) l = some t →
    ∃ s, CastExtension.fieldAt (source.subst a) l = some s ∧ Subtype s t) ↔ _
  rw [field_semantics a source target Subtype]
  simp only [projection, Model, List.forall_mem_map]
  rfl

theorem record_accepts_exact {n : Nat} (a : Assignment n)
    (source : RecordTy (Fin n) .producer) (target : RecordTy (Fin n) .demand) :
    (Fact.accepts (.record source) (.record target)).holds a ↔
      missingVisible source target = false ∧ Model (projection (.accepts (.record source) (.record target))) a := by
  change Accepts CastTable.empty (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [RecordOrder.record_acceptance,field_semantics a source target (Accepts CastTable.empty)]
  simp only [projection, Model, List.forall_mem_map]
  rfl

theorem record_empty_below_exact {n : Nat} (a : Assignment n)
    (source target : RecordTy (Fin n) .producer) :
    (Fact.emptyBelow (.record source) (.record target)).holds a ↔
      missingVisible source target = false ∧ Model (projection (.emptyBelow (.record source) (.record target))) a := by
  change EmptyOrder (.record (source.subst a)) (.record (target.subst a)) ↔ _
  rw [empty_record_iff]
  change (∀ l t, CastExtension.fieldAt (target.subst a) l = some t →
    ∃ s, CastExtension.fieldAt (source.subst a) l = some s ∧ EmptyOrder s t) ↔ _
  rw [field_semantics a source target EmptyOrder]
  simp only [projection,Model,List.forall_mem_map]
  rfl

theorem projection_sound {n : Nat} (a : Assignment n) {f : Fact n} (valid : f.holds a) :
    Model (projection f) a := by
  unfold projection
  split
  · exact (record_below_exact a _ _).mp valid |>.2
  · exact (record_empty_below_exact a _ _).mp valid |>.2
  · exact (record_accepts_exact a _ _).mp valid |>.2
  · intro _ absent; cases absent

theorem projection_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} (input : Supported xs f) (mem : k ∈ projection f) : Supported xs k := by
  have left := stable _ input.1
  have right := stable _ input.2
  unfold projection at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    obtain ⟨⟨s,t⟩,seen,rfl⟩ := List.mem_map.mp mem
    obtain ⟨l,one,two⟩ := (fieldPairs_mem _ _ s t).mp seen
    exact ⟨left (field_supported _ l _ one),right (field_supported _ l _ two)⟩

theorem domain_into_accepted (arg : MonoTy) {i j : Demand}
    (edge : ArrowOrderExact.DomainOrder i j) (fits : Accepts CastTable.empty arg j) :
    Accepts CastTable.empty arg i := by
  have check := edge CastTable.empty arg
    (FunctionOrder.arrow_accepts_intro _ _ _ _ _ fits (FunctionOrder.acceptsAny _ _))
  intro k q need
  exact (check (k+1) (.call arg .trivial) ⟨fun _ h => h,True.intro⟩).1 q need

/-- All-cast subtyping implies the empty-table version, but the converse
is not used. In particular the coherence bridge yields only empty order. -/
def restrictToEmpty {n : Nat} : Fact n → List (Fact n)
  | .below x y => [.emptyBelow x y]
  | .domain x y => [.emptyDomain x y]
  | _ => []

theorem restrict_sound {n : Nat} (a : Assignment n) {f : Fact n} (valid : f.holds a) :
    Model (restrictToEmpty f) a := by
  intro k mem
  unfold restrictToEmpty at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst k
    exact valid CastTable.empty
  · simp only [List.mem_singleton] at mem
    subst k
    exact fun arg h => domain_into_accepted arg valid h
  · cases mem

theorem restrict_support {n : Nat} {xs : List (Part n)} {f k : Fact n}
    (input : Supported xs f) (mem : k ∈ restrictToEmpty f) : Supported xs k := by
  unfold restrictToEmpty at mem
  split at mem
  · simp only [List.mem_singleton] at mem
    subst k
    exact input
  · simp only [List.mem_singleton] at mem
    subst k
    exact input
  · cases mem


/-- An empty-table producer comparison entails pointwise inclusion, by
reading the exact rigid mirror of its right side. -/
private theorem empty_order_observations {x y : MonoTy}
    (h : ∀ d, Accepts CastTable.empty y d → Accepts CastTable.empty x d)
    (k : Nat) (q : Probe) (seen : q.holdsAt CastTable.empty k y) :
    q.holdsAt CastTable.empty k x := by
  let mirror := ProjectionGraph.SignedPaths.ClosedCallDomain.normalize y
  have exactView (j : Nat) (o : Probe) :
      o.holdsAt CastTable.empty j y ↔ o.holdsAt CastTable.empty j (mirror.ty .demand) :=
    (ProjectionGraph.SignedPaths.ClosedCallDomain.normalize_observations y j o).trans
      (mirror.paired CastTable.empty j o)
  exact h _ (fun j o observed => (exactView j o).mpr observed) k q ((exactView k q).mp seen)

private theorem empty_never_call (formal : Demand) (output : MonoTy) (k : Nat) (q : Probe) :
    q.holdsAt CastTable.empty k output →
      Probe.holdsAt CastTable.empty k (.arrow formal output : MonoTy) (.call .never q) := by
  cases k with
  | zero => exact fun seen => ⟨True.intro,seen⟩
  | succ k => exact fun seen => ⟨fun probe _ => FunctionOrder.neverProbe _ _ probe,seen⟩

private theorem pure_any_observation {p : Polarity} (x : Ty Empty p) (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k (.any : Demand) q →
      Probe.holdsAt CastTable.empty k x q := by
  cases k <;> cases q <;> intro h <;> first | exact CastExtension.triv _ _ _ | cases h

private theorem accepts_call_arg_only (p x : MonoTy) (d : Demand)
    (h : Accepts CastTable.empty p (.arrow x d)) :
    Accepts CastTable.empty p (.arrow x .any) := by
  intro k q seen
  apply h k q
  cases k with
  | zero =>
    cases q with
    | call arg out => exact ⟨seen.1,pure_any_observation d 0 out seen.2⟩
    | _ => exact seen
  | succ k =>
    cases q with
    | call arg out => exact ⟨seen.1,pure_any_observation d (k+1) out seen.2⟩
    | _ => exact seen

/-- Propagate facts about the argument and result positions of every
written arrow, regardless of the source construct generating the row. -/
private def callableStructural {n : Nat} : Fact n → List (Fact n)
  | .emptyBelow s (.arrow _ out) => [.callOutput s out]
  | .accepts s (.arrow x _) => [.callArgument s x]
  | .callArgument (.arrow formal _) x => [.accepts x formal]
  | .callOutput (.arrow _ out) t => [.emptyBelow out t]
  | _ => []

private theorem callable_structural_sound {n : Nat} (a : Assignment n) {f : Fact n}
    (ok : f.holds a) : Model (callableStructural f) a := by
  intro derived mem
  unfold callableStructural at mem
  split at mem
  all_goals try (exact False.elim (List.not_mem_nil mem))
  all_goals simp only [List.mem_singleton] at mem
  all_goals subst derived
  · exact fun k q seen => empty_order_observations ok k _ (empty_never_call _ _ k q seen)
  · exact accepts_call_arg_only _ _ _ ok
  · exact (GraphDemandStructure.arrow_acceptance _ _ _ _).mp ok |>.1
  · intro demand fits k q required
    have seen := ok k q (fits k q required)
    cases k <;> exact seen.2

private theorem callable_structural_support {n : Nat} (xs : List (Part n)) (closed : Stable xs)
    {f derived : Fact n} (original : Supported xs f)
    (mem : derived ∈ callableStructural f) : Supported xs derived := by
  have left := closed _ original.1
  have right := closed _ original.2
  unfold callableStructural at mem
  split at mem
  all_goals try (exact False.elim (List.not_mem_nil mem))
  all_goals simp only [List.mem_singleton] at mem
  all_goals subst derived
  · exact ⟨original.1,right (by simp [Fact.right,Part.children,direct,pack])⟩
  · exact ⟨original.1,right (by simp [Fact.right,Part.children,direct,pack,Polarity.flip])⟩
  · exact ⟨original.2,left (by simp [Fact.left,Fact.right,Part.children,direct,pack,Polarity.flip])⟩
  · exact ⟨left (by simp [Fact.left,Part.children,direct,pack]),original.2⟩

def structural {n : Nat} (f : Fact n) : List (Fact n) :=
  (split f).getD [] ++ projection f ++ restrictToEmpty f ++ callableStructural f

theorem structural_sound {n : Nat} (a : Assignment n) {f : Fact n} (h : f.holds a) :
    Model (structural f) a := by
  intro k mem
  rcases List.mem_append.mp mem with up | callable
  · rcases List.mem_append.mp up with harder | restricted
    · rcases List.mem_append.mp harder with expanded | projected
      · cases result : split f with
        | none => simp [result] at expanded
        | some rows => exact (split_exact a result).mp h _ (by simpa [result] using expanded)
      · exact projection_sound a h k projected
    · exact restrict_sound a h k restricted
  · exact callable_structural_sound a h k callable

theorem structural_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    {f k : Fact n} (input : Supported xs f) (mem : k ∈ structural f) : Supported xs k := by
  rcases List.mem_append.mp mem with up | callable
  · rcases List.mem_append.mp up with harder | restricted
    · rcases List.mem_append.mp harder with expanded | projected
      · cases result : split f with
        | none => simp [result] at expanded
        | some rows => exact split_support xs stable input result (by simpa [result] using expanded)
      · exact projection_support xs stable input projected
    · exact restrict_support input restricted
  · exact callable_structural_support xs stable input callable

/-- Compose matching ends. Domain implication runs backwards when used to
check a supplied argument, but composes forwards with another domain order. -/
def compose {n : Nat} : Fact n → Fact n → List (Fact n)
  | .below p q,.below r t => if q = r then [.below p t] else []
  | .emptyBelow p q,.emptyBelow r t => if q = r then [.emptyBelow p t] else []
  | .emptyBelow p q,.accepts r t => if q = r then [.accepts p t] else []
  | .accepts p d,.observes e q => if d = e then [.emptyBelow p q,.atomicFrom p q] else []
  | .atomicFrom p q,.below r t => if q = r then [.atomicFrom p t] else []
  | .below p q,.atomicFrom r t => if q = r then [.atomicFrom p t] else []
  | .domain p q,.domain r t => if q = r then [.domain p t] else []
  | .emptyDomain p q,.emptyDomain r t => if q = r then [.emptyDomain p t] else []
  | .emptyDomain i j,.accepts p d => if j = d then [.accepts p i] else []
  | _,_ => []

theorem compose_sound {n : Nat} (a : Assignment n) {f g k : Fact n}
    (left : f.holds a) (right : g.holds a) (mem : k ∈ compose f g) : k.holds a := by
  unfold compose at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    split at mem
    next same =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      first | (rcases mem with rfl | rfl) | subst k
      all_goals subst_vars
      all_goals first
      | exact Order.subtype_trans left right
      | exact fun d strong => left d (right d strong)
      | exact left _ right
      | exact fun d wanted k probe obs => left k probe (right CastTable.empty k probe (wanted k probe obs))
      | exact ⟨_,left,fun c depth head got => right c depth (headProbe head) got⟩
      | (obtain ⟨d,accepts,coherent⟩ := left
         exact ⟨d,accepts,fun c k h test => coherent c k h (subtype_keeps_head right c k h test)⟩)
      | (obtain ⟨d,accepts,coherent⟩ := right
         exact ⟨d,left CastTable.empty d accepts,coherent⟩)
      | exact fun c arg accepts => left c arg (right c arg accepts)
      | exact fun arg accepts => left arg (right arg accepts)
      | exact left _ right
    next no => cases mem

theorem compose_support {n : Nat} {xs : List (Part n)} {f g k : Fact n}
    (l : Supported xs f) (r : Supported xs g) (mem : k ∈ compose f g) : Supported xs k := by
  unfold compose at mem
  split at mem
  all_goals try (cases mem)
  all_goals
    split at mem
    next _ =>
      simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
      first | (rcases mem with rfl | rfl) | subst k
      all_goals first | exact ⟨l.1,r.2⟩ | exact ⟨r.1,l.1⟩
    next _ => cases mem


private def composeCallable {n : Nat} : Fact n → Fact n → List (Fact n)
  | .emptyBelow s (.arrow i _), .accepts x d =>
    if (show Ty (Fin n) .demand from i) = d then [.callArgument s x] else []
  | .emptyBelow s t, .callArgument u x =>
    if t = u then [.callArgument s x] else []
  | .emptyBelow s t, .callOutput u out =>
    if t = u then [.callOutput s out] else []
  | .callOutput s t, .emptyBelow u out =>
    if t = u then [.callOutput s out] else []
  | _,_ => []

private theorem compose_callable_sound {n : Nat} (a : Assignment n) {f g derived : Fact n}
    (left : f.holds a) (right : g.holds a) (found : derived ∈ composeCallable f g) :
    derived.holds a := by
  unfold composeCallable at found
  split at found
  all_goals try (exact False.elim (List.not_mem_nil found))
  all_goals
    split at found
    next eq =>
      simp only [List.mem_singleton] at found
      subst derived
      subst_vars
      first
        | exact left _ (FunctionOrder.arrow_accepts_intro _ _ _ _ _ right (FunctionOrder.acceptsAny _ _))
        | exact left _ right
        | exact fun k q h => empty_order_observations left k _ (right k q h)
        | exact fun k q h => left k q (empty_order_observations right k q h)
    next bad => cases found

private theorem compose_callable_support {n : Nat} {xs : List (Part n)} {f g derived : Fact n}
    (left : Supported xs f) (right : Supported xs g) (found : derived ∈ composeCallable f g) :
    Supported xs derived := by
  unfold composeCallable at found
  split at found
  all_goals try (exact False.elim (List.not_mem_nil found))
  all_goals
    split at found
    next eq =>
      simp only [List.mem_singleton] at found
      subst derived
      subst_vars
      first | exact ⟨left.1,right.2⟩ | exact ⟨left.1,right.1⟩
    next bad => cases found

private def composeWritten {n : Nat} (f g : Fact n) : List (Fact n) :=
  compose f g ++ composeCallable f g

private theorem compose_written_sound {n : Nat} (a : Assignment n) {f g k : Fact n}
    (left : f.holds a) (right : g.holds a) (mem : k ∈ composeWritten f g) : k.holds a :=
  (List.mem_append.mp mem).elim (compose_sound a left right) (compose_callable_sound a left right)

private theorem compose_written_support {n : Nat} {xs : List (Part n)} {f g k : Fact n}
    (left : Supported xs f) (right : Supported xs g) (mem : k ∈ composeWritten f g) : Supported xs k :=
  (List.mem_append.mp mem).elim (compose_support left right) (compose_callable_support left right)

/-- The same exact decomposition is usable in both directions.
Missing record fields are diagnosed separately and are never reassembled. -/
def equivalence {n : Nat} : Fact n → Option (List (Fact n))
  | f@(.below (.record x) (.record y)) =>
    if missingVisible x y then none else some (projection f)
  | f@(.emptyBelow (.record x) (.record y)) =>
    if missingVisible x y then none else some (projection f)
  | f@(.accepts (.record x) (.record y)) =>
    if missingVisible x y then none else some (projection f)
  | f => split f

theorem equivalence_exact {n : Nat} (a : Assignment n) {f : Fact n} {rows : List (Fact n)}
    (read : equivalence f = some rows) : f.holds a ↔ Model rows a := by
  unfold equivalence at read
  split at read
  · split at read
    · contradiction
    · rename_i available
      cases read
      have ready : missingVisible _ _ = false := Bool.eq_false_iff.mpr available
      rw [record_below_exact a _ _,ready]
      simp
  · split at read
    · contradiction
    · rename_i available
      cases read
      have ready : missingVisible _ _ = false := Bool.eq_false_iff.mpr available
      rw [record_empty_below_exact a _ _,ready]
      simp
  · split at read
    · contradiction
    · rename_i available
      cases read
      have ready : missingVisible _ _ = false := Bool.eq_false_iff.mpr available
      rw [record_accepts_exact a _ _,ready]
      simp
  · exact split_exact a read

private def reassemble {n : Nat} (xs : List (Part n)) (rows : List (Fact n)) : List (Fact n) :=
  (catalog xs).filter fun f =>
    match equivalence f with
    | some pieces => pieces.all rows.contains
    | none => false

private theorem reassemble_iff {n : Nat} (xs : List (Part n)) (rows : List (Fact n)) (f : Fact n) :
    f ∈ reassemble xs rows ↔ f ∈ catalog xs ∧
      ∃ pieces, equivalence f = some pieces ∧ ∀ k ∈ pieces, k ∈ rows := by
  unfold reassemble
  rw [List.mem_filter]
  cases equivalence f
  · simp
  · simp [List.all_eq_true]

/-- All exact reductions may be run backwards on facts whose endpoints
are already written. The reverse is never applied to a one-way rule. -/
def propagation {n : Nat} (xs : List (Part n)) (rows : List (Fact n)) : List (Fact n) :=
  (rows.flatMap fun x => structural x ++ rows.flatMap (composeWritten x)) ++ reassemble xs rows

private theorem propagation_cases {n : Nat} {xs : List (Part n)} {rows : List (Fact n)} {k : Fact n}
    (mem : k ∈ propagation xs rows) :
    (∃ f ∈ rows, k ∈ structural f) ∨ (∃ f ∈ rows, ∃ g ∈ rows, k ∈ composeWritten f g) ∨
      (k ∈ catalog xs ∧ ∃ pieces, equivalence k = some pieces ∧ ∀ f ∈ pieces, f ∈ rows) := by
  rcases List.mem_append.mp mem with derived | rebuilt
  · obtain ⟨f,member,implied⟩ := List.mem_flatMap.mp derived
    rcases List.mem_append.mp implied with one | many
    · exact Or.inl ⟨f,member,one⟩
    · obtain ⟨g,inRows,implied⟩ := List.mem_flatMap.mp many
      exact Or.inr (Or.inl ⟨f,member,g,inRows,implied⟩)
  · exact Or.inr (Or.inr ((reassemble_iff _ _ _).mp rebuilt))

theorem propagation_sound {n : Nat} (a : Assignment n) (xs : List (Part n)) (rows : List (Fact n))
    (valid : Model rows a) : Model (propagation xs rows) a := by
  intro k mem
  rcases propagation_cases mem with ⟨f,here,fromSplit⟩ | ⟨f,here,g,there,derived⟩ | ⟨_,parts,read,found⟩
  · exact structural_sound a (valid _ here) _ fromSplit
  · exact compose_written_sound a (valid _ here) (valid _ there) derived
  · exact (equivalence_exact a read).mpr (fun f part => valid f (found f part))

theorem propagation_support {n : Nat} (xs : List (Part n)) (stable : Stable xs)
    (rows : List (Fact n)) (set : ∀ f ∈ rows, Supported xs f) :
    ∀ k ∈ propagation xs rows, Supported xs k := by
  intro k mem
  rcases propagation_cases mem with ⟨f,here,fromSplit⟩ | ⟨f,here,g,there,derived⟩ | ⟨written,_⟩
  · exact structural_support xs stable (set _ here) fromSplit
  · exact compose_written_support (set _ here) (set _ there) derived
  · exact (catalog_exact _ _).mp written

/-- Saturation implements the current general necessary rules. Its
result is not yet a satisfiability decision. -/
def saturate (s : Scheme) : List (Fact s.parameters) :=
  ConstraintWorklist.close (propagation (alphabet s)) (catalog (alphabet s)) (facts s)

theorem saturate_model_exact (s : Scheme) (a : Assignment s.parameters) :
    Model (saturate s) a ↔ Model (facts s) a := by
  constructor
  · intro closed f mem
    exact closed _ ((ConstraintWorklist.closed (propagation (alphabet s)) _ _).1 mem)
  · intro original
    exact ConstraintWorklist.preserves (propagation (alphabet s)) (catalog (alphabet s)) (facts s)
      (fun f => f.holds a) original (propagation_sound a _)

theorem saturate_is_closed (s : Scheme) :
    ∀ f ∈ propagation (alphabet s) (saturate s), f ∈ saturate s := by
  intro f derived
  have h := ConstraintWorklist.closed (propagation (alphabet s)) (catalog (alphabet s)) (facts s)
  have inputSupported : ∀ g ∈ saturate s, Supported (alphabet s) g := by
    intro g mem
    apply (catalog_exact _ _).mp
    rcases List.mem_append.mp (h.2.1 mem) with initial | later
    · exact every_fact_written s initial
    · exact later
  have cats := (catalog_exact _ _).mpr
    (propagation_support _ (alphabet_stable s) _ inputSupported f derived)
  exact h.2.2 f derived (List.mem_append_right _ cats)

theorem saturate_instance_exact (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ a : Assignment s.parameters, Model (saturate s) a ∧ s.body.subst a = t := by
  rw [instance_exact]
  simp only [saturate_model_exact]

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

open DemandContainment (Includes)

private theorem includes_cons {p : Polarity} (label : Nat)
    {x y : Ty Empty p} {xs ys : RecordTy Empty p}
    (first : Includes x y) (rest : Includes (.record xs) (.record ys)) :
    Includes (.record (.cons label x xs)) (.record (.cons label y ys)) := by
  intro c k probe given
  cases probe
  case field wanted test =>
    obtain ⟨t,loc,seen⟩ := (CastExtension.holds_field _ _ _ _ _).mp given
    by_cases same : label = wanted
    · subst wanted
      simp [CastExtension.fieldAt] at loc
      subst t
      apply (CastExtension.holds_field _ _ _ _ _).mpr
      exact ⟨y,by simp [CastExtension.fieldAt], first c k test seen⟩
    · have inOld : CastExtension.fieldAt xs wanted = some t := by
        simpa [CastExtension.fieldAt,same] using loc
      have prior := (CastExtension.holds_field _ _ _ _ _).mpr ⟨t,inOld,seen⟩
      obtain ⟨u,atNew,got⟩ := (CastExtension.holds_field _ _ _ _ _).mp (rest c k _ prior)
      exact (CastExtension.holds_field _ _ _ _ _).mpr
        ⟨u,by simpa [CastExtension.fieldAt,same] using atNew,got⟩
  all_goals cases k <;> exact given

private def OrderedView {n : Nat} (a b : Assignment n) {p : Polarity} (t : Ty (Fin n) p) : Prop :=
  match p with
  | .producer => Includes (t.subst a) (t.subst b)
  | .demand => Includes (t.subst b) (t.subst a)

/-- Substituting more informative producer views and less demanding
requirement views changes every written type monotonically in its sign.
The domain case reverses both inclusion and polarity. -/
theorem signed_substitution {n : Nat} (a b : Assignment n)
    (pos : ∀ i, Includes (a .producer i) (b .producer i))
    (neg : ∀ i, Includes (b .demand i) (a .demand i))
    {p : Polarity} (t : Ty (Fin n) p) : OrderedView a b t := by
  apply Ty.rec
    (motive_1 := fun _ ty => OrderedView a b ty)
    (motive_2 := fun _ fs => OrderedView a b (.record fs)) (t := t)
  case param =>
    intro p i
    cases p
    · exact pos i
    · exact neg i
  case int | bool | unit | never | any =>
    intro p
    cases p <;> exact fun _ _ _ given => given
  case nominal =>
    intro p family
    cases p <;> exact fun _ _ _ given => given
  case arrow =>
    intro p i o input output
    cases p <;> exact DemandContainment.arrows input output
  case union =>
    intro x y lx ry c k q seen
    obtain ⟨l,r⟩ := (DemandContainment.union_probe _ _ _ _ _).mp seen
    exact (DemandContainment.union_probe _ _ _ _ _).mpr ⟨lx c k q l,ry c k q r⟩
  case inter =>
    intro x y lx ry c k q seen
    rcases (Order.demand_inter_probes c _ _ k q).mp seen with l | r
    · exact (Order.demand_inter_probes c _ _ k q).mpr (.inl (lx c k q l))
    · exact (Order.demand_inter_probes c _ _ k q).mpr (.inr (ry c k q r))
  case record => intro p fields ih; exact ih
  case nil => intro p; cases p <;> exact fun _ _ _ given => given
  case cons =>
    intro p label x tail head rest
    cases p <;> exact includes_cons label head rest

def mostProducer {n : Nat} : Assignment n
  | .producer,_ => .never
  | .demand,_ => .any

def leastProducer {n : Nat} : Assignment n
  | .producer,_ => .any
  | .demand,_ => .never

private theorem any_has_least_observations {p : Polarity} (t : Ty Empty p) :
    Includes .any t := by
  intro c k q given
  cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction

theorem most_view {n : Nat} (a : Assignment n) {p : Polarity} (t : Ty (Fin n) p) :
    OrderedView a mostProducer t :=
  signed_substitution a mostProducer (fun _ c k q _ => FunctionOrder.neverProbe c k q)
    (fun i => any_has_least_observations (a .demand i)) t

theorem least_view {n : Nat} (a : Assignment n) {p : Polarity} (t : Ty (Fin n) p) :
    OrderedView leastProducer a t :=
  signed_substitution leastProducer a (fun i => any_has_least_observations (a .producer i))
    (fun _ c k q _ => FunctionOrder.neverProbe c k q) t

theorem extreme_below {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .producer)
    (held : (Fact.below p q).holds a) :
    Subtype (p.subst mostProducer) (q.subst leastProducer) :=
  Order.subtype_trans (FunctionOrder.subtype_of_probes (most_view a p))
    (Order.subtype_trans held (FunctionOrder.subtype_of_probes (least_view a q)))

theorem extreme_accepts {n : Nat} (a : Assignment n)
    (p : Ty (Fin n) .producer) (q : Ty (Fin n) .demand) (held : (Fact.accepts p q).holds a) :
    Accepts CastTable.empty (p.subst mostProducer) (q.subst mostProducer) := by
  intro k probe observed
  exact most_view a p CastTable.empty k probe (held k probe (most_view a q CastTable.empty k probe observed))

theorem extreme_empty_below {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .producer)
    (held : (Fact.emptyBelow p q).holds a) (d : Demand)
    (known : Accepts CastTable.empty (q.subst leastProducer) d) :
    Accepts CastTable.empty (p.subst mostProducer) d := by
  intro k probe observed
  have passed := held d (fun i probe required => least_view a q CastTable.empty i probe (known i probe required))
  exact most_view a p CastTable.empty k probe (passed k probe observed)

theorem extreme_empty_domain {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .demand)
    (held : (Fact.emptyDomain p q).holds a) (arg : MonoTy)
    (known : Accepts CastTable.empty arg (q.subst leastProducer)) :
    Accepts CastTable.empty arg (p.subst mostProducer) := by
  intro k probe obs
  have source := held arg (fun i r required => known i r (least_view a q CastTable.empty i r required))
  exact source k probe (most_view a p CastTable.empty k probe obs)

theorem extreme_atomic_from {n : Nat} (a : Assignment n) (p q : Ty (Fin n) .producer)
    (okay : (Fact.atomicFrom p q).holds a) :
    (atomicDemand (p.subst mostProducer) (q.subst leastProducer)).isSome = true := by
  obtain ⟨req,accepts,agree⟩ := okay
  apply atomic_demand_complete
  refine ⟨req,?_,?_⟩
  · intro k probe h
    exact most_view a p CastTable.empty k probe (accepts k probe h)
  · intro c k h seen
    exact agree c k h (least_view a q c k _ seen)

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

private theorem closed_below_negative (s t : MonoTy)
    (no : RecordDecision.check s t = some false) : ¬ Subtype s t := by
  by_cases within : RecordDecision.supported t = true
  · intro sub
    have ok := (RecordDecision.check_exact s t within).mpr sub
    rw [no] at ok
    contradiction
  · have outside : ¬ RecordDecision.rawSupported (ArrowUnion.prepare t) = true := within
    simp [RecordDecision.check,outside] at no

private def missingRecord {n : Nat} {q : Polarity} (x : Ty (Fin n) .producer)
    (y : Ty (Fin n) q) : Bool :=
  match x,y with
  | .record source,.record target => missingVisible source target
  | _,_ => false

/-- Test necessary extremal restrictions without assigning these extreme
types to the original variables. Failure to find a conflict is inconclusive. -/
def blocks {n : Nat} : Fact n → Bool
  | .below x y =>
    missingRecord x y ||
      RecordDecision.check (x.subst mostProducer) (y.subst leastProducer) == some false
  | .accepts x y =>
    missingRecord x y || !GroundCheck.accepts (x.subst mostProducer) (y.subst mostProducer)
  | .emptyBelow x y =>
    let target := y.subst leastProducer
    let witness := PolarView.demandView target
    GroundCheck.accepts target witness && !GroundCheck.accepts (x.subst mostProducer) witness
  | .emptyDomain x y =>
    let target := y.subst leastProducer
    let witness := PolarView.producerView target
    GroundCheck.accepts witness target && !GroundCheck.accepts witness (x.subst mostProducer)
  | .atomicFrom x y => !(atomicDemand (x.subst mostProducer) (y.subst leastProducer)).isSome
  | _ => false

private theorem missing_subtype {n : Nat} (a : Assignment n)
    {x y : Ty (Fin n) .producer} (absent : missingRecord x y = true) :
    ¬ (Fact.below x y).holds a := by
  unfold missingRecord at absent
  split at absent
  · intro valid
    have no := (record_below_exact a _ _).mp valid |>.1
    rw [no] at absent
    contradiction
  · contradiction

private theorem missing_accepts {n : Nat} (a : Assignment n)
    {x : Ty (Fin n) .producer} {y : Ty (Fin n) .demand} (absent : missingRecord x y = true) :
    ¬ (Fact.accepts x y).holds a := by
  unfold missingRecord at absent
  split at absent
  · intro valid
    have no := (record_accepts_exact a _ _).mp valid |>.1
    rw [no] at absent
    contradiction
  · contradiction

theorem blocks_sound {n : Nat} (a : Assignment n) {f : Fact n} (hit : blocks f = true) :
    ¬ f.holds a := by
  unfold blocks at hit
  split at hit
  · rename_i x y
    rcases Bool.or_eq_true_iff.mp hit with missing | incompatible
    · exact missing_subtype a missing
    · exact fun h => closed_below_negative _ _ (eq_of_beq incompatible) (extreme_below a x y h)
  · rename_i x y
    rcases Bool.or_eq_true_iff.mp hit with missing | incompatible
    · exact missing_accepts a missing
    · intro h
      have yes := (GroundCheck.accepts_iff _ _).mpr (extreme_accepts a x y h)
      simp [yes] at incompatible
  · rename_i x y
    obtain ⟨target,source⟩ := Bool.and_eq_true_iff.mp hit
    intro h
    have yes := (GroundCheck.accepts_iff _ _).mpr
      (extreme_empty_below a x y h _ ((GroundCheck.accepts_iff _ _).mp target))
    simp [yes] at source
  · rename_i x y
    obtain ⟨target,source⟩ := Bool.and_eq_true_iff.mp hit
    intro h
    have yes := (GroundCheck.accepts_iff _ _).mpr
      (extreme_empty_domain a x y h _ ((GroundCheck.accepts_iff _ _).mp target))
    simp [yes] at source
  · rename_i x y
    intro model
    simp [extreme_atomic_from a x y model] at hit
  · contradiction

private def orDemand : Option Demand → Option Demand → Option Demand
  | none,r => r
  | l,none => l
  | some a,some b => some (.inter a b)

/-- Project the observations of a demand to its first-visible field.
If two conjuncts expose the same label, their observations are combined. -/
def demandField {p : Polarity} (t : Ty Empty p) (label : Nat) : Option Demand :=
  match t with
  | .never => some .never
  | .record fs =>
    match p with
    | .demand => CastExtension.fieldAt fs label
    | .producer => none
  | .inter l r => orDemand (demandField l label) (demandField r label)
  | _ => none
termination_by structural t

private def observed {p : Polarity} (casts : CastTable) (k : Nat) (test : Probe) :
    Option (Ty Empty p) → Prop
  | none => False
  | some x => Probe.holdsAt casts k x test

theorem demand_field_exact (casts : CastTable) (k : Nat) (d : Demand) (label : Nat) (test : Probe) :
    Probe.holdsAt casts k d (.field label test) ↔ observed casts k test (demandField d label) := by
  cases d with
  | param x => exact nomatch x
  | never =>
    exact ⟨fun _ => FunctionOrder.neverProbe _ _ _,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | record r =>
    rw [CastExtension.holds_field]
    change (∃ x, CastExtension.fieldAt r label = some x ∧ Probe.holdsAt casts k x test) ↔
      observed casts k test (CastExtension.fieldAt r label)
    cases CastExtension.fieldAt r label <;> simp [observed]
  | inter l r =>
    rw [Order.demand_inter_probes,demand_field_exact casts k l label test,demand_field_exact casts k r label test]
    change _ ↔ observed _ _ _ (orDemand (demandField l label) (demandField r label))
    cases demandField l label <;> cases demandField r label <;>
      simp [orDemand,observed,Order.demand_inter_probes]
  | _ => cases k <;> rfl
termination_by sizeOf d

def fieldProbe : List Nat → Probe → Probe
  | [],test => test
  | label::rest,test => .field label (fieldProbe rest test)

def demandPath : List Nat → Demand → Option Demand
  | [],d => some d
  | label::rest,d => (demandField d label).bind (demandPath rest)

theorem demand_path_exact (casts : CastTable) (k : Nat) (path : List Nat) (d : Demand) (test : Probe) :
    Probe.holdsAt casts k d (fieldProbe path test) ↔ observed casts k test (demandPath path d) := by
  induction path generalizing d with
  | nil => rfl
  | cons l rest ih =>
    change Probe.holdsAt casts k d (.field l (fieldProbe rest test)) ↔ _
    rw [demand_field_exact]
    cases found : demandField d l with
    | none => simp [demandPath,found,observed]
    | some t => simpa [demandPath,found,observed] using ih t

/-- Atomic provenance commutes with projection through any finite path
of written record fields, not just one field. -/
theorem demand_path_atomic_basis (c : CastTable) (k : Nat) (d : Demand)
    (path : List Nat) (h : Head) :
    Probe.holdsAt c k d (fieldProbe path (headProbe h)) ↔
      ∃ base, Probe.holdsAt CastTable.empty k d (fieldProbe path (headProbe base)) ∧
        (base = h ∨ c base h) := by
  cases found : demandPath path d with
  | none =>
    constructor
    · intro cast
      have no := (demand_path_exact c k path d _).mp cast
      simp [found,observed] at no
    · rintro ⟨head,read,_⟩
      have no := (demand_path_exact CastTable.empty k path d _).mp read
      simp [found,observed] at no
  | some atPath =>
    constructor
    · intro cast
      have seen : Probe.holdsAt c k atPath (headProbe h) := by
        simpa [found,observed] using (demand_path_exact c k path d _).mp cast
      obtain ⟨origin,read,rel⟩ := (demand_atomic_basis c k atPath h).mp seen
      exact ⟨origin,(demand_path_exact CastTable.empty k path d _).mpr
        (by simpa [found,observed] using read),rel⟩
    · rintro ⟨head,origin,rel⟩
      have seen : Probe.holdsAt CastTable.empty k atPath (headProbe head) := by
        simpa [found,observed] using (demand_path_exact CastTable.empty k path d _).mp origin
      have cast := (demand_atomic_basis c k atPath h).mpr ⟨head,seen,rel⟩
      exact (demand_path_exact c k path d _).mpr (by simpa [found,observed] using cast)

private def andProducer (left right : Option MonoTy) : Option MonoTy := do
  let l ← left
  let r ← right
  some (.union l r)

def producerField {p : Polarity} (t : Ty Empty p) (label : Nat) : Option MonoTy :=
  match t with
  | .never => some .never
  | .record fs =>
    match p with
    | .demand => none
    | .producer => CastExtension.fieldAt fs label
  | .union l r => andProducer (producerField l label) (producerField r label)
  | _ => none
termination_by structural t

theorem producer_field_exact (casts : CastTable) (k : Nat) (t : MonoTy)
    (label : Nat) (test : Probe) :
    Probe.holdsAt casts k t (.field label test) ↔ observed casts k test (producerField t label) := by
  cases t with
  | param x => exact nomatch x
  | never => exact ⟨fun _ => FunctionOrder.neverProbe _ _ _,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | record r =>
    rw [CastExtension.holds_field]
    change (∃ x, CastExtension.fieldAt r label = some x ∧ Probe.holdsAt casts k x test) ↔
      observed casts k test (CastExtension.fieldAt r label)
    cases CastExtension.fieldAt r label <;> simp [observed]
  | union l r =>
    rw [DemandContainment.union_probe,producer_field_exact casts k l label test,
      producer_field_exact casts k r label test]
    change _ ↔ observed _ _ _ (andProducer (producerField l label) (producerField r label))
    cases producerField l label <;> cases producerField r label <;>
      simp [observed,andProducer,DemandContainment.union_probe]
  | _ => cases k <;> rfl
termination_by sizeOf t

private def fitsProjected (c : CastTable) (d : Demand) : Option MonoTy → Prop
  | none => False
  | some p => Accepts c p d

theorem producer_field_acceptance (c : CastTable) (t : MonoTy) (label : Nat) (d : Demand) :
    Accepts c t (.record (.cons label d .nil)) ↔ fitsProjected c d (producerField t label) := by
  cases t with
  | param x => exact nomatch x
  | never =>
    exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => Order.never_accepts_all_demands _ _⟩
  | record row =>
    rw [RecordOrder.record_acceptance]
    change _ ↔ fitsProjected c d (CastExtension.fieldAt row label)
    cases found : CastExtension.fieldAt row label with
    | none =>
      refine ⟨fun h => ?_,fun h => False.elim h⟩
      obtain ⟨someField,available,_⟩ := h label d (by simp [CastExtension.fieldAt])
      rw [found] at available
      contradiction
    | some t =>
      constructor
      · intro h
        obtain ⟨other,available,good⟩ := h label d (by simp [CastExtension.fieldAt])
        rw [found] at available
        cases available
        exact good
      · intro fits requested need requestedField
        by_cases same : label = requested
        · subst requested
          have equal : d = need := by simpa [CastExtension.fieldAt] using requestedField
          subst need
          exact ⟨t,found,fits⟩
        · simp [CastExtension.fieldAt,same] at requestedField
  | union l r =>
    rw [Order.accepts_union_iff,producer_field_acceptance c l label d,producer_field_acceptance c r label d]
    change _ ↔ fitsProjected c d (andProducer (producerField l label) (producerField r label))
    cases producerField l label <;> cases producerField r label <;>
      simp [fitsProjected,andProducer,Order.accepts_union_iff]
  | _ =>
    exact ⟨fun checked => checked 0 .records True.intro,fun no => False.elim no⟩
termination_by sizeOf t

def producerPath : List Nat → MonoTy → Option MonoTy
  | [],t => some t
  | label::rest,t => (producerField t label).bind (producerPath rest)

def wrappedDemand : List Nat → Demand → Demand
  | [],d => d
  | label::rest,d => .record (.cons label (wrappedDemand rest d) .nil)

theorem producer_path_exact (casts : CastTable) (k : Nat) (path : List Nat) (p : MonoTy) (test : Probe) :
    Probe.holdsAt casts k p (fieldProbe path test) ↔ observed casts k test (producerPath path p) := by
  induction path generalizing p with
  | nil => rfl
  | cons l rest ih =>
    change Probe.holdsAt casts k p (.field l (fieldProbe rest test)) ↔ _
    rw [producer_field_exact]
    cases found : producerField p l with
    | none => simp [producerPath,found,observed]
    | some t => simpa [producerPath,found,observed] using ih t

theorem producer_path_acceptance (casts : CastTable) (path : List Nat) (p : MonoTy) (test : Demand) :
    Accepts casts p (wrappedDemand path test) ↔ fitsProjected casts test (producerPath path p) := by
  induction path generalizing p with
  | nil => rfl
  | cons l rest ih =>
    change Accepts casts p (.record (.cons l (wrappedDemand rest test) .nil)) ↔ _
    rw [producer_field_acceptance]
    cases found : producerField p l with
    | none => simp [producerPath,found,fitsProjected]
    | some t => simpa [producerPath,found,fitsProjected] using ih t

theorem atomic_path_acceptance (casts : CastTable) (k : Nat) (path : List Nat)
    (p : MonoTy) (head : Head) :
    Accepts casts p (wrappedDemand path (headType .demand head)) ↔
      Probe.holdsAt casts k p (fieldProbe path (headProbe head)) := by
  rw [producer_path_acceptance,producer_path_exact]
  cases producerPath path p
  · rfl
  · exact atomic_acceptance_iff casts k _ head

theorem subtype_keeps_field_head {l r : MonoTy} (sub : Subtype l r)
    (c : CastTable) (k : Nat) (path : List Nat) (h : Head)
    (observedAt : Probe.holdsAt c k r (fieldProbe path (headProbe h))) :
    Probe.holdsAt c k l (fieldProbe path (headProbe h)) :=
  (atomic_path_acceptance c k path l h).mp (sub c _ ((atomic_path_acceptance c k path r h).mpr observedAt))

private def toDemandSlot {n : Nat} (i : Fin n) : Fact n → Option MonoTy
  | .accepts p (.param j) => if i = j then some (p.subst mostProducer) else none
  | _ => none

private def fromProducerSlot {n : Nat} (i : Fin n) : Fact n → Option MonoTy
  | .below (.param j) q => if i = j then some (q.subst leastProducer) else none
  | _ => none

private theorem to_slot_sound {n : Nat} (a : Assignment n) (i : Fin n)
    {f : Fact n} {p : MonoTy} (bef : toDemandSlot i f = some p) (good : f.holds a) :
    Accepts CastTable.empty p (a .demand i) := by
  unfold toDemandSlot at bef
  split at bef
  · rename_i supplied j
    split at bef
    · rename_i eq
      cases bef
      subst_vars
      intro k probe h
      exact most_view a supplied CastTable.empty k probe (good k probe h)
    · contradiction
  · contradiction

private theorem from_slot_path_sound {n : Nat} (a : Assignment n) (i : Fin n)
    {f : Fact n} {q : MonoTy} (aft : fromProducerSlot i f = some q) (good : f.holds a)
    (compatible : Intro.Compatible a) :
    ∀ c k path h, Probe.holdsAt c k q (fieldProbe path (headProbe h)) →
      Probe.holdsAt c k (a .demand i) (fieldProbe path (headProbe h)) := by
  unfold fromProducerSlot at aft
  split at aft
  · rename_i j q'
    split at aft
    · rename_i eq
      cases aft
      subst_vars
      intro c k path h seen
      exact compatible _ c k _ (subtype_keeps_field_head good c k path h (least_view a q' c k _ seen))
    · contradiction
  · contradiction

private def projectionOrAny (path : List Nat) (p : MonoTy) : MonoTy :=
  (producerPath path p).getD .any

private theorem any_has_no_head (c : CastTable) (k : Nat) (h : Head) :
    ¬ Probe.holdsAt c k (.any : MonoTy) (headProbe h) := by
  cases k <;> cases h <;> simp [headProbe,Probe.holdsAt,Probe.step]

private theorem projected_producer_head (c : CastTable) (k : Nat) (path : List Nat) (p : MonoTy)
    (h : Head) (atomic : Probe.holdsAt c k (projectionOrAny path p) (headProbe h)) :
    Probe.holdsAt c k p (fieldProbe path (headProbe h)) := by
  apply (producer_path_exact c k path p (headProbe h)).mpr
  cases read : producerPath path p with
  | none => exact False.elim (any_has_no_head c k h (by simpa [projectionOrAny,read] using atomic))
  | some t => simpa [projectionOrAny,read,observed] using atomic

private theorem projected_acceptance (path : List Nat) (p : MonoTy) (d wanted : Demand)
    (source : Accepts CastTable.empty p d) (read : demandPath path d = some wanted) :
    Accepts CastTable.empty (projectionOrAny path p) wanted := by
  intro k probe given
  have want := (demand_path_exact CastTable.empty k path d probe).mpr
    (by simpa [read,observed] using given)
  have has := (producer_path_exact CastTable.empty k path p probe).mp
    (source k (fieldProbe path probe) want)
  cases found : producerPath path p with
  | none => simp [found,observed] at has
  | some t => simpa [projectionOrAny,found,observed] using has

/-- Necessary fixed-path test for all lower inputs and upper producers
sharing a demand. No substitution is imposed on the original assignment. -/
theorem path_atomic_possible (path : List Nat) (lower upper : List MonoTy) (d : Demand)
    (take : ∀ p ∈ lower, Accepts CastTable.empty p d)
    (propagateHead : ∀ q ∈ upper, ∀ c k h,
      Probe.holdsAt c k q (fieldProbe path (headProbe h)) →
      Probe.holdsAt c k d (fieldProbe path (headProbe h))) :
    (atomicBounds (lower.map (projectionOrAny path)) (upper.map (projectionOrAny path))).isSome = true := by
  apply (atomic_bounds_exact _ _).mpr
  cases found : demandPath path d with
  | none =>
    refine ⟨.any,fun _ _ => FunctionOrder.acceptsAny _ _,?_⟩
    intro q used c k h has
    obtain ⟨original,member,rfl⟩ := List.mem_map.mp used
    have no := (demand_path_exact c k path d (headProbe h)).mp
      (propagateHead original member c k h (projected_producer_head c k path original h has))
    simp [found,observed] at no
  | some aimed =>
    refine ⟨aimed,?_,?_⟩
    · intro p used
      obtain ⟨original,member,rfl⟩ := List.mem_map.mp used
      exact projected_acceptance path original d aimed (take original member) found
    · intro q used c k h has
      obtain ⟨original,member,rfl⟩ := List.mem_map.mp used
      have yes := (demand_path_exact c k path d (headProbe h)).mp
        (propagateHead original member c k h (projected_producer_head c k path original h has))
      simpa [found,observed] using yes

def PathCoherent (d : Demand) (q : MonoTy) (path : List Nat) : Prop :=
  ∀ c k h, Probe.holdsAt c k q (fieldProbe path (headProbe h)) →
    Probe.holdsAt c k d (fieldProbe path (headProbe h))

private def pathActive (path : List Nat) (upper : List MonoTy) : Bool :=
  upper.any fun p => (producerHeads (projectionOrAny path p)).isSome

private theorem path_active_has_head {path : List Nat} {upper : List MonoTy}
    (active : pathActive path upper = true) :
    ∃ q ∈ upper, Probe.holdsAt (fun _ _ => True) 0 (projectionOrAny path q) (headProbe .int) := by
  obtain ⟨q,mem,has⟩ := List.any_eq_true.mp active
  cases basis : producerHeads (projectionOrAny path q) with
  | none => simp [basis] at has
  | some xs =>
    exact ⟨q,mem,(producer_heads_exact _ _ _ _).mpr ⟨xs,basis,fun _ _ => .inr True.intro⟩⟩

private theorem inactive_path_unobserved {path : List Nat} {upper : List MonoTy}
    (inactive : pathActive path upper = false) {q : MonoTy} (written : q ∈ upper)
    (c : CastTable) (k : Nat) (h : Head) :
    ¬ Probe.holdsAt c k q (fieldProbe path (headProbe h)) := by
  intro seen
  have obs := (producer_path_exact c k path q (headProbe h)).mp seen
  cases selected : producerPath path q with
  | none => simp [selected,observed] at obs
  | some t =>
    have atPath : Probe.holdsAt c k (projectionOrAny path q) (headProbe h) := by
      simpa [selected,observed,projectionOrAny] using obs
    obtain ⟨_,basis,_⟩ := (producer_heads_exact c k _ h).mp atPath
    have yes : pathActive path upper = true := List.any_eq_true.mpr ⟨q,written,by simp [basis]⟩
    rw [inactive] at yes
    contradiction

private theorem demandPath_wrapped (path : List Nat) (d : Demand) :
    demandPath path (wrappedDemand path d) = some d := by
  induction path with
  | nil => rfl
  | cons l rest ih =>
    simp [wrappedDemand,demandPath,demandField,CastExtension.fieldAt,ih]

private def onePathDemand (path : List Nat) (lower upper : List MonoTy) : Option Demand :=
  if pathActive path upper then
    (atomicBounds (lower.map (projectionOrAny path)) (upper.map (projectionOrAny path))).map (wrappedDemand path)
  else some .any

private theorem one_path_constructs {path : List Nat} {lower upper : List MonoTy} {out : Demand}
    (made : onePathDemand path lower upper = some out) :
    (∀ p ∈ lower, Accepts CastTable.empty p out) ∧ (∀ q ∈ upper, PathCoherent out q path) := by
  cases active : pathActive path upper with
  | false =>
    simp [onePathDemand,active] at made
    subst out
    exact ⟨fun _ _ => FunctionOrder.acceptsAny _ _,
      fun _ mem c k h actual => False.elim (inactive_path_unobserved active mem c k h actual)⟩
  | true =>
    cases answer : atomicBounds (lower.map (projectionOrAny path)) (upper.map (projectionOrAny path)) with
    | none => simp [onePathDemand,active,answer] at made
    | some d =>
      have wrapped : wrappedDemand path d = out := by simpa [onePathDemand,active,answer] using made
      subst out
      obtain ⟨accepted,coherent⟩ := meet_atomic_sound _ _ answer
      have supplies (p : MonoTy) (mem : p ∈ lower) : Accepts CastTable.empty (projectionOrAny path p) d :=
        (join_lower_exact _ _).mp accepted _ (List.mem_map.mpr ⟨p,mem,rfl⟩)
      have requires (q : MonoTy) (mem : q ∈ upper) : AtomCoherent d (projectionOrAny path q) :=
        coherent _ (List.mem_map.mpr ⟨q,mem,rfl⟩)
      refine ⟨?_,?_⟩
      · intro p mem
        apply (producer_path_acceptance CastTable.empty path p d).mpr
        cases atP : producerPath path p with
        | some t => simpa [atP,fitsProjected,projectionOrAny] using supplies p mem
        | none =>
          obtain ⟨q,qmem,visible⟩ := path_active_has_head active
          have needed := requires q qmem (fun _ _ => True) 0 .int visible
          obtain ⟨origin,source,_⟩ := (demand_atomic_basis (fun _ _ => True) 0 d .int).mp needed
          have impossible := supplies p mem 0 (headProbe origin) source
          exact False.elim (any_has_no_head _ 0 origin (by simpa [projectionOrAny,atP] using impossible))
      · intro q mem c k h shown
        have found := (producer_path_exact c k path q (headProbe h)).mp shown
        have target : Probe.holdsAt c k (projectionOrAny path q) (headProbe h) := by
          cases selection : producerPath path q with
          | none => simp [selection,observed] at found
          | some t => simpa [selection,observed,projectionOrAny] using found
        apply (demand_path_exact c k path (wrappedDemand path d) (headProbe h)).mpr
        simpa [demandPath_wrapped,observed] using (requires q mem c k h target)

private theorem one_path_complete (path : List Nat) (lower upper : List MonoTy) (d : Demand)
    (input : ∀ p ∈ lower, Accepts CastTable.empty p d)
    (cover : ∀ q ∈ upper, PathCoherent d q path) : (onePathDemand path lower upper).isSome = true := by
  cases active : pathActive path upper with
  | false => simp [onePathDemand,active]
  | true =>
    have exact := path_atomic_possible path lower upper d input cover
    cases output : atomicBounds (lower.map (projectionOrAny path)) (upper.map (projectionOrAny path)) <;>
      simp_all [onePathDemand]

/-- Construct one shared finite demand for all listed field paths and all
listed upper producers. Only terminal atomic observations are prescribed;
the result is never used to accept the original type scheme. -/
def fieldAtomicModel (lower upper : List MonoTy) : List (List Nat) → Option Demand
  | [] => some .any
  | p::rest => do
    let single ← onePathDemand p lower upper
    let remaining ← fieldAtomicModel lower upper rest
    some (.inter single remaining)

theorem field_atomic_model_constructs {lower upper : List MonoTy} {paths : List (List Nat)} {d : Demand}
    (computed : fieldAtomicModel lower upper paths = some d) :
    (∀ p ∈ lower, Accepts CastTable.empty p d) ∧
      (∀ path ∈ paths, ∀ q ∈ upper, PathCoherent d q path) := by
  induction paths generalizing d with
  | nil =>
    cases computed
    exact ⟨fun _ _ => FunctionOrder.acceptsAny _ _,
      fun _ impossible => False.elim (List.not_mem_nil impossible)⟩
  | cons path rest ih =>
    cases chosen : onePathDemand path lower upper <;> cases later : fieldAtomicModel lower upper rest <;>
      simp [fieldAtomicModel,chosen,later] at computed
    subst d
    obtain ⟨first,vis⟩ := one_path_constructs chosen
    obtain ⟨remaining,all⟩ := ih later
    refine ⟨fun p mem => (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨first _ mem,remaining _ mem⟩,?_⟩
    intro k inside q used casts depth h seen
    apply (Order.demand_inter_probes _ _ _ _ _).mpr
    rcases List.mem_cons.mp inside with rfl | old
    · exact .inl (vis q used casts depth h seen)
    · exact .inr (all k old q used casts depth h seen)

theorem field_atomic_model_complete (lower upper : List MonoTy) (paths : List (List Nat)) (d : Demand)
    (input : ∀ p ∈ lower, Accepts CastTable.empty p d)
    (cover : ∀ path ∈ paths, ∀ q ∈ upper, PathCoherent d q path) :
    (fieldAtomicModel lower upper paths).isSome = true := by
  induction paths with
  | nil => rfl
  | cons path rest ih =>
    have first := one_path_complete path lower upper d input (cover path List.mem_cons_self)
    have later := ih (fun p old => cover p (List.mem_cons_of_mem _ old))
    cases chosen : onePathDemand path lower upper <;> cases tail : fieldAtomicModel lower upper rest <;>
      simp_all [fieldAtomicModel]

theorem field_atomic_model_exact (lower upper : List MonoTy) (paths : List (List Nat)) :
    (fieldAtomicModel lower upper paths).isSome = true ↔
      ∃ d, (∀ p ∈ lower, Accepts CastTable.empty p d) ∧
        (∀ path ∈ paths, ∀ q ∈ upper, PathCoherent d q path) := by
  constructor
  · intro yes
    cases computed : fieldAtomicModel lower upper paths with
    | none => simp [computed] at yes
    | some d => exact ⟨d,field_atomic_model_constructs computed⟩
  · rintro ⟨d,lowerFit,upperReq⟩
    exact field_atomic_model_complete lower upper paths d lowerFit upperReq

mutual
  private def fieldPaths {p : Polarity} (t : Ty Empty p) : List (List Nat) :=
    match t with
    | .record fs => rowPaths fs
    | .union l r => fieldPaths l ++ fieldPaths r
    | _ => []
  termination_by structural t

  private def rowPaths {p : Polarity} (r : RecordTy Empty p) : List (List Nat) :=
    match r with
    | .nil => []
    | .cons l t tail => [l] :: ((fieldPaths t).map (List.cons l) ++ rowPaths tail)
  termination_by structural r
end

private def slotPathsRefute {n : Nat} (rows : List (Fact n)) (i : Fin n) : Bool :=
  let lower := rows.filterMap (toDemandSlot i)
  let upper := rows.filterMap (fromProducerSlot i)
  !(fieldAtomicModel lower upper ([] :: (upper.flatMap fieldPaths).eraseDups)).isSome

private theorem slot_paths_do_not_refute {n : Nat} (a : Assignment n) (rows : List (Fact n))
    (valid : Model rows a) (compatible : Intro.Compatible a) (i : Fin n) :
    slotPathsRefute rows i = false := by
  have witness := field_atomic_model_complete (rows.filterMap (toDemandSlot i))
    (rows.filterMap (fromProducerSlot i)) ([] :: ((rows.filterMap (fromProducerSlot i)).flatMap fieldPaths).eraseDups)
    (a .demand i)
      (fun _ used => by
        obtain ⟨f,seen,read⟩ := List.mem_filterMap.mp used
        exact to_slot_sound a i read (valid f seen))
      (fun path _ _ used c k h seen => by
        obtain ⟨f,found,read⟩ := List.mem_filterMap.mp used
        exact from_slot_path_sound a i read (valid f found) compatible c k path h seen)
  simp [slotPathsRefute,witness]

def detectsConflict (s : Scheme) : Bool :=
  let state := saturate s
  state.any blocks || (List.finRange s.parameters).any (slotPathsRefute state)

theorem detectsConflict_sound (s : Scheme) (hit : detectsConflict s = true) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨t,inhabits⟩
  obtain ⟨a,model,_⟩ := (saturate_instance_exact s t).mp inhabits
  rcases Bool.or_eq_true_iff.mp hit with localConflict | combined
  · obtain ⟨f,found,no⟩ := List.any_eq_true.mp localConflict
    exact blocks_sound a no (model f found)
  · obtain ⟨i,_inRange,no⟩ := List.any_eq_true.mp combined
    have compatible := ((model_exact s a).mp ((saturate_model_exact s a).mp model)).1
    have yes := slot_paths_do_not_refute a (saturate s) model compatible i
    simp [yes] at no

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

theorem propagation_monotone {n : Nat} (alphabet : List (Part n)) {xs ys : List (Fact n)}
    (sub : ∀ f ∈ xs, f ∈ ys) : ∀ f ∈ propagation alphabet xs, f ∈ propagation alphabet ys := by
  intro f mem
  rcases List.mem_append.mp mem with derived | rebuilt
  · apply List.mem_append_left
    obtain ⟨x,inXs,why⟩ := List.mem_flatMap.mp derived
    apply List.mem_flatMap.mpr
    refine ⟨x,sub x inXs,?_⟩
    rcases List.mem_append.mp why with unary | binary
    · exact List.mem_append_left _ unary
    · obtain ⟨y,also,combined⟩ := List.mem_flatMap.mp binary
      exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨y,sub y also,combined⟩)
  · apply List.mem_append_right
    obtain ⟨written,pieces,eq,has⟩ := (reassemble_iff _ _ _).mp rebuilt
    exact (reassemble_iff _ _ _).mpr ⟨written,pieces,eq,fun f h => sub f (has f h)⟩

/-- A finite least closed set for these rules, not a least assignment. -/
theorem least_closed_set (s : Scheme) (other : List (Fact s.parameters))
    (seeds : ∀ f ∈ facts s, f ∈ other)
    (closed : ∀ f ∈ propagation (alphabet s) other, f ∈ other) :
    ∀ f ∈ saturate s, f ∈ other :=
  ConstraintWorklist.preserves (propagation (alphabet s)) (catalog (alphabet s)) (facts s)
    (fun f => f ∈ other) seeds (fun _ subset f derived => closed f (propagation_monotone _ subset f derived))

def Part.closed {n : Nat} : Part n → Bool
  | .pos p => (CloseWrittenType.close p).isSome
  | .neg d => (CloseWrittenType.close d).isSome

/-- The lower and upper lists retain original directions and comparison
modes. A closed endpoint must be independently readable with no assignment. -/
structure Boundary (n : Nat) where
  fromClosed : List (Fact n)
  toClosed : List (Fact n)

def boundary {n : Nat} (state : List (Fact n)) (slot : Part n) : Boundary n :=
  ⟨state.filter (fun f => (f.right == slot) && f.left.closed),
    state.filter (fun f => (f.left == slot) && f.right.closed)⟩

def producerBoundary (s : Scheme) (i : Fin s.parameters) : Boundary s.parameters :=
  boundary (saturate s) (.pos (.param i))

def demandBoundary (s : Scheme) (i : Fin s.parameters) : Boundary s.parameters :=
  boundary (saturate s) (.neg (.param i))

theorem fromClosed_exact {n : Nat} (state : List (Fact n)) (slot : Part n) (f : Fact n) :
    f ∈ (boundary state slot).fromClosed ↔ f ∈ state ∧ f.right = slot ∧ f.left.closed = true := by
  simp [boundary]

theorem toClosed_exact {n : Nat} (state : List (Fact n)) (slot : Part n) (f : Fact n) :
    f ∈ (boundary state slot).toClosed ↔ f ∈ state ∧ f.left = slot ∧ f.right.closed = true := by
  simp [boundary]

theorem boundary_holds (s : Scheme) (a : Assignment s.parameters) (p : Part s.parameters)
    (original : Model (facts s) a) :
    Model (boundary (saturate s) p).fromClosed a ∧
    Model (boundary (saturate s) p).toClosed a := by
  have verified := (saturate_model_exact s a).mpr original
  exact ⟨fun f used => verified f ((fromClosed_exact _ _ _).mp used).1,
    fun f used => verified f ((toClosed_exact _ _ _).mp used).1⟩

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

/-- A formerly missed fixed-table arrow-domain contradiction. -/
abbrev openDomainGap : Scheme :=
  ⟨2,[.accepts (.arrow .int .bool) (.param 0),
      .subtype (.param 0) (.arrow (.param 1) .bool),
      .accepts .bool (.param 1)],.unit⟩

theorem open_domain_gap_now_detected : detectsConflict openDomainGap = true := by decide +kernel

theorem open_domain_gap_has_no_model : ¬ ∃ t, openDomainGap.Instance t :=
  detectsConflict_sound _ open_domain_gap_now_detected

/-- Reassembly supplies a consequence that forward-only splitting loses. -/
abbrev joinedTargetGap : Scheme :=
  ⟨2,[.subtype (.param 0) .bool,
      .subtype (.param 1) .bool,
      .subtype .int (.union (.param 0) (.param 1))],.unit⟩

theorem joined_target_is_detected : detectsConflict joinedTargetGap = true :=
  by decide +kernel

theorem joined_target_gap_has_no_model : ¬ ∃ t, joinedTargetGap.Instance t :=
  detectsConflict_sound _ joined_target_is_detected

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

/-- Even the two-way structural closure does not propagate a shared
observation that only appears in a nonempty cast table. -/
abbrev castBridgeGap : Scheme :=
  ⟨1,[.accepts .unit (.param 0),
      .subtype (.param 0) (.union .int .bool)],.unit⟩

def onlyIntToBool : CastTable := fun x y => x = .int ∧ y = .bool

private theorem int_casts_to_bool : Accepts onlyIntToBool .int .bool := by
  intro k test seen
  cases k <;> cases test <;> simp_all [Probe.holdsAt,Probe.step,onlyIntToBool,CastTable.empty]

private theorem bool_still_visible : Accepts onlyIntToBool .bool .bool := by
  intro k test seen
  have same : Probe.holdsAt CastTable.empty k (.bool : MonoTy) test := by
    cases k <;> cases test <;> exact seen
  exact FunctionOrder.holds_from_empty _ k _ test same

theorem cast_bridge_gap_now_detected : detectsConflict castBridgeGap = true :=
  by decide +kernel

theorem cast_bridge_gap_has_no_model : ¬ ∃ t, castBridgeGap.Instance t :=
  detectsConflict_sound _ cast_bridge_gap_now_detected

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

/-- A remaining all-cast obstruction occurs below a written field, not
in the atomic head of the enclosing record. -/
abbrev fieldBridgeGap : Scheme :=
  ⟨1,[.accepts (.record (.cons 4 .unit .nil)) (.param 0),
      .subtype (.param 0) (.union (.record (.cons 4 .int .nil)) (.record (.cons 4 .bool .nil)))],.unit⟩

theorem field_bridge_gap_now_detected : detectsConflict fieldBridgeGap = true := by decide +kernel

theorem field_bridge_gap_has_no_model : ¬ ∃ t, fieldBridgeGap.Instance t :=
  detectsConflict_sound _ field_bridge_gap_now_detected

end Yulang.Goal.ConstraintLanguage
namespace Yulang.Goal.ConstraintLanguage

private theorem never_call_observes_result {p : Polarity} (c : CastTable) (k : Nat)
    (input : Ty Empty p.flip) (output : Ty Empty p) (head : Head) :
    Probe.holdsAt c k (.arrow input output) (.call .never (headProbe head)) ↔
      Probe.holdsAt c k output (headProbe head) := by
  cases k with
  | zero => exact ⟨fun h => h.2,fun h => ⟨True.intro,h⟩⟩
  | succ k =>
    exact ⟨fun h => h.2,fun h => ⟨fun q _ => FunctionOrder.neverProbe c k q,h⟩⟩

/-- A bottom test argument removes the domain part of the observation,
but the result still varies with the original cast table. -/
theorem demand_bottom_call_atomic_basis (c : CastTable) (k : Nat) (d : Demand) (head : Head) :
    Probe.holdsAt c k d (.call .never (headProbe head)) ↔
      ∃ origin, Probe.holdsAt CastTable.empty k d (.call .never (headProbe origin)) ∧
        (origin = head ∨ c origin head) := by
  cases d with
  | param x => exact nomatch x
  | never =>
    exact ⟨fun _ => ⟨head,FunctionOrder.neverProbe _ _ _,.inl rfl⟩,
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | arrow due returns =>
    rw [never_call_observes_result,demand_atomic_basis]
    constructor
    · rintro ⟨origin,seen,move⟩
      exact ⟨origin,(never_call_observes_result CastTable.empty k due returns origin).mpr seen,move⟩
    · rintro ⟨origin,seen,move⟩
      exact ⟨origin,(never_call_observes_result CastTable.empty k due returns origin).mp seen,move⟩
  | inter l r =>
    rw [Order.demand_inter_probes,demand_bottom_call_atomic_basis c k l head,
      demand_bottom_call_atomic_basis c k r head]
    constructor
    · rintro (⟨origin,seen,move⟩ | ⟨origin,seen,move⟩)
      · exact ⟨origin,(Order.demand_inter_probes _ _ _ _ _).mpr (.inl seen),move⟩
      · exact ⟨origin,(Order.demand_inter_probes _ _ _ _ _).mpr (.inr seen),move⟩
    · rintro ⟨origin,seen,move⟩
      rcases (Order.demand_inter_probes _ _ _ _ _).mp seen with ls | rs
      · exact .inl ⟨origin,ls,move⟩
      · exact .inr ⟨origin,rs,move⟩
  | _ =>
    constructor
    · intro impossible; cases k <;> cases impossible
    · rintro ⟨_,impossible,_⟩; cases k <;> cases impossible
termination_by sizeOf d

/-- The field-path test does not include observations of returns from an
actual call. A uniform call projection is still needed. -/
abbrev callBridgeGap : Scheme :=
  ⟨1,[.accepts (.arrow .any .unit) (.param 0),
      .subtype (.param 0) (.union (.arrow .any .int) (.arrow .any .bool))],.unit⟩

theorem call_bridge_gap_is_not_detected : detectsConflict callBridgeGap = false := by decide +kernel

theorem call_bridge_gap_has_no_model : ¬ ∃ t, callBridgeGap.Instance t := by
  rintro ⟨_t,a,cohere,rows,_⟩
  have seed : Apply.Holds a (.accepts (.arrow .any .unit) (.param 0)) :=
    rows (.accepts (.arrow .any .unit) (.param 0)) (by simp [callBridgeGap])
  have bound : Apply.Holds a (.subtype (.param 0) (.union (.arrow .any .int) (.arrow .any .bool))) :=
    rows (.subtype (.param 0) (.union (.arrow .any .int) (.arrow .any .bool))) (by simp [callBridgeGap])
  let test : Demand := .arrow .never .bool
  have fits : Accepts CastTable.empty .never .any := Order.never_accepts_all_demands _ _
  have common : Accepts onlyIntToBool (.union (.arrow .any .int) (.arrow .any .bool)) test :=
    (Order.accepts_union_iff _ _ _ _).mpr
      ⟨FunctionOrder.arrow_accepts_intro _ _ _ _ _ fits int_casts_to_bool,
        FunctionOrder.arrow_accepts_intro _ _ _ _ _ fits bool_still_visible⟩
  have desired : Probe.holdsAt CastTable.empty 0 test (.call .never .bool) :=
    ⟨True.intro,Or.inl rfl⟩
  have p := bound onlyIntToBool test common 0 (.call .never .bool) desired
  have d := cohere 0 onlyIntToBool 0 (.call .never .bool) p
  obtain ⟨origin,emitted,canMove⟩ :=
    (demand_bottom_call_atomic_basis onlyIntToBool 0 (a .demand 0) .bool).mp d
  have seen := seed 0 (.call .never (headProbe origin)) emitted
  have hasHead := (never_call_observes_result (p := .producer) CastTable.empty 0 .any .unit origin).mp seen
  have onlyUnit := ((atom_probe_exact CastTable.empty 0 .producer .unit origin).mp hasHead).resolve_right id
  subst origin
  simp [onlyIntToBool] at canMove

end Yulang.Goal.ConstraintLanguage



namespace Yulang.Goal.ConstraintLanguage

/-- A call profile summarizes all call observations of a written producer,
not its non-call observations. In a producer union, all branches must
accept the argument, and all their returned values must pass the test. -/
structure CallProfile where
  formal : Demand
  output : MonoTy

def callProfile {p : Polarity} (t : Ty Empty p) : Option CallProfile :=
  match t with
  | .never => some ⟨.any,.never⟩
  | .arrow i o =>
    match p with
    | .producer => some ⟨i,o⟩
    | .demand => none
  | .union x y => do
    let l ← callProfile x
    let r ← callProfile y
    some ⟨.inter l.formal r.formal,.union l.output r.output⟩
  | _ => none
termination_by structural t

private def FitsAt (c : CastTable) : Nat → MonoTy → Demand → Prop
  | 0,_,_ => True
  | k+1,arg,d => ∀ q, Probe.holdsAt CastTable.empty k d q → Probe.holdsAt c k arg q

private theorem fits_never (c : CastTable) (k : Nat) (d : Demand) :
    FitsAt c k .never d := by
  cases k with
  | zero => exact True.intro
  | succ k => exact fun q _ => FunctionOrder.neverProbe c k q

private theorem fits_any (c : CastTable) (k : Nat) (arg : MonoTy) :
    FitsAt c k arg .any := by
  cases k with
  | zero => exact True.intro
  | succ k =>
    intro q given
    cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | cases given

private theorem fits_inter (c : CastTable) (k : Nat) (arg : MonoTy) (a b : Demand) :
    FitsAt c k arg (.inter a b) ↔ FitsAt c k arg a ∧ FitsAt c k arg b := by
  cases k with
  | zero => simp [FitsAt]
  | succ k =>
    change (∀ q, Probe.holdsAt CastTable.empty k (.inter a b) q → _) ↔ _
    simp only [FitsAt,Order.demand_inter_probes,or_imp,forall_and]

theorem call_profile_exact (c : CastTable) (k : Nat) (t arg : MonoTy) (obs : Probe) :
    Probe.holdsAt c k t (.call arg obs) ↔
      ∃ profile, callProfile t = some profile ∧
        FitsAt c k arg profile.formal ∧ Probe.holdsAt c k profile.output obs := by
  cases t with
  | param impossible => exact nomatch impossible
  | never =>
    exact ⟨fun _ => ⟨⟨.any,.never⟩,rfl,fits_any _ _ _,FunctionOrder.neverProbe _ _ _⟩,
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | arrow i o =>
    cases k with
    | zero =>
      constructor
      · intro h
        exact ⟨⟨i,o⟩,rfl,h.1,h.2⟩
      · rintro ⟨profile,found,yes,out⟩
        cases found
        exact ⟨yes,out⟩
    | succ k =>
      constructor
      · intro h
        exact ⟨⟨i,o⟩,rfl,h.1,h.2⟩
      · rintro ⟨profile,found,yes,out⟩
        cases found
        exact ⟨yes,out⟩
  | union l r =>
    rw [DemandContainment.union_probe,call_profile_exact c k l arg obs,call_profile_exact c k r arg obs]
    constructor
    · rintro ⟨⟨left,whereLeft,allowLeft,returnLeft⟩,⟨right,whereRight,allowRight,returnRight⟩⟩
      refine ⟨⟨.inter left.formal right.formal,.union left.output right.output⟩,?_,?_,?_⟩
      · simp [callProfile,whereLeft,whereRight]
      · exact (fits_inter _ _ _ _ _).mpr ⟨allowLeft,allowRight⟩
      · exact (DemandContainment.union_probe _ _ _ _ _).mpr ⟨returnLeft,returnRight⟩
    · rintro ⟨profile,chosen,entry,output⟩
      cases whereLeft : callProfile l <;> cases whereRight : callProfile r <;>
        simp [callProfile,whereLeft,whereRight] at chosen
      cases chosen
      obtain ⟨enterL,enterR⟩ := (fits_inter _ _ _ _ _).mp entry
      obtain ⟨outL,outR⟩ := (DemandContainment.union_probe _ _ _ _ _).mp output
      exact ⟨⟨_,rfl,enterL,outL⟩,⟨_,rfl,enterR,outR⟩⟩
  | _ => cases k <;> simp [callProfile,Probe.holdsAt,Probe.step]
termination_by sizeOf t

/-- When the written producer has a call profile, the original empty
acceptance relation factors into argument acceptance and output acceptance.
The same profile separately describes observations in every cast table. -/
theorem call_profile_accepts_empty (t arg : MonoTy) (out : Demand) :
    Accepts CastTable.empty t (.arrow arg out) ↔
      ∃ profile, callProfile t = some profile ∧
        Accepts CastTable.empty arg profile.formal ∧ Accepts CastTable.empty profile.output out := by
  constructor
  · intro passed
    have trivial := passed 0 (.call .never .trivial)
      ⟨True.intro,CastExtension.triv CastTable.empty 0 out⟩
    obtain ⟨profile,read,_,_⟩ := (call_profile_exact _ _ _ _ _).mp trivial
    refine ⟨profile,read,?_,?_⟩
    · intro k q checked
      have call := passed (k+1) (.call arg .trivial)
        ⟨fun _ available => available,CastExtension.triv CastTable.empty (k+1) out⟩
      obtain ⟨chosen,matchType,entered,_⟩ := (call_profile_exact _ _ _ _ _).mp call
      rw [read] at matchType
      cases matchType
      exact entered q checked
    · intro k q checked
      have call : Probe.holdsAt CastTable.empty k (.arrow arg out : Demand) (.call .never q) := by
        cases k with
        | zero => exact ⟨True.intro,checked⟩
        | succ j => exact ⟨fun test _ => FunctionOrder.neverProbe _ _ test,checked⟩
      obtain ⟨chosen,matchType,_,result⟩ := (call_profile_exact _ _ _ _ _).mp (passed k _ call)
      rw [read] at matchType
      cases matchType
      exact result
  · rintro ⟨profile,read,argument,returned⟩ k q required
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case call supplied result =>
      refine (call_profile_exact _ _ _ _ _).mpr ⟨profile,read,?_,?_⟩
      · cases k with
        | zero => exact True.intro
        | succ k => exact fun test want => required.1 test (argument k test want)
      · cases k with
        | zero => exact returned 0 result required.2
        | succ k => exact returned (k+1) result required.2
    all_goals cases k <;> cases required

def DemandBottom {p : Polarity} (t : Ty Empty p) : Option Demand :=
  match t with
  | .never => some .never
  | .arrow _ output =>
    match p with
    | .producer => none
    | .demand => some output
  | .inter l r =>
    match DemandBottom l,DemandBottom r with
    | some a,some b => some (.inter a b)
    | some a,none => some a
    | none,r => r
  | _ => none
termination_by structural t

/-- At the bottom test argument the formals do not restrict the probe.
Even intersected demand arrows therefore have a definite projected
result for these calls. -/
theorem demand_bottom_exact (c : CastTable) (k : Nat) (d : Demand) (obs : Probe) :
    Probe.holdsAt c k d (.call .never obs) ↔
      ∃ output, DemandBottom d = some output ∧ Probe.holdsAt c k output obs := by
  cases d with
  | param impossible => exact nomatch impossible
  | never => exact ⟨fun _ => ⟨.never,rfl,FunctionOrder.neverProbe _ _ _⟩,
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | arrow i o =>
    constructor
    · intro h
      refine ⟨o,rfl,?_⟩
      cases k <;> exact h.2
    · rintro ⟨output,read,seen⟩
      cases read
      cases k with
      | zero => exact ⟨True.intro,seen⟩
      | succ j => exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,seen⟩
  | inter l r =>
    rw [Order.demand_inter_probes,demand_bottom_exact c k l obs,demand_bottom_exact c k r obs]
    cases left : DemandBottom l <;> cases right : DemandBottom r <;>
      simp [DemandBottom,left,right,Order.demand_inter_probes]
  | _ => cases k <;> simp [DemandBottom,Probe.holdsAt,Probe.step]
termination_by sizeOf d

#print axioms call_profile_exact
#print axioms call_profile_accepts_empty
#print axioms demand_bottom_exact

namespace PairedCallProjection

open ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation

private abbrev Gate (c : CastTable) (depth : Nat) (a : MonoTy) (d : Demand) : Prop :=
  FitsAt c depth a d

/-- Call rows on the demand side are alternatives, not conjunctive
constraints on the actual argument. A demand-side formal retains the
normalization rule for its original polarity. -/
def rows : Demand → List (Demand × Demand)
  | .never => [(.any,.never)]
  | .arrow a out => [(actualFormal a,out)]
  | .inter x y => rows x ++ rows y
  | _ => []
termination_by d => sizeOf d

theorem rows_exact (c : CastTable) (k : Nat) (d : Demand) (a : MonoTy) (q : Probe) :
    (Probe.call a q).holdsAt c k d ↔
      ∃ r ∈ rows d, Gate c k a r.1 ∧ q.holdsAt c k r.2 := by
  cases d with
  | param x => exact nomatch x
  | never =>
    exact ⟨fun _ => ⟨(.any,.never),by rw [rows]; exact List.mem_cons_self,fits_any _ _ _,
      FunctionOrder.neverProbe _ _ _⟩,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | arrow i o =>
    have eq : (Probe.call a q).holdsAt c k (.arrow i o : Demand) ↔
        Gate c k a (actualFormal i) ∧ q.holdsAt c k o := by
      cases k with
      | zero => exact Iff.rfl
      | succ depth => exact and_congr (arbitrary_formal_normalizes c depth a i).symm Iff.rfl
    rw [eq,rows]
    constructor
    · exact fun h => ⟨(actualFormal i,o),List.mem_cons_self,h⟩
    · rintro ⟨r,mem,h⟩
      have same := List.mem_singleton.mp mem
      subst r
      exact h
  | inter x y =>
    rw [Order.demand_inter_probes,rows_exact c k x a q,rows_exact c k y a q,rows]
    simp only [List.mem_append]
    constructor
    · intro h
      rcases h with ⟨r,mem,ht⟩ | ⟨r,mem,ht⟩
      · exact ⟨r,.inl mem,ht⟩
      · exact ⟨r,.inr mem,ht⟩
    · rintro ⟨r,mem,h⟩
      exact mem.elim (fun h₁ => .inl ⟨r,h₁,h⟩) (fun h₂ => .inr ⟨r,h₂,h⟩)
  | _ => cases k <;> simp [rows,Probe.holdsAt,Probe.step]
termination_by sizeOf d

/-- Exact elimination of all actual arguments at one call-result step.
Each remaining return is from a row whose entire formal gate is
entailed by the producer's formal. This remains exact at every cast
table and observation depth, including intersections of demand arrows. -/
theorem project_call_exact (c : CastTable) (k : Nat) (p : MonoTy) (d : Demand) (q : Probe) :
    (∀ a : MonoTy, (Probe.call a q).holdsAt c k p → (Probe.call a q).holdsAt c k d) ↔
      ∀ v, callProfile p = some v → q.holdsAt c k v.output →
        ∃ r ∈ rows d, q.holdsAt c k r.2 ∧ ∀ a : MonoTy,
          Gate c k a v.formal → Gate c k a r.1 := by
  classical
  constructor
  · intro all v specified tail
    have takes (a : MonoTy) (ok : Gate c k a v.formal) :
        ∃ r ∈ rows d, Gate c k a r.1 ∧ q.holdsAt c k r.2 := by
      have hp := (call_profile_exact c k p a q).mpr ⟨v,specified,ok,tail⟩
      exact (rows_exact c k d a q).mp (all a hp)
    cases k with
    | zero =>
      obtain ⟨r,h,_,rTail⟩ := takes .never True.intro
      exact ⟨r,h,rTail,fun _ _ => True.intro⟩
    | succ k =>
      let allowed := (rows d).filterMap (fun r =>
        if q.holdsAt c (k+1) r.2 then some r.1 else none)
      have use (r : Demand × Demand) :
          (if q.holdsAt c (k+1) r.2 then some r.1 else none) = some r.1 ↔
            q.holdsAt c (k+1) r.2 := by
        by_cases h : q.holdsAt c (k+1) r.2 <;> simp [h]
      have one := (covering_one_formal c k [v.formal] allowed).mp (by
        intro a fits
        obtain ⟨r,mem,ok,observed⟩ := takes a (fits v.formal List.mem_cons_self)
        exact ⟨r.1,List.mem_filterMap.mpr ⟨r,mem,(use r).mpr observed⟩,ok⟩)
      obtain ⟨f,m,cover⟩ := one
      obtain ⟨r,mem,chosen⟩ := List.mem_filterMap.mp m
      by_cases sw : q.holdsAt c (k+1) r.2
      · simp only [sw,ite_true,Option.some.injEq] at chosen
        subst f
        refine ⟨r,mem,sw,fun a good => cover a ?_⟩
        intro g known
        have same := List.mem_singleton.mp known
        subst g
        exact good
      · simp [sw] at chosen
  · intro all a present
    obtain ⟨v,loc,good,tail⟩ := (call_profile_exact _ _ _ _ _).mp present
    obtain ⟨r,member,seen,cover⟩ := all v loc tail
    exact (rows_exact _ _ _ _ _).mpr ⟨r,member,cover a good,seen⟩

#print axioms rows
#print axioms rows_exact
#print axioms project_call_exact

private def uniteReturns : List Demand → Option Demand
  | [] => none
  | r::rs => some (match uniteReturns rs with | none => r | some more => .inter r more)

private theorem uniteReturns_exact (c : CastTable) (k : Nat) (q : Probe) (ds : List Demand) :
    (∃ d, uniteReturns ds = some d ∧ q.holdsAt c k d) ↔
    ∃ d ∈ ds, q.holdsAt c k d := by
  induction ds with
  | nil => simp [uniteReturns]
  | cons d tail ih =>
    cases read : uniteReturns tail with
    | none =>
      simp only [read,reduceCtorEq,false_and,exists_false] at ih
      simp only [uniteReturns,read,Option.some.injEq,exists_eq_left']
      constructor
      · exact fun seen => ⟨d,List.mem_cons_self,seen⟩
      · rintro ⟨a,member,seen⟩
        rcases List.mem_cons.mp member with rfl | later
        · exact seen
        · exact False.elim (ih.mpr ⟨a,later,seen⟩)
    | some more =>
      simp only [read,Option.some.injEq,exists_eq_left'] at ih
      simp only [uniteReturns,read,Option.some.injEq,exists_eq_left',Order.demand_inter_probes]
      rw [ih]
      constructor
      · rintro (front | ⟨v,mem,shows⟩)
        · exact ⟨d,List.mem_cons_self,front⟩
        · exact ⟨v,List.mem_cons_of_mem _ mem,shows⟩
      · rintro ⟨a,mem,seen⟩
        rcases List.mem_cons.mp mem with rfl | later
        · exact .inl seen
        · exact .inr ⟨a,later,seen⟩

/-- Given a checker for implication between closed formal gates at the
chosen table and depth, construct the new demand for the return step.
The case of no selected branch is distinct from returning `Any`. -/
def projectedReturn (covers : Demand → Demand → Bool) (sourceFormal : Demand) (d : Demand) : Option Demand :=
  uniteReturns (((rows d).filter (fun r => covers sourceFormal r.1)).map Prod.snd)

theorem projected_return_exact (c : CastTable) (k : Nat) (covers : Demand → Demand → Bool)
    (correct : ∀ x y, covers x y = true ↔ ∀ a : MonoTy, Gate c k a x → Gate c k a y)
    (p : MonoTy) (profile : CallProfile) (ready : callProfile p = some profile)
    (d : Demand) (q : Probe) :
    (∀ a : MonoTy, (Probe.call a q).holdsAt c k p → (Probe.call a q).holdsAt c k d) ↔
    (q.holdsAt c k profile.output →
      ∃ out, projectedReturn covers profile.formal d = some out ∧ q.holdsAt c k out) := by
  rw [project_call_exact]
  simp only [ready,Option.some.injEq,forall_eq',projectedReturn,uniteReturns_exact]
  apply imp_congr_right
  intro _
  constructor
  · rintro ⟨r,mem,seen,universal⟩
    exact ⟨r.2,List.mem_map.mpr ⟨r,List.mem_filter.mpr ⟨mem,(correct _ _).mpr universal⟩,rfl⟩,seen⟩
  · rintro ⟨a,there,seen⟩
    obtain ⟨r,selected,rfl⟩ := List.mem_map.mp there
    have found := List.mem_filter.mp selected
    exact ⟨r,found.1,seen,(correct _ _).mp found.2⟩

#print axioms projectedReturn
#print axioms projected_return_exact

end PairedCallProjection

namespace ClosedSpine

open ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation

def terminals (labels : List Nat) : List Probe :=
  [.trivial,.int,.bool,.unit,.records] ++ labels.map Probe.nominal

def Scoped (labels : List Nat) : Nat → Probe → Prop
  | 0,q => q ∈ terminals labels
  | n+1,.field l q => l ∈ labels ∧ Scoped labels n q
  | n+1,.call _ q => Scoped labels n q
  | _+1,q => q ∈ terminals labels

def RootTests (labels : List Nat) (c : CastTable) (k : Nat) (d : Demand) (p : MonoTy) : Prop :=
  ∀ q ∈ terminals labels, q.holdsAt c k p → q.holdsAt c k d

def GateAt (c : CastTable) (k : Nat) (a : MonoTy) (d : Demand) : Prop :=
  match k with | 0 => True | k+1 => ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt c k a d

def check (labels : List Nat) (root : Demand → MonoTy → Bool)
    (covers : Demand → Demand → Bool) : Nat → Demand → MonoTy → Bool
  | 0,d,p => root d p
  | n+1,d,p =>
    root d p &&
    (labels.all fun l => match producerField p l, demandField d l with
      | none,_ => true
      | some _,none => false
      | some nextP,some nextD => check labels root covers n nextD nextP) &&
    (match callProfile p with
      | none => true
      | some v => match PairedCallProjection.projectedReturn covers v.formal d with
        | none => false
        | some nextD => check labels root covers n nextD v.output)

private theorem trivial_scoped (labels : List Nat) (n : Nat) : Scoped labels n .trivial := by
  cases n <;> simp [Scoped,terminals]

private theorem root_scoped (labels : List Nat) (n : Nat) (q : Probe)
    (h : q ∈ terminals labels) : Scoped labels n q := by
  cases n with
  | zero => exact h
  | succ n =>
    cases q <;> first | exact h | simp [terminals] at h

theorem check_exact (labels : List Nat) (root : Demand → MonoTy → Bool)
    (covers : Demand → Demand → Bool) (c : CastTable) (k : Nat)
    (rExact : ∀ d p, root d p = true ↔ RootTests labels c k d p)
    (cExact : ∀ d e, covers d e = true ↔ ∀ a : MonoTy, GateAt c k a d → GateAt c k a e)
    (n : Nat) (d : Demand) (p : MonoTy) :
    check labels root covers n d p = true ↔
      ∀ q, Scoped labels n q → q.holdsAt c k p → q.holdsAt c k d := by
  induction n generalizing d p with
  | zero => exact rExact d p
  | succ n ih =>
    simp only [check,Bool.and_eq_true,List.all_eq_true,rExact]
    constructor
    · rintro ⟨⟨first,fields⟩,calls⟩ q inMenu pass
      cases q with
      | field l tail =>
        have handled := fields l inMenu.1
        have pField := (producer_field_exact c k p l tail).mp pass
        cases pf : producerField p l with
        | none => rw [pf] at pField; exact False.elim pField
        | some value =>
          cases df : demandField d l with
          | none => simp [pf,df] at handled
          | some req =>
            rw [pf] at pField handled
            rw [df] at handled
            have out := (ih req value).mp handled tail inMenu.2 pField
            apply (demand_field_exact c k d l tail).mpr
            rw [df]
            exact out
      | call arg tail =>
        obtain ⟨profile,pReady,needs,returned⟩ := (call_profile_exact c k p arg tail).mp pass
        rw [pReady] at calls
        change (match PairedCallProjection.projectedReturn covers profile.formal d with
          | none => false
          | some r => check labels root covers n r profile.output) = true at calls
        apply (PairedCallProjection.projected_return_exact c k covers (by intro x y; cases k <;> exact cExact x y) p profile pReady d tail).mpr ?_ arg pass
        intro t
        cases dReady : PairedCallProjection.projectedReturn covers profile.formal d with
        | none => simp [dReady] at calls
        | some req =>
          rw [dReady] at calls
          exact ⟨req,rfl,(ih req _).mp calls tail inMenu t⟩
      | _ => exact first _ inMenu pass
    · intro every
      refine ⟨⟨fun q m => every q (root_scoped _ _ _ m),?_⟩,?_⟩
      · intro l member
        cases pf : producerField p l with
        | none => rfl
        | some value =>
          have whenever (q : Probe) (inMenu : Scoped labels n q) (seen : q.holdsAt c k value) :=
            every (.field l q) ⟨member,inMenu⟩
              ((producer_field_exact c k p l q).mpr (by rw [pf]; exact seen))
          cases df : demandField d l with
          | none =>
            have yes := whenever .trivial (trivial_scoped _ _) (CastExtension.triv _ _ _)
            have ready := (demand_field_exact _ _ _ _ _).mp yes
            rw [df] at ready
            exact False.elim ready
          | some demanded =>
            apply (ih _ _).mpr
            intro q inMenu was
            have read := (demand_field_exact _ _ _ _ _).mp (whenever q inMenu was)
            rw [df] at read
            exact read
      · cases pReady : callProfile p with
        | none => rfl
        | some profile =>
          change (match PairedCallProjection.projectedReturn covers profile.formal d with
            | none => false
            | some r => check labels root covers n r profile.output) = true
          have next (q : Probe) (inMenu : Scoped labels n q) (seen : q.holdsAt c k profile.output) :=
            (PairedCallProjection.projected_return_exact c k covers (by intro x y; cases k <;> exact cExact x y) p profile pReady d q).mp
              (fun arg => every (.call arg q) inMenu) seen
          cases df : PairedCallProjection.projectedReturn covers profile.formal d with
          | none =>
            obtain ⟨_,ready,_⟩ := next .trivial (trivial_scoped _ _) (CastExtension.triv _ _ _)
            rw [df] at ready
            cases ready
          | some demand =>
            apply (ih _ _).mpr
            intro q inMenu was
            obtain ⟨out,whereRead,seen⟩ := next q inMenu was
            rw [df] at whereRead
            cases whereRead
            exact seen

#print axioms check
#print axioms check_exact


open TypeRelabel

private def enumerateOmissions {α : Type} (values : List α) : Nat → List (List α)
  | 0 => [[]]
  | n+1 => [] :: values.flatMap (fun a => (enumerateOmissions values n).map (a::·))

private theorem omissions_enumerated {α : Type} (xs : List α) (n : Nat) (q : List α) :
    q ∈ enumerateOmissions xs n ↔ q.length ≤ n ∧ ∀ a ∈ q, a ∈ xs := by
  induction n generalizing q with
  | zero =>
    cases q with
    | nil => simp [enumerateOmissions]
    | cons a tail => simp [enumerateOmissions]
  | succ n ih =>
    cases q with
    | nil => simp [enumerateOmissions]
    | cons a tail =>
      rw [enumerateOmissions,List.mem_cons,List.mem_flatMap]
      constructor
      · rintro (nil | ⟨first,inXs,built⟩)
        · cases nil
        · obtain ⟨rest,onMenu,equal⟩ := List.mem_map.mp built
          cases equal
          obtain ⟨length,inside⟩ := (ih _).mp onMenu
          refine ⟨by simp; omega,?_⟩
          intro z used
          rcases List.mem_cons.mp used with rfl | later
          · exact inXs
          · exact inside z later
      · rintro ⟨length,inside⟩
        have restSize : tail.length ≤ n := by simp only [List.length_cons] at length; omega
        exact .inr ⟨a,inside a List.mem_cons_self,List.mem_map.mpr
          ⟨tail,(ih _).mpr ⟨restSize,fun z h => inside z (List.mem_cons_of_mem _ h)⟩,rfl⟩⟩

private theorem scoped_iff (labels : List Nat) (n : Nat) (p : Probe) :
    Scoped labels n p ↔ observationSpine p ≤ n ∧ ∀ l ∈ routeNames p, l ∈ labels := by
  induction n generalizing p with
  | zero => cases p <;> simp [Scoped,terminals,routeNames,observationSpine]
  | succ n ih =>
    cases p with
    | field label child =>
      simp only [Scoped,ih,routeNames,List.forall_mem_cons,observationSpine]
      constructor
      · rintro ⟨found,depth,inside⟩
        exact ⟨by omega,found,inside⟩
      · rintro ⟨depth,found,inside⟩
        exact ⟨found,by omega,inside⟩
    | call a child =>
      simp only [Scoped,ih,routeNames,observationSpine]
      exact and_congr (by omega) Iff.rfl
    | _ => simp [Scoped,terminals,routeNames,observationSpine]

private def rootCheck (labels : List Nat) (holes : List (Head × Head)) (k : Nat)
    (d : Demand) (p : MonoTy) : Bool :=
  (terminals labels).all (fun q => !observeWithOmissions holes k p q || observeWithOmissions holes k d q)

private theorem root_check_exact (labels : List Nat) (holes : List (Head × Head)) (k : Nat)
    (d : Demand) (p : MonoTy) :
    rootCheck labels holes k d p = true ↔ RootTests labels (omitCasts holes) k d p := by
  simp only [rootCheck,List.all_eq_true,RootTests]
  constructor
  · intro all q member seen
    have done := all q member
    have input := (observe_with_omissions_exact ..).mpr seen
    simp [input] at done
    exact (observe_with_omissions_exact ..).mp done
  · intro all q member
    cases h : observeWithOmissions holes k p q with
    | false => simp
    | true =>
      have out := (observe_with_omissions_exact ..).mpr
        (all q member ((observe_with_omissions_exact ..).mp h))
      simp [out]

private def readGate (holes : List (Head × Head)) (k : Nat) (f g : Demand) : Bool :=
  let cut := gateCut holes f g
  let size := gateWitnessNodes cut f g
  (FiniteTypeSyntax.boundedTypes (cut+size) size .producer).all (fun a =>
    !checkArgument holes k a f || checkArgument holes k a g)

private theorem read_gate_exact (holes : List (Head × Head)) (k : Nat) (f g : Demand) :
    readGate holes k f g = true ↔
      ∀ a : MonoTy, ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt (omitCasts holes) k a f → ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt (omitCasts holes) k a g := by
  let cut := gateCut holes f g
  let size := gateWitnessNodes cut f g
  have limits :
      (∀ a : MonoTy, ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt
        (omitCasts holes) k a f → ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt
        (omitCasts holes) k a g) ↔
      ∀ a : MonoTy, GroundCheck.nodeCount a ≤ size →
        (∀ l ∈ TypeRelabel.names a, l < cut+size) →
        ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt (omitCasts holes) k a f →
        ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt (omitCasts holes) k a g :=
    gate_cover_finite holes k f g
  rw [limits]
  simp only [readGate,List.all_eq_true,FiniteTypeSyntax.bounded_types_exact]
  constructor
  · intro probed a mass names permitted
    have got := probed a ⟨mass,names⟩
    have first := (check_argument_exact ..).mpr permitted
    simp [first] at got
    exact (check_argument_exact ..).mp got
  · rintro all a ⟨mass,names⟩
    cases h : checkArgument holes k a f with
    | false => simp
    | true =>
      have out := (check_argument_exact ..).mpr
        (all a mass names ((check_argument_exact ..).mp h))
      simp [out]

private theorem any_gate_all (c : CastTable) (k : Nat) (g : Demand)
    (yes : ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt c k .any g) (a : MonoTy) : ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.FitsAt c k a g := by
  intro q required
  have trivial := yes q required
  cases q <;> cases k <;> first | exact CastExtension.triv _ _ _ | cases trivial

/-- A closed formal gate implication. The equality guard is an exact
reflexive shortcut; the Any checks give an immediate proof or counterexample. -/
def checkGate (holes : List (Head × Head)) : Nat → Demand → Demand → Bool
  | 0,_,_ => true
  | k+1,f,g =>
    if f = g then true
    else if checkArgument holes k .any g then true
    else if checkArgument holes k .any f then false
    else readGate holes k f g

theorem check_gate_exact (holes : List (Head × Head)) (k : Nat) (f g : Demand) :
    checkGate holes k f g = true ↔
      ∀ a : MonoTy, GateAt (omitCasts holes) k a f → GateAt (omitCasts holes) k a g := by
  cases k with
  | zero => simp [checkGate,GateAt]
  | succ k =>
    rw [checkGate]
    by_cases same : f = g
    · subst g; simp
    · rw [ite_eq_right same]
      by_cases enough : checkArgument holes k .any g = true
      · rw [ite_eq_left enough]
        have fit := (check_argument_exact ..).mp enough
        exact ⟨fun _ a _ => any_gate_all _ _ _ fit a,fun _ => rfl⟩
      · rw [ite_eq_right enough]
        by_cases lack : checkArgument holes k .any f = true
        · rw [ite_eq_left lack]
          constructor
          · intro impossible; cases impossible
          · intro all
            have exactFalse := enough ((check_argument_exact ..).mpr
              (all .any ((check_argument_exact ..).mp lack)))
            exact False.elim exactFalse
        · rw [ite_eq_right lack]
          exact read_gate_exact holes k f g

/-- The structural reference scans closed formal gates separately
from recursively checking a field or the selected returns of a call.
It does not enumerate probes decorated by a Cartesian product of argument
syntax at every call. -/
def checkPair (d : Demand) (p : MonoTy) : Bool :=
  let R := coherencePacking d p
  let D := relabelTy R d
  let P := relabelTy R p
  let labels := List.range (routeWidth d p)
  let n := referenceHorizon d p
  (enumerateOmissions (coherencePalette d p) (GroundCheck.nodeCount d)).all fun holes =>
    (List.range (n+2)).all fun k =>
      check labels (rootCheck labels holes k) (checkGate holes k) n D P

theorem check_pair_exact (d : Demand) (p : MonoTy) :
    checkPair d p = true ↔ ∀ c k (q : Probe), q.holdsAt c k p → q.holdsAt c k d := by
  rw [coherence_bounded_routes p d]
  simp only [checkPair,List.all_eq_true,omissions_enumerated,List.mem_range]
  constructor
  · intro all holes maxSize scope k depth q spine known passed
    have test := all holes ⟨maxSize,scope⟩ k (by omega)
    have certified := (check_exact _ _ _ (omitCasts holes) k
      (root_check_exact _ _ _) (check_gate_exact _ _) _ _ _).mp test
    apply certified q _ passed
    exact (scoped_iff ..).mpr ⟨spine,fun i loaded => List.mem_range.mpr (known i loaded)⟩
  · intro all holes ⟨size,scope⟩ k depth
    apply (check_exact _ _ _ (omitCasts holes) k
      (root_check_exact _ _ _) (check_gate_exact _ _) _ _ _).mpr
    intro q included
    obtain ⟨spine,known⟩ := (scoped_iff ..).mp included
    exact all holes size scope k (by omega) q spine (fun i seen => List.mem_range.mp (known i seen))

#print axioms checkGate
#print axioms check_gate_exact
#print axioms checkPair
#print axioms check_pair_exact

end ClosedSpine


/-- The representation is exact for every empty-table depth and probe;
it is not an all-cast equality of the positive and negative type. -/
def EmptyRep (arg : MonoTy) (formal : Demand) : Prop :=
  ∀ k probe, Probe.holdsAt CastTable.empty k arg probe ↔
    Probe.holdsAt CastTable.empty k formal probe

def ObsCoherent (demand : Demand) (producer : MonoTy) : Prop :=
  ∀ c k probe, Probe.holdsAt c k producer probe → Probe.holdsAt c k demand probe

def CallCoherent (demand : Demand) (producer : MonoTy) : Prop :=
  ∀ c k arg obs, Probe.holdsAt c k producer (.call arg obs) →
    Probe.holdsAt c k demand (.call arg obs)

/-- For all calls, not just bottom-argument calls: given an exact
producer representative for the target formal, a single demand making
the whole call bridge exists exactly when the representative can enter
the source formal and the remaining output bridge has a solution. -/
theorem represented_call_bridge_iff (source target : MonoTy) (repr : MonoTy) (rhs : CallProfile)
    (targetRead : callProfile target = some rhs) (represents : EmptyRep repr rhs.formal) :
    (∃ d, Accepts CastTable.empty source d ∧ CallCoherent d target) ↔
      ∃ lhs, callProfile source = some lhs ∧ Accepts CastTable.empty repr lhs.formal ∧
        ∃ d, Accepts CastTable.empty lhs.output d ∧ ObsCoherent d rhs.output := by
  constructor
  · rintro ⟨d,accepts,shares⟩
    have targetCalls : Accepts CastTable.empty target (.arrow repr .any) :=
      (call_profile_accepts_empty _ _ _).mpr
        ⟨rhs,targetRead,fun k q h => (represents k q).mpr h,FunctionOrder.acceptsAny _ _⟩
    have sourceCalls : Accepts CastTable.empty source (.arrow repr .any) := by
      intro k q h
      cases q
      case trivial => exact CastExtension.triv _ _ _
      case call supplied output =>
        exact accepts k _ (shares CastTable.empty k supplied output (targetCalls k _ h))
      all_goals cases k <;> cases h
    obtain ⟨lhs,sourceRead,sourceArg,_⟩ := (call_profile_accepts_empty _ _ _).mp sourceCalls
    have sample : Probe.holdsAt CastTable.empty 0 target (.call .never .trivial) :=
      (call_profile_exact _ _ _ _ _).mpr
        ⟨rhs,targetRead,True.intro,CastExtension.triv _ _ _⟩
    obtain ⟨projected,bottomRead,_⟩ := (demand_bottom_exact _ _ _ _).mp
      (shares CastTable.empty 0 .never .trivial sample)
    refine ⟨lhs,sourceRead,sourceArg,projected,?_,?_⟩
    · intro k q h
      have dCall := (demand_bottom_exact CastTable.empty k d q).mpr ⟨projected,bottomRead,h⟩
      obtain ⟨seen,exactRead,_,seenOut⟩ := (call_profile_exact _ _ _ _ _).mp (accepts k _ dCall)
      rw [sourceRead] at exactRead
      cases exactRead
      exact seenOut
    · intro c k obs h
      have emit := (call_profile_exact c k target .never obs).mpr
        ⟨rhs,targetRead,fits_never _ _ _,h⟩
      obtain ⟨seen,exactRead,seenOut⟩ := (demand_bottom_exact _ _ _ _).mp
        (shares c k .never obs emit)
      rw [bottomRead] at exactRead
      cases exactRead
      exact seenOut
  · rintro ⟨lhs,sourceRead,argOK,output,outputOK,outputCaptured⟩
    refine ⟨.arrow repr output,(call_profile_accepts_empty _ _ _).mpr
      ⟨lhs,sourceRead,argOK,outputOK⟩,?_⟩
    intro c k arg q actual
    obtain ⟨candidate,read,domain,result⟩ := (call_profile_exact c k target arg q).mp actual
    rw [targetRead] at read
    cases read
    cases k with
    | zero => exact ⟨True.intro,outputCaptured c 0 q result⟩
    | succ k =>
      exact ⟨fun test given => domain test ((represents k test).mp given),
        outputCaptured c (k+1) q result⟩

#print axioms represented_call_bridge_iff

def FullBridge (source target : MonoTy) : Prop :=
  ∃ demand, Accepts CastTable.empty source demand ∧ ObsCoherent demand target

/-- The finite producer head summary `some []` is exactly the branch
consisting of bottom (possibly repeated by joins). It sees every probe. -/
theorem bottom_profile_observes (t : MonoTy) (bottom : producerHeads t = some [])
    (c : CastTable) (k : Nat) (q : Probe) : Probe.holdsAt c k t q := by
  cases t with
  | param impossible => exact nomatch impossible
  | never => exact FunctionOrder.neverProbe c k q
  | union a b =>
    cases left : producerHeads a <;> cases right : producerHeads b <;>
      simp [producerHeads,left,right,List.append_eq_nil_iff] at bottom
    obtain ⟨rfl,rfl⟩ := bottom
    exact (DemandContainment.union_probe _ _ _ _ _).mpr
      ⟨bottom_profile_observes a left c k q,bottom_profile_observes b right c k q⟩
  | _ => simp [producerHeads] at bottom
termination_by sizeOf t

theorem bottom_bridge_iff (source target : MonoTy) (bottom : producerHeads target = some []) :
    FullBridge source target ↔ Accepts CastTable.empty source .never := by
  constructor
  · rintro ⟨d,enter,coheres⟩ k probe _
    exact enter k probe (coheres CastTable.empty k probe (bottom_profile_observes target bottom _ _ _))
  · intro fits
    exact ⟨.never,fits,fun c k q _ => FunctionOrder.neverProbe c k q⟩

def recordsProfile {p : Polarity} (t : Ty Empty p) : Bool :=
  match t with
  | .never | .record _ => true
  | .union l r => recordsProfile l && recordsProfile r
  | _ => false
termination_by structural t

theorem records_profile_exact (t : MonoTy) (c : CastTable) (k : Nat) :
    Probe.holdsAt c k t .records ↔ recordsProfile t = true := by
  cases t with
  | param impossible => exact nomatch impossible
  | union l r =>
    rw [DemandContainment.union_probe,records_profile_exact l,records_profile_exact r]
    simp [recordsProfile]
  | _ => cases k <;> simp [recordsProfile,Probe.holdsAt,Probe.step]
termination_by sizeOf t

theorem records_acceptance_exact (t : MonoTy) :
    Accepts CastTable.empty t (.record .nil) ↔ recordsProfile t = true := by
  refine ⟨fun fits => (records_profile_exact _ CastTable.empty 0).mp (fits 0 .records True.intro),?_⟩
  intro seen k q needed
  cases q
  case trivial => exact CastExtension.triv _ _ _
  case records => exact (records_profile_exact _ _ _).mpr seen
  all_goals cases k <;> cases needed

def FieldCoherent (demand : Demand) (target : MonoTy) (label : Nat) : Prop :=
  ∀ c k obs, Probe.holdsAt c k target (.field label obs) →
    Probe.holdsAt c k demand (.field label obs)

/-- The all-cast field bridge is exactly the full bridge between the two
first-visible payloads. Existence of the payloads follows from the trivial
field observation; their comparison appears at the original table and depth. -/
theorem field_bridge_iff (source target : MonoTy) (label : Nat) (rhs : MonoTy)
    (targetRead : producerField target label = some rhs) :
    (∃ d, Accepts CastTable.empty source d ∧ FieldCoherent d target label) ↔
      ∃ lhs, producerField source label = some lhs ∧ FullBridge lhs rhs := by
  constructor
  · rintro ⟨d,accepts,shares⟩
    have hasField (c : CastTable) (k : Nat) (q : Probe)
        (obs : Probe.holdsAt c k rhs q) : Probe.holdsAt c k target (.field label q) :=
      (producer_field_exact c k target label q).mpr (by simpa [targetRead,observed] using obs)
    have one := shares CastTable.empty 0 .trivial (hasField CastTable.empty 0 _
      (CastExtension.triv _ _ _))
    have first := (demand_field_exact CastTable.empty 0 d label .trivial).mp one
    cases dRead : demandField d label with
    | none => simp [dRead,observed] at first
    | some payload =>
      have second := (producer_field_exact CastTable.empty 0 source label .trivial).mp (accepts 0 _ one)
      cases sourceRead : producerField source label with
      | none => simp [sourceRead,observed] at second
      | some lhs =>
        refine ⟨lhs,rfl,payload,?_,?_⟩
        · intro k q h
          have visible := (demand_field_exact CastTable.empty k d label q).mpr
            (by simpa [dRead,observed] using h)
          have fromSource := (producer_field_exact CastTable.empty k source label q).mp
            (accepts k _ visible)
          simpa [sourceRead,observed] using fromSource
        · intro c k q h
          have visible := (demand_field_exact c k d label q).mp
            (shares c k q (hasField c k q h))
          simpa [dRead,observed] using visible
  · rintro ⟨lhs,sourceRead,d,accepts,coheres⟩
    refine ⟨.record (.cons label d .nil),?_,?_⟩
    · apply (producer_field_acceptance CastTable.empty source label d).mpr
      simpa [sourceRead,fitsProjected] using accepts
    · intro c k q h
      have field := (producer_field_exact c k target label q).mp h
      have upper : Probe.holdsAt c k rhs q := by simpa [targetRead,observed] using field
      exact (CastExtension.holds_field _ _ _ _ _).mpr
        ⟨d,by simp [CastExtension.fieldAt],coheres c k q upper⟩

/-- Candidate labels written anywhere in the current record surface.
Extra labels are harmless; actual presence is rechecked by producerField. -/
def writtenLabels {p : Polarity} (t : Ty Empty p) : List Nat :=
  match t with
  | .record fields => RecordDecision.labels fields
  | .union l r => writtenLabels l ++ writtenLabels r
  | _ => []
termination_by structural t

theorem field_occurs_or_bottom (t : MonoTy) (label : Nat) (field : MonoTy)
    (located : producerField t label = some field) :
    producerHeads t = some [] ∨ label ∈ writtenLabels t := by
  cases t with
  | param x => exact nomatch x
  | never => exact .inl rfl
  | record fields =>
    exact .inr (RecordDecision.labels_complete fields label field located)
  | union l r =>
    cases left : producerField l label <;> cases right : producerField r label <;>
      simp [producerField,andProducer,left,right] at located
    rcases field_occurs_or_bottom l label _ left with bottomL | writtenL
    · rcases field_occurs_or_bottom r label _ right with bottomR | writtenR
      · exact .inl (by simp [producerHeads,bottomL,bottomR])
      · exact .inr (List.mem_append_right _ writtenR)
    · exact .inr (List.mem_append_left _ writtenL)
  | _ => simp [producerField] at located
termination_by sizeOf t

#print axioms bottom_bridge_iff
#print axioms records_profile_exact
#print axioms field_bridge_iff
#print axioms field_occurs_or_bottom

/- True data/return depth: joins add no depth and arrow inputs are not
recursive descendants of an output-observation bridge. -/
mutual
  def observerHeight {p : Polarity} (t : Ty Empty p) : Nat :=
    match t with
    | .record fields => observerRowHeight fields + 1
    | .arrow _ output => observerHeight output + 1
    | .union l r => max (observerHeight l) (observerHeight r)
    | .inter l r => max (observerHeight l) (observerHeight r)
    | _ => 0
  termination_by structural t

  def observerRowHeight {p : Polarity} (fields : RecordTy Empty p) : Nat :=
    match fields with
    | .nil => 0
    | .cons _ value rest => max (observerHeight value) (observerRowHeight rest)
  termination_by structural fields
end

private theorem visible_height {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (value : Ty Empty p) (found : CastExtension.fieldAt fields label = some value) :
    observerHeight value ≤ observerRowHeight fields := by
  revert value found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => ∀ (t : Ty Empty p),
      CastExtension.fieldAt fs label = some t → observerHeight t ≤ observerRowHeight fs)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro p t found; simp [CastExtension.fieldAt] at found
  case cons =>
    intro p key t tail _ ih wanted found
    by_cases same : key = label
    · have eq : t = wanted := by simpa [CastExtension.fieldAt,same] using found
      subst wanted
      exact Nat.le_max_left _ _
    · have locate : CastExtension.fieldAt tail label = some wanted := by
        simpa [CastExtension.fieldAt,same] using found
      exact Nat.le_trans (ih _ locate) (Nat.le_max_right _ _)

private theorem merge_progress {x y left right : Nat} {bottomL bottomR : Prop}
    (l : x < left ∨ bottomL ∧ x = 0) (r : y < right ∨ bottomR ∧ y = 0) :
    max x y < max left right ∨ (bottomL ∧ bottomR) ∧ max x y = 0 := by
  rcases l with l | ⟨hL,rfl⟩ <;> rcases r with r | ⟨hR,rfl⟩
  · exact .inl (Nat.max_lt.mpr
      ⟨Nat.lt_of_lt_of_le l (Nat.le_max_left _ _),Nat.lt_of_lt_of_le r (Nat.le_max_right _ _)⟩)
  · exact .inl (Nat.max_lt.mpr
      ⟨Nat.lt_of_lt_of_le l (Nat.le_max_left _ _),
        Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt l) (Nat.le_max_left _ _)⟩)
  · exact .inl (Nat.max_lt.mpr
      ⟨Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt r) (Nat.le_max_right _ _),
        Nat.lt_of_lt_of_le r (Nat.le_max_right _ _)⟩)
  · exact .inr ⟨⟨hL,hR⟩,rfl⟩

theorem field_height_progress (t : MonoTy) (label : Nat) (q : MonoTy)
    (found : producerField t label = some q) :
    observerHeight q < observerHeight t ∨ producerHeads t = some [] ∧ observerHeight q = 0 := by
  cases t with
  | param x => exact nomatch x
  | never =>
    cases found
    exact .inr ⟨rfl,rfl⟩
  | record fields =>
    exact .inl (Nat.lt_succ_of_le (visible_height fields label q found))
  | union l r =>
    cases first : producerField l label <;> cases last : producerField r label <;>
      simp [producerField,andProducer,first,last] at found
    subst q
    have merged := merge_progress (field_height_progress l _ _ first) (field_height_progress r _ _ last)
    rcases merged with progress | ⟨⟨bl,br⟩,zero⟩
    · exact .inl progress
    · exact .inr ⟨by simp [producerHeads,bl,br],zero⟩
  | _ => simp [producerField] at found
termination_by sizeOf t

theorem call_height_progress (t : MonoTy) (q : CallProfile) (found : callProfile t = some q) :
    observerHeight q.output < observerHeight t ∨ producerHeads t = some [] ∧ observerHeight q.output = 0 := by
  cases t with
  | param x => exact nomatch x
  | never =>
    cases found
    exact .inr ⟨rfl,rfl⟩
  | arrow i o =>
    cases found
    exact .inl (Nat.lt_succ_self _)
  | union l r =>
    cases first : callProfile l <;> cases last : callProfile r <;>
      simp [callProfile,first,last] at found
    subst q
    have merged := merge_progress (call_height_progress l _ first) (call_height_progress r _ last)
    rcases merged with progress | ⟨⟨bl,br⟩,zero⟩
    · exact .inl progress
    · exact .inr ⟨by simp [producerHeads,bl,br],zero⟩
  | _ => simp [callProfile] at found
termination_by sizeOf t

def representFormal (d : Demand) : Option MonoTy := RecordDecision.rigid (RecordMeet.prepare d)

theorem represent_formal_exact {d : Demand} {p : MonoTy} (found : representFormal d = some p) :
    EmptyRep p d := by
  intro k q
  exact ((RecordDecision.rigid_represents _ _ found) k q).symm.trans
    (RecordMeet.prepare_obs d CastTable.empty k q)

#print axioms observerHeight
#print axioms field_height_progress
#print axioms call_height_progress
#print axioms represent_formal_exact

private def together : List Demand → Demand
  | [] => .any
  | d::ds => .inter d (together ds)

private theorem together_accepts (p : MonoTy) (xs : List Demand)
    (h : ∀ d ∈ xs, Accepts CastTable.empty p d) :
    Accepts CastTable.empty p (together xs) := by
  induction xs with
  | nil => exact FunctionOrder.acceptsAny _ _
  | cons d rest ih =>
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨h d List.mem_cons_self,ih (fun q used => h q (List.mem_cons_of_mem _ used))⟩

private theorem together_observes {c : CastTable} {k : Nat} {test : Probe}
    {xs : List Demand} {d : Demand} (used : d ∈ xs) (seen : Probe.holdsAt c k d test) :
    Probe.holdsAt c k (together xs) test := by
  induction xs with
  | nil => cases used
  | cons h rest ih =>
    apply (Order.demand_inter_probes _ _ _ _ _).mpr
    rcases List.mem_cons.mp used with rfl | later
    · exact .inl seen
    · exact .inr (ih later)

private def collectDemands (selector : Nat → Option Demand) : List Nat → Option (List Demand)
  | [] => some []
  | l::rest => do
    let a ← selector l
    let b ← collectDemands selector rest
    some (a::b)

private theorem collect_members {selector : Nat → Option Demand} {labels : List Nat} {ds : List Demand}
    (done : collectDemands selector labels = some ds) (d : Demand) :
    d ∈ ds ↔ ∃ l ∈ labels, selector l = some d := by
  induction labels generalizing ds with
  | nil =>
    cases done
    simp
  | cons l rest ih =>
    cases first : selector l <;> cases restRead : collectDemands selector rest <;>
      simp [collectDemands,first,restRead] at done
    subst ds
    rw [List.mem_cons,ih restRead]
    constructor
    · rintro (rfl | ⟨n,restHit,read⟩)
      · exact ⟨l,List.mem_cons_self,first⟩
      · exact ⟨n,List.mem_cons_of_mem _ restHit,read⟩
    · rintro ⟨n,nSeen,read⟩
      rcases List.mem_cons.mp nSeen with left | right
      · subst n
        rw [first] at read
        exact .inl (Option.some.inj read).symm
      · exact .inr ⟨n,right,read⟩

private theorem collect_at {selector : Nat → Option Demand} {xs : List Nat} {ds : List Demand}
    (read : collectDemands selector xs = some ds) {label : Nat} (inList : label ∈ xs) :
    ∃ goal, selector label = some goal := by
  induction xs generalizing ds with
  | nil => cases inList
  | cons l rest ih =>
    cases first : selector l <;> cases tail : collectDemands selector rest <;>
      simp [collectDemands,first,tail] at read
    rcases List.mem_cons.mp inList with rfl | later
    · exact ⟨_,first⟩
    · exact ih tail later

private theorem collect_complete {selector : Nat → Option Demand} {labels : List Nat}
    (all : ∀ l ∈ labels, (selector l).isSome = true) :
    (collectDemands selector labels).isSome = true := by
  induction labels with
  | nil => rfl
  | cons l rest ih =>
    have a := all l List.mem_cons_self
    have b := ih (fun n h => all n (List.mem_cons_of_mem _ h))
    cases x : selector l <;> cases y : collectDemands selector rest <;>
      simp_all [collectDemands]

private def markerDemand (source target : MonoTy) : Option Demand :=
  if recordsProfile target then
    if recordsProfile source then some (.record .nil) else none
  else some .any

private def fieldPart (sub : MonoTy → MonoTy → Option Demand)
    (source target : MonoTy) (label : Nat) : Option Demand :=
  match producerField target label with
  | none => some .any
  | some q => do
    let p ← producerField source label
    let d ← sub p q
    some (.record (.cons label d .nil))

private def callPart (sub : MonoTy → MonoTy → Option Demand)
    (source target : MonoTy) : Option Demand :=
  match callProfile target with
  | none => some .any
  | some q => do
    let repr ← representFormal q.formal
    let p ← callProfile source
    if GroundCheck.accepts repr p.formal then
      let d ← sub p.output q.output
      some (.arrow repr d)
    else none

private theorem marker_part_sound {p q : MonoTy} {d : Demand}
    (done : markerDemand p q = some d) :
    Accepts CastTable.empty p d ∧
      ∀ c k, Probe.holdsAt c k q .records → Probe.holdsAt c k d .records := by
  cases right : recordsProfile q with
  | false =>
    simp [markerDemand,right] at done
    subst d
    refine ⟨FunctionOrder.acceptsAny _ _,fun c k h => ?_⟩
    have absurd := (records_profile_exact q c k).mp h
    simp [right] at absurd
  | true =>
    cases left : recordsProfile p with
    | false => simp [markerDemand,right,left] at done
    | true =>
      simp [markerDemand,right,left] at done
      subst d
      exact ⟨(records_acceptance_exact p).mpr left,fun c k _ => by cases k <;> exact True.intro⟩

private theorem field_part_sound {sub : MonoTy → MonoTy → Option Demand} {p q : MonoTy}
    {label : Nat} {d : Demand}
    (ih : ∀ p q d, sub p q = some d → Accepts CastTable.empty p d ∧ ObsCoherent d q)
    (done : fieldPart sub p q label = some d) :
    Accepts CastTable.empty p d ∧ FieldCoherent d q label := by
  cases right : producerField q label with
  | none =>
    simp [fieldPart,right] at done
    subst d
    refine ⟨FunctionOrder.acceptsAny _ _,fun c k obs h => ?_⟩
    have no := (producer_field_exact c k q label obs).mp h
    simp [right,observed] at no
  | some rhs =>
    cases left : producerField p label with
    | none => simp [fieldPart,right,left] at done
    | some lhs =>
      cases picked : sub lhs rhs with
      | none => simp [fieldPart,right,left,picked] at done
      | some d' =>
        simp [fieldPart,right,left,picked] at done
        subst d
        have proved := ih _ _ _ picked
        refine ⟨(producer_field_acceptance CastTable.empty p label d').mpr
          (by simpa [left,fitsProjected] using proved.1),?_⟩
        intro c k obs h
        have shows := (producer_field_exact c k q label obs).mp h
        exact (CastExtension.holds_field _ _ _ _ _).mpr
          ⟨d',by simp [CastExtension.fieldAt],proved.2 c k obs (by simpa [right,observed] using shows)⟩

private theorem call_part_sound {sub : MonoTy → MonoTy → Option Demand} {p q : MonoTy}
    {d : Demand} (ih : ∀ p q d, sub p q = some d → Accepts CastTable.empty p d ∧ ObsCoherent d q)
    (done : callPart sub p q = some d) :
    Accepts CastTable.empty p d ∧ CallCoherent d q := by
  cases right : callProfile q with
  | none =>
    simp [callPart,right] at done
    subst d
    refine ⟨FunctionOrder.acceptsAny _ _,fun c k supplied obs hit => ?_⟩
    obtain ⟨_,no,_,_⟩ := (call_profile_exact c k q supplied obs).mp hit
    simp [right] at no
  | some rhs =>
    cases anchor : representFormal rhs.formal with
    | none => simp [callPart,right,anchor] at done
    | some repr =>
      cases left : callProfile p with
      | none => simp [callPart,right,anchor,left] at done
      | some lhs =>
        by_cases fits : GroundCheck.accepts repr lhs.formal = true
        · cases step : sub lhs.output rhs.output with
          | none => simp [callPart,right,anchor,left,step] at done
          | some output =>
            simp [callPart,right,anchor,left,fits,step] at done
            subst d
            have pProof := ih _ _ _ step
            refine ⟨(call_profile_accepts_empty p repr output).mpr
              ⟨lhs,left,(GroundCheck.accepts_iff _ _).mp fits,pProof.1⟩,?_⟩
            have rep := represent_formal_exact anchor
            intro c k ar obs hit
            obtain ⟨_,found,domain,ret⟩ := (call_profile_exact c k q ar obs).mp hit
            rw [right] at found
            cases found
            cases k with
            | zero => exact ⟨True.intro,pProof.2 c 0 obs ret⟩
            | succ k => exact ⟨fun test seen => domain test ((rep k test).mp seen),pProof.2 c (k+1) obs ret⟩
        · simp [callPart,right,anchor,left,fits] at done

private def bridgeStep (sub : MonoTy → MonoTy → Option Demand) (source target : MonoTy) :
    Option Demand := do
  let root ← atomicDemand source target
  let shape ← markerDemand source target
  let call ← callPart sub source target
  let fields ← collectDemands (fieldPart sub source target) (writtenLabels target)
  some (together (root::shape::call::fields))

theorem bridge_step_correct {sub : MonoTy → MonoTy → Option Demand} {p q : MonoTy}
    {d : Demand} (notBottom : producerHeads q ≠ some [])
    (ih : ∀ p q d, sub p q = some d → Accepts CastTable.empty p d ∧ ObsCoherent d q)
    (done : bridgeStep sub p q = some d) :
    Accepts CastTable.empty p d ∧ ObsCoherent d q := by
  cases rooted : atomicDemand p q <;> cases marked : markerDemand p q <;>
    cases called : callPart sub p q <;> cases fields : collectDemands (fieldPart sub p q) (writtenLabels q) <;>
    simp [bridgeStep,rooted,marked,called,fields] at done
  subst d
  rename_i root marker calls others
  have a := atomic_demand_constructs rooted
  have r := marker_part_sound marked
  have c := call_part_sound ih called
  refine ⟨together_accepts _ _ ?_,?_⟩
  · intro d used
    simp only [List.mem_cons] at used
    rcases used with rfl | rfl | rfl | later
    · exact a.1
    · exact r.1
    · exact c.1
    · obtain ⟨label,_,read⟩ := (collect_members fields _).mp later
      exact (field_part_sound ih read).1
  · intro table k qprobe h
    have fromAtom (head : Head) (seen : Probe.holdsAt table k q (headProbe head)) :=
      together_observes (xs := root::marker::calls::others)
        (d := root) List.mem_cons_self (a.2 table k head seen)
    cases qprobe
    case trivial => exact CastExtension.triv _ _ _
    case int => exact fromAtom .int h
    case bool => exact fromAtom .bool h
    case unit => exact fromAtom .unit h
    case nominal family => exact fromAtom (.nominal family) h
    case records =>
      exact together_observes (List.mem_cons_of_mem _ List.mem_cons_self) (r.2 table k h)
    case call arg out =>
      exact together_observes (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        (c.2 table k arg out h)
    case field label out =>
      have visible := (producer_field_exact table k q label out).mp h
      cases read : producerField q label with
      | none => simp [read,observed] at visible
      | some rhs =>
        have known := (field_occurs_or_bottom q label rhs read).resolve_left notBottom
        obtain ⟨goal,passed⟩ := collect_at fields known
        have member := (collect_members fields _).mpr ⟨label,known,passed⟩
        exact together_observes
          (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ member)))
          ((field_part_sound ih passed).2 table k out h)

theorem bridge_step_complete (sub : MonoTy → MonoTy → Option Demand) (source target : MonoTy)
    (fieldDone : ∀ label ∈ writtenLabels target, ∀ p q,
      producerField target label = some q → FullBridge p q → (sub p q).isSome = true)
    (callDone : ∀ rhs, callProfile target = some rhs →
      (representFormal rhs.formal).isSome = true ∧
        ∀ p, FullBridge p rhs.output → (sub p rhs.output).isSome = true)
    (witness : FullBridge source target) : (bridgeStep sub source target).isSome = true := by
  rcases witness with ⟨d,gives,keeps⟩
  have atomic : (atomicDemand source target).isSome = true :=
    atomic_demand_complete ⟨d,gives,fun c k h => keeps c k (headProbe h)⟩
  have marker : (markerDemand source target).isSome = true := by
    cases recordRight : recordsProfile target with
    | false => simp [markerDemand,recordRight]
    | true =>
      have hit := (records_profile_exact _ CastTable.empty 0).mpr recordRight
      have recordLeft := (records_profile_exact _ CastTable.empty 0).mp
        (gives 0 .records (keeps _ _ .records hit))
      simp [markerDemand,recordRight,recordLeft]
  have fields : (collectDemands (fieldPart sub source target) (writtenLabels target)).isSome = true := by
    apply collect_complete
    intro label mem
    cases right : producerField target label with
    | none => simp [fieldPart,right]
    | some rhs =>
      have model : ∃ d', Accepts CastTable.empty source d' ∧ FieldCoherent d' target label :=
        ⟨d,gives,fun c k test => keeps c k (.field label test)⟩
      obtain ⟨lhs,left,bridge⟩ := (field_bridge_iff source target label rhs right).mp model
      have yes := fieldDone label mem lhs rhs right bridge
      cases chosen : sub lhs rhs <;> simp_all [fieldPart]
  have calls : (callPart sub source target).isSome = true := by
    cases right : callProfile target with
    | none => simp [callPart,right]
    | some rhs =>
      obtain ⟨has,subDone⟩ := callDone rhs right
      cases representation : representFormal rhs.formal with
      | none => simp [representation] at has
      | some repr =>
        obtain ⟨lhs,left,argOK,output⟩ := (represented_call_bridge_iff source target repr rhs right
          (represent_formal_exact representation)).mp ⟨d,gives,fun c k arg obs => keeps c k (.call arg obs)⟩
        have needed := (GroundCheck.accepts_iff _ _).mpr argOK
        have yes := subDone _ output
        cases chosen : sub lhs.output rhs.output <;> simp_all [callPart]
  cases a : atomicDemand source target <;> cases r : markerDemand source target <;>
    cases f : collectDemands (fieldPart sub source target) (writtenLabels target) <;>
    cases c : callPart sub source target <;>
    simp_all [bridgeStep]

/-- A checked representation condition for the recursive bridge. The depth
argument is derived from the written output shape by the public wrapper. -/
def representableWithin : Nat → MonoTy → Bool
  | 0,_ => false
  | n+1,t =>
    if producerHeads t = some [] then true
    else (writtenLabels t).all (fun label =>
      match producerField t label with
      | none => true
      | some output => representableWithin n output) &&
      match callProfile t with
      | none => true
      | some p => (representFormal p.formal).isSome && representableWithin n p.output

private def demandWithin : Nat → MonoTy → MonoTy → Option Demand
  | 0,_,_ => none
  | n+1,source,target =>
    if producerHeads target = some [] then
      if GroundCheck.accepts source .never then some .never else none
    else bridgeStep (demandWithin n) source target

theorem demand_within_sound (n : Nat) {source target : MonoTy} {demand : Demand}
    (done : demandWithin n source target = some demand) :
    Accepts CastTable.empty source demand ∧ ObsCoherent demand target := by
  induction n generalizing source target demand with
  | zero => simp [demandWithin] at done
  | succ n ih =>
    by_cases bottom : producerHeads target = some []
    · by_cases fits : GroundCheck.accepts source .never = true
      · simp [demandWithin,bottom,fits] at done
        subst demand
        exact ⟨(GroundCheck.accepts_iff _ _).mp fits,fun c k p _ => FunctionOrder.neverProbe c k p⟩
      · simp [demandWithin,bottom,fits] at done
    · exact bridge_step_correct bottom (fun _ _ _ got => ih got)
        (by simpa [demandWithin,bottom] using done)

theorem demand_within_complete (n : Nat) {source target : MonoTy}
    (permitted : representableWithin n target = true) (witness : FullBridge source target) :
    (demandWithin n source target).isSome = true := by
  induction n generalizing source target with
  | zero => simp [representableWithin] at permitted
  | succ n ih =>
    by_cases bottom : producerHeads target = some []
    · have h := (GroundCheck.accepts_iff source .never).mpr ((bottom_bridge_iff source target bottom).mp witness)
      simp [demandWithin,bottom,h]
    · have pieces := Bool.and_eq_true_iff.mp
        (show ((writtenLabels target).all (fun label =>
          match producerField target label with
          | none => true
          | some output => representableWithin n output) &&
          match callProfile target with
          | none => true
          | some p => (representFormal p.formal).isSome && representableWithin n p.output) = true by
            simpa [representableWithin,bottom] using permitted)
      have step : (bridgeStep (demandWithin n) source target).isSome = true := by
        apply bridge_step_complete _ _ _ _ _ witness
        · intro label written lhs rhs located solved
          have check := List.all_eq_true.mp pieces.1 label written
          rw [located] at check
          exact ih check solved
        · intro rhs located
          have check := pieces.2
          rw [located] at check
          rcases Bool.and_eq_true_iff.mp check with ⟨rep,child⟩
          exact ⟨rep,fun _ solve => ih child solve⟩
      simpa [demandWithin,bottom] using step

/-- The executable construction applies the structural bound; no caller
chooses an exploration budget. Outside the proved coverage, none is
inconclusive and is not a negative verdict. -/
def constructBridge (source target : MonoTy) : Option Demand :=
  demandWithin (observerHeight target + 1) source target

def canConstructBridge (target : MonoTy) : Bool :=
  representableWithin (observerHeight target + 1) target

theorem construct_bridge_returns {source target : MonoTy} {d : Demand}
    (done : constructBridge source target = some d) :
    Accepts CastTable.empty source d ∧ ObsCoherent d target :=
  demand_within_sound _ done

theorem construct_bridge_exact (source target : MonoTy) (covered : canConstructBridge target = true) :
    (constructBridge source target).isSome = true ↔ FullBridge source target := by
  constructor
  · intro yes
    cases hit : constructBridge source target with
    | none => simp [hit] at yes
    | some d => exact ⟨d,construct_bridge_returns hit⟩
  · exact demand_within_complete _ covered

#print axioms constructBridge
#print axioms construct_bridge_returns
#print axioms construct_bridge_exact

private theorem bridge_step_congr (subA subB : MonoTy → MonoTy → Option Demand)
    (source target : MonoTy)
    (fields : ∀ l p q, producerField source l = some p → producerField target l = some q →
      subA p q = subB p q)
    (calls : ∀ p q, callProfile source = some p → callProfile target = some q →
      subA p.output q.output = subB p.output q.output) :
    bridgeStep subA source target = bridgeStep subB source target := by
  have fieldEq : fieldPart subA source target = fieldPart subB source target := by
    funext label
    cases right : producerField target label with
    | none => simp [fieldPart,right]
    | some q =>
      cases left : producerField source label with
      | none => simp [fieldPart,right,left]
      | some p => simp [fieldPart,right,left,fields label p q left right]
  have callEq : callPart subA source target = callPart subB source target := by
    cases right : callProfile target with
    | none => simp [callPart,right]
    | some q =>
      cases left : callProfile source with
      | none => simp [callPart,right,left]
      | some p =>
        simp [callPart,right,left,calls p q left right]
  simp [bridgeStep,fieldEq,callEq]

/-- Increasing the supplied structural rank above the written producer
height changes neither represented coverage nor the returned finite model. -/
theorem representable_rank_stable (target : MonoTy) (a b : Nat)
    (roomA : observerHeight target < a) (roomB : observerHeight target < b) :
    representableWithin a target = representableWithin b target := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      by_cases bottom : producerHeads target = some []
      · simp [representableWithin,bottom]
      · have fieldEq :
          (fun label => match producerField target label with
             | none => true
             | some q => representableWithin a q) =
          (fun label => match producerField target label with
             | none => true
             | some q => representableWithin b q) := by
          funext l
          cases found : producerField target l with
          | none => rfl
          | some rhs =>
            have smaller := (field_height_progress target l rhs found).resolve_right (fun h => bottom h.1)
            have canA : observerHeight rhs < a :=
              Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomA)
            have canB : observerHeight rhs < b :=
              Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomB)
            exact representable_rank_stable rhs a b canA canB
        have callEq :
          (match callProfile target with
           | none => true
           | some q => (representFormal q.formal).isSome && representableWithin a q.output) =
          (match callProfile target with
           | none => true
           | some q => (representFormal q.formal).isSome && representableWithin b q.output) := by
          cases found : callProfile target with
          | none => rfl
          | some rhs =>
            have smaller := (call_height_progress target rhs found).resolve_right (fun h => bottom h.1)
            have canA : observerHeight rhs.output < a :=
              Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomA)
            have canB : observerHeight rhs.output < b :=
              Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomB)
            exact congrArg (fun x => (representFormal rhs.formal).isSome && x)
              (representable_rank_stable rhs.output a b canA canB)
        simp [representableWithin,bottom,fieldEq,callEq]
termination_by observerHeight target
decreasing_by all_goals assumption

theorem bridge_rank_stable (source target : MonoTy) (a b : Nat)
    (roomA : observerHeight target < a) (roomB : observerHeight target < b) :
    demandWithin a source target = demandWithin b source target := by
  cases a with
  | zero => omega
  | succ a =>
    cases b with
    | zero => omega
    | succ b =>
      by_cases bottom : producerHeads target = some []
      · simp [demandWithin,bottom]
      · simp only [demandWithin,bottom,↓reduceIte]
        apply bridge_step_congr
        · intro label lhs rhs _ read
          have smaller := (field_height_progress target label rhs read).resolve_right (fun h => bottom h.1)
          have canA : observerHeight rhs < a :=
            Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomA)
          have canB : observerHeight rhs < b :=
            Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomB)
          exact bridge_rank_stable lhs rhs a b canA canB
        · intro lhs rhs _ read
          have smaller := (call_height_progress target rhs read).resolve_right (fun h => bottom h.1)
          have canA : observerHeight rhs.output < a :=
            Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomA)
          have canB : observerHeight rhs.output < b :=
            Nat.lt_of_lt_of_le smaller (Nat.lt_succ_iff.mp roomB)
          exact bridge_rank_stable lhs.output rhs.output a b canA canB
termination_by observerHeight target
decreasing_by all_goals assumption

/-- Distinct atomic demands can require a simultaneous observation that
no finite producer represents exactly. A producer observing both atoms
at the empty table is bottom and therefore observes a third atom too. -/
theorem two_atomic_formals_have_no_rep (x y z : Head)
    (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z) (p : MonoTy) :
    ¬ EmptyRep p (.inter (headType .demand x) (headType .demand y)) := by
  intro rep
  let c := CastTable.empty
  have obsX : Probe.holdsAt c 0 p (headProbe x) :=
    (rep 0 _).mpr ((Order.demand_inter_probes _ _ _ _ _).mpr
      (.inl ((atom_probe_exact c 0 .demand x x).mpr (.inl rfl))))
  have obsY : Probe.holdsAt c 0 p (headProbe y) :=
    (rep 0 _).mpr ((Order.demand_inter_probes _ _ _ _ _).mpr
      (.inr ((atom_probe_exact c 0 .demand y y).mpr (.inl rfl))))
  obtain ⟨basis,headCount,readX⟩ := (producer_heads_exact c 0 p x).mp obsX
  obtain ⟨other,headAgain,readY⟩ := (producer_heads_exact c 0 p y).mp obsY
  rw [headCount] at headAgain
  cases headAgain
  cases basis with
  | cons first rest =>
    have l := (readX first List.mem_cons_self).resolve_right id
    have r := (readY first List.mem_cons_self).resolve_right id
    exact xy (l.symm.trans r)
  | nil =>
    have obsZ := bottom_profile_observes p headCount c 0 (headProbe z)
    rcases (Order.demand_inter_probes _ _ _ _ _).mp ((rep 0 _).mp obsZ) with seesX | seesY
    · exact xz (((atom_probe_exact c 0 .demand x z).mp seesX).resolve_right id)
    · exact yz (((atom_probe_exact c 0 .demand y z).mp seesY).resolve_right id)

#print axioms representable_rank_stable
#print axioms bridge_rank_stable
#print axioms two_atomic_formals_have_no_rep

/-- Both extrema refer to full same-table observation inclusion. Only
admissibility of an argument or demand is checked at the empty table. -/
def GreatestDemand (p : MonoTy) (d : Demand) : Prop :=
  Accepts CastTable.empty p d ∧
    ∀ other, Accepts CastTable.empty p other → DemandContainment.Includes other d

def LeastProducer (d : Demand) (p : MonoTy) : Prop :=
  Accepts CastTable.empty p d ∧
    ∀ other, Accepts CastTable.empty other d → DemandContainment.Includes p other

/-- Once the greatest admissible demand is known, the existential
observation bridge reduces to comparing the upper against that demand. -/
theorem greatest_demand_decouples {source : MonoTy} {greatest : Demand}
    (optimal : GreatestDemand source greatest) (target : MonoTy) :
    FullBridge source target ↔ ObsCoherent greatest target := by
  constructor
  · rintro ⟨d,fits,covers⟩ c k q goal
    exact optimal.2 d fits c k q (covers c k q goal)
  · exact fun h => ⟨greatest,optimal.1,h⟩

private def nonCallProbe : Probe → Prop
  | .trivial | .call .. => False
  | _ => True

private theorem callable_nonBottom_has_no_other (t : MonoTy) (p : CallProfile)
    (known : callProfile t = some p) (live : producerHeads t ≠ some [])
    (table : CastTable) (depth : Nat) (q : Probe) (other : nonCallProbe q) :
    ¬ Probe.holdsAt table depth t q := by
  cases t with
  | param x => exact nomatch x
  | never => exact False.elim (live rfl)
  | arrow i o =>
    cases depth <;> cases q <;> simp_all [nonCallProbe,Probe.holdsAt,Probe.step]
  | union l r =>
    cases left : callProfile l <;> cases right : callProfile r <;>
      simp [callProfile,left,right] at known
    intro both
    have hits := (DemandContainment.union_probe _ _ _ _ _).mp both
    by_cases bottomL : producerHeads l = some []
    · have activeR : producerHeads r ≠ some [] := by
        intro bottomR
        exact live (by simp [producerHeads,bottomL,bottomR])
      exact callable_nonBottom_has_no_other r _ right activeR table depth q other hits.2
    · exact callable_nonBottom_has_no_other l _ left bottomL table depth q other hits.1
  | _ => simp [callProfile] at known
termination_by sizeOf t

private theorem any_included {p : Polarity} (t : Ty Empty p) :
    DemandContainment.Includes .any t := by
  intro c k q h
  cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | cases h

private theorem callable_greatest_covers (t : MonoTy) (p : CallProfile)
    (known : callProfile t = some p) (live : producerHeads t ≠ some [])
    (argument : MonoTy) (result : Demand)
    (least : LeastProducer p.formal argument) (greatest : GreatestDemand p.output result)
    (d : Demand) (accepted : Accepts CastTable.empty t d) :
    DemandContainment.Includes d (.arrow argument result) := by
  cases d with
  | param x => exact nomatch x
  | any => exact any_included _
  | never =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 .int True.intro
      (accepted 0 .int True.intro))
  | int =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 .int True.intro
      (accepted 0 .int (Or.inl rfl)))
  | bool =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 .bool True.intro
      (accepted 0 .bool (Or.inl rfl)))
  | unit =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 .unit True.intro
      (accepted 0 .unit (Or.inl rfl)))
  | nominal family =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 (.nominal family) True.intro
      (accepted 0 (.nominal family) (Or.inl rfl)))
  | record fields =>
    exact False.elim (callable_nonBottom_has_no_other t p known live CastTable.empty 0 .records True.intro
      (accepted 0 .records True.intro))
  | inter l r =>
    obtain ⟨left,right⟩ := (Order.accepts_inter_iff _ _ _ _).mp accepted
    intro c k q h
    rcases (Order.demand_inter_probes _ _ _ _ _).mp h with lhs | rhs
    · exact callable_greatest_covers t p known live argument result least greatest l left c k q lhs
    · exact callable_greatest_covers t p known live argument result least greatest r right c k q rhs
  | arrow input output =>
    obtain ⟨shape,read,formals,outputs⟩ := (call_profile_accepts_empty t input output).mp accepted
    rw [known] at read
    cases read
    exact (DemandContainment.demand_arrow_iff input argument output result).mpr
      ⟨least.2 input formals CastTable.empty,greatest.2 output outputs⟩
termination_by sizeOf d

/-- Greatest demand for any non-bottom producer with a call profile.
The formal needs only its least producer envelope, not an exact producer
representation. In particular this applies to intersected formals. -/
theorem greatest_demand_for_calls (t : MonoTy) (p : CallProfile) (known : callProfile t = some p)
    (live : producerHeads t ≠ some []) (argument : MonoTy) (result : Demand)
    (least : LeastProducer p.formal argument) (greatest : GreatestDemand p.output result) :
    GreatestDemand t (.arrow argument result) := by
  refine ⟨(call_profile_accepts_empty _ _ _).mpr ⟨p,known,least.1,greatest.1⟩,?_⟩
  exact fun d h => callable_greatest_covers t p known live argument result least greatest d h

structure RequiredCallProfile where
  arguments : MonoTy
  returns : Demand

/-- A demand surface consisting only of top, arrows and their
intersections. The exact result here is acceptance, not an
observation-equivalent collapse of a union of call relations. -/
def ArrowSurface {p : Polarity} (t : Ty Empty p) : Prop :=
  match t with
  | .any | .arrow _ _ => True
  | .inter l r => ArrowSurface l ∧ ArrowSurface r
  | _ => False
termination_by structural t

def requiredCalls {p : Polarity} (t : Ty Empty p) : Option RequiredCallProfile :=
  match t with
  | .arrow a r =>
    match p with
    | .producer => none
    | .demand => some ⟨a,r⟩
  | .inter l r =>
    match requiredCalls l,requiredCalls r with
    | none,r => r
    | l,none => l
    | some l,some r => some ⟨.union l.arguments r.arguments,.inter l.returns r.returns⟩
  | _ => none
termination_by structural t

private def doesCalls (p : MonoTy) (q : Option RequiredCallProfile) : Prop :=
  match q with
  | none => True
  | some q => ∃ pf, callProfile p = some pf ∧
      Accepts CastTable.empty q.arguments pf.formal ∧ Accepts CastTable.empty pf.output q.returns

theorem required_calls_acceptance (p : MonoTy) (target : Demand) (shape : ArrowSurface target) :
    Accepts CastTable.empty p target ↔ doesCalls p (requiredCalls target) := by
  cases target with
  | param x => exact nomatch x
  | any => exact ⟨fun _ => True.intro,fun _ => FunctionOrder.acceptsAny _ _⟩
  | arrow input ret => exact call_profile_accepts_empty _ _ _
  | inter l r =>
    obtain ⟨leftShape,rightShape⟩ := shape
    rw [Order.accepts_inter_iff,required_calls_acceptance p l leftShape,required_calls_acceptance p r rightShape]
    cases left : requiredCalls l <;> cases right : requiredCalls r <;>
      simp [requiredCalls,doesCalls,left,right]
    constructor
    · rintro ⟨⟨a,readA,entA,outA⟩,⟨b,readB,entB,outB⟩⟩
      rw [readA] at readB
      cases readB
      exact ⟨a,readA,(Order.accepts_union_iff _ _ _ _).mpr ⟨entA,entB⟩,
        (Order.accepts_inter_iff _ _ _ _).mpr ⟨outA,outB⟩⟩
    · rintro ⟨a,read,enter,output⟩
      obtain ⟨eA,eB⟩ := (Order.accepts_union_iff _ _ _ _).mp enter
      obtain ⟨oA,oB⟩ := (Order.accepts_inter_iff _ _ _ _).mp output
      exact ⟨⟨a,read,eA,oA⟩,⟨a,read,eB,oB⟩⟩
  | _ => cases shape
termination_by sizeOf target

/-- Least producer for any intersection of arrows, once the two smaller
extremal problems are solved. Call domains meet via the greatest
admissible demand of their argument join; outputs use the least
producer of their demand intersection. -/
theorem least_producer_for_call_requirements (d : Demand) (shape : ArrowSurface d)
    (profile : RequiredCallProfile) (read : requiredCalls d = some profile)
    (input : Demand) (output : MonoTy)
    (greatest : GreatestDemand profile.arguments input)
    (least : LeastProducer profile.returns output) :
    LeastProducer d (.arrow input output) := by
  constructor
  · apply (required_calls_acceptance _ _ shape).mpr
    rw [read]
    exact ⟨⟨input,output⟩,rfl,greatest.1,least.1⟩
  · intro other accepted
    have condition := (required_calls_acceptance other _ shape).mp accepted
    rw [read] at condition
    obtain ⟨lhs,lhsRead,canEnter,observed⟩ := condition
    have domain := greatest.2 lhs.formal canEnter
    have codomain := least.2 lhs.output observed
    intro c k q h
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case call a obs =>
      apply (call_profile_exact _ _ _ _ _).mpr
      refine ⟨lhs,lhsRead,?_,?_⟩
      · cases k with
        | zero => exact True.intro
        | succ k => exact fun test needed => h.1 test (domain CastTable.empty k test needed)
      · cases k with
        | zero => exact codomain c 0 obs h.2
        | succ k => exact codomain c (k+1) obs h.2
    all_goals cases k <;> cases h

theorem at_least_two_atomic_demands_is_bottom (p : MonoTy) (x y : Head) (different : x ≠ y)
    (seenX : Probe.holdsAt CastTable.empty 0 p (headProbe x))
    (seenY : Probe.holdsAt CastTable.empty 0 p (headProbe y)) : producerHeads p = some [] := by
  obtain ⟨basis,both,left⟩ := (producer_heads_exact _ _ _ _).mp seenX
  obtain ⟨second,eq,right⟩ := (producer_heads_exact _ _ _ _).mp seenY
  rw [both] at eq
  cases eq
  cases basis with
  | nil => exact both
  | cons head tail =>
    exact False.elim (different
      (((left head List.mem_cons_self).resolve_right id).symm.trans
        ((right head List.mem_cons_self).resolve_right id)))

theorem least_producer_of_incompatible_heads (x y : Head) (different : x ≠ y) :
    LeastProducer (.inter (headType .demand x) (headType .demand y)) .never := by
  refine ⟨Order.never_accepts_all_demands _ _,?_⟩
  intro p accepted c k q h
  obtain ⟨left,right⟩ := (Order.accepts_inter_iff _ _ _ _).mp accepted
  have seenX := (atomic_acceptance_iff _ 0 _ x).mp left
  have seenY := (atomic_acceptance_iff _ 0 _ y).mp right
  exact bottom_profile_observes p (at_least_two_atomic_demands_is_bottom p x y different seenX seenY) c k q

#print axioms greatest_demand_decouples
#print axioms greatest_demand_for_calls
#print axioms required_calls_acceptance
#print axioms least_producer_for_call_requirements
#print axioms least_producer_of_incompatible_heads

private theorem head_cast_lifts (p : MonoTy) (c : CastTable) (k : Nat) (a b : Head)
    (available : Probe.holdsAt CastTable.empty k p (headProbe a)) (new : a = b ∨ c a b) :
    Probe.holdsAt c k p (headProbe b) := by
  obtain ⟨heads,computed,each⟩ := (producer_heads_exact CastTable.empty k p a).mp available
  refine (producer_heads_exact c k p b).mpr ⟨heads,computed,?_⟩
  intro h used
  have isA := (each h used).resolve_right id
  subst h
  exact new

private theorem least_atomic (h : Head) : LeastProducer (headType .demand h) (headType .producer h) := by
  constructor
  · exact (atomic_acceptance_iff _ 0 _ _).mpr ((atom_probe_exact _ 0 .producer h h).mpr (.inl rfl))
  · intro other passes c k q seen
    have initial := (atomic_acceptance_iff _ k _ _).mp passes
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case int => exact head_cast_lifts other c k h .int initial ((atom_probe_exact _ _ _ _ _).mp seen)
    case bool => exact head_cast_lifts other c k h .bool initial ((atom_probe_exact _ _ _ _ _).mp seen)
    case unit => exact head_cast_lifts other c k h .unit initial ((atom_probe_exact _ _ _ _ _).mp seen)
    case nominal f => exact head_cast_lifts other c k h (.nominal f) initial ((atom_probe_exact _ _ _ _ _).mp seen)
    all_goals cases k <;> cases h <;> cases seen

private def atomEnvelope (t : AtomDomain.Tree) : MonoTy :=
  match t.heads with
  | [] => .any
  | h::rest => if rest.all (fun a => decide (a=h)) then headType .producer h else .never

theorem atom_envelope_least (t : AtomDomain.Tree) : LeastProducer t.demand (atomEnvelope t) := by
  cases hs : t.heads with
  | nil =>
    refine ⟨?_,?_⟩
    · intro k q needed
      have h := (AtomDomain.holds_iff t k q).mp needed
      rw [hs] at h
      rcases h with rfl | ⟨_,impossible,_⟩
      · exact CastExtension.triv _ _ _
      · cases impossible
    · intro other _
      simp only [atomEnvelope,hs]
      exact any_included other
  | cons first rest =>
    by_cases same : rest.all (fun a => decide (a=first)) = true
    · simp only [atomEnvelope,hs,same]
      have member_eq : ∀ h ∈ t.heads, h = first := by
        rw [hs]
        intro h member
        rcases List.mem_cons.mp member with rfl | inside
        · rfl
        · exact of_decide_eq_true (List.all_eq_true.mp same _ inside)
      refine ⟨?_,?_⟩
      · intro k q observed
        rcases (AtomDomain.holds_iff t k q).mp observed with rfl | ⟨h,mem,rfl⟩
        · exact CastExtension.triv _ _ _
        · have eq := member_eq _ mem
          subst h
          exact (atom_probe_exact _ _ _ _ _).mpr (.inl rfl)
      · intro other accepted
        apply (least_atomic first).2 other
        apply (atomic_acceptance_iff _ 0 _ _).mpr
        exact accepted 0 _ ((AtomDomain.holds_iff t 0 _).mpr
          (.inr ⟨first,hs ▸ List.mem_cons_self,rfl⟩))
    · simp only [atomEnvelope,hs,same]
      refine ⟨Order.never_accepts_all_demands _ _,?_⟩
      intro other accepted c k q _
      have unequal : ∃ x ∈ rest, x ≠ first := by
        by_cases bad : ∃ x ∈ rest, x ≠ first
        · exact bad
        · have yes : rest.all (fun a => decide (a=first)) = true :=
            List.all_eq_true.mpr (by
              intro x mem
              by_cases eq : x = first
              · simp [eq]
              · exact False.elim (bad ⟨x,mem,eq⟩))
          exact False.elim (same yes)
      obtain ⟨x,mem,unequal⟩ := unequal
      have hx : Probe.holdsAt CastTable.empty 0 other (headProbe x) :=
        accepted 0 _ ((AtomDomain.holds_iff t 0 _).mpr
          (.inr ⟨x,hs ▸ List.mem_cons_of_mem _ mem,rfl⟩))
      have hf : Probe.holdsAt CastTable.empty 0 other (headProbe first) :=
        accepted 0 _ ((AtomDomain.holds_iff t 0 _).mpr
          (.inr ⟨first,hs ▸ List.mem_cons_self,rfl⟩))
      exact bottom_profile_observes other (at_least_two_atomic_demands_is_bottom other _ _ unequal hx hf) c k q

def RecordSurface {p : Polarity} (t : Ty Empty p) : Prop :=
  match t with
  | .any | .record _ => True
  | .inter l r => RecordSurface l ∧ RecordSurface r
  | _ => False
termination_by structural t

private theorem atomic_read_or_tag (d : Demand) :
    (∃ t, AtomDomain.read d = some t) ∨
      DisjointDomain.Tag.call ∈ DisjointDomain.tags d ∨ DisjointDomain.Tag.record ∈ DisjointDomain.tags d := by
  cases d with
  | param x => exact nomatch x
  | any => exact .inl ⟨.any,rfl⟩
  | int => exact .inl ⟨.head .int,rfl⟩
  | bool => exact .inl ⟨.head .bool,rfl⟩
  | unit => exact .inl ⟨.head .unit,rfl⟩
  | nominal k => exact .inl ⟨.head (.nominal k),rfl⟩
  | never => exact .inr (.inl (by simp [DisjointDomain.tags]))
  | arrow i o => exact .inr (.inl List.mem_cons_self)
  | record rows => exact .inr (.inr List.mem_cons_self)
  | inter l r =>
    rcases atomic_read_or_tag l with ⟨a,f⟩ | leftCall | leftRecord
    · rcases atomic_read_or_tag r with ⟨b,g⟩ | call | record
      · exact .inl ⟨.both a b,by simp [AtomDomain.read,f,g]⟩
      · exact .inr (.inl (List.mem_append_right _ call))
      · exact .inr (.inr (List.mem_append_right _ record))
    · exact .inr (.inl (List.mem_append_left _ leftCall))
    · exact .inr (.inr (List.mem_append_left _ leftRecord))
termination_by sizeOf d

private theorem disjoint_false_keeps {d : Demand} (nonDisjoint : DisjointDomain.disjoint d = false)
    {a b : DisjointDomain.Tag} (x : a ∈ DisjointDomain.tags d) (y : b ∈ DisjointDomain.tags d) :
    DisjointDomain.clash a b = false := by
  by_cases bad : DisjointDomain.clash a b = true
  · have clash : DisjointDomain.disjoint d = true :=
      List.any_eq_true.mpr ⟨a,x,List.any_eq_true.mpr ⟨b,y,bad⟩⟩
    simp [nonDisjoint] at clash
  · exact Bool.eq_false_iff.mpr bad

private theorem call_tags_surface (d : Demand)
    (all : ∀ a ∈ DisjointDomain.tags d, a = .call) : ArrowSurface d := by
  cases d with
  | param x => exact nomatch x
  | any | arrow => exact True.intro
  | inter l r =>
    exact ⟨call_tags_surface l (fun tag h => all tag (List.mem_append_left _ h)),
      call_tags_surface r (fun tag h => all tag (List.mem_append_right _ h))⟩
  | never | record => cases all .record List.mem_cons_self
  | int => cases all (.head .int) List.mem_cons_self
  | bool => cases all (.head .bool) List.mem_cons_self
  | unit => cases all (.head .unit) List.mem_cons_self
  | nominal k => cases all (.head (.nominal k)) List.mem_cons_self
termination_by sizeOf d

private theorem record_tags_surface (d : Demand)
    (all : ∀ a ∈ DisjointDomain.tags d, a = .record) : RecordSurface d := by
  cases d with
  | param x => exact nomatch x
  | any | record => exact True.intro
  | inter l r =>
    exact ⟨record_tags_surface l (fun tag h => all tag (List.mem_append_left _ h)),
      record_tags_surface r (fun tag h => all tag (List.mem_append_right _ h))⟩
  | arrow => cases all .call List.mem_cons_self
  | never => cases all .call (by simp [DisjointDomain.tags])
  | int => cases all (.head .int) List.mem_cons_self
  | bool => cases all (.head .bool) List.mem_cons_self
  | unit => cases all (.head .unit) List.mem_cons_self
  | nominal k => cases all (.head (.nominal k)) List.mem_cons_self
termination_by sizeOf d

private theorem call_mark_ensures_profile (d : Demand) (needed : .call ∈ DisjointDomain.tags d)
    (shape : ArrowSurface d) : ∃ profile, requiredCalls d = some profile := by
  cases d with
  | param x => exact nomatch x
  | any => cases needed
  | arrow i o => exact ⟨⟨i,o⟩,rfl⟩
  | inter l r =>
    rcases List.mem_append.mp needed with early | late
    · obtain ⟨lhs,left⟩ := call_mark_ensures_profile l early shape.1
      cases right : requiredCalls r <;> simp [requiredCalls,left,right]
    · obtain ⟨rhs,right⟩ := call_mark_ensures_profile r late shape.2
      cases left : requiredCalls l <;> simp [requiredCalls,left,right]
  | _ => cases shape
termination_by sizeOf d

private theorem records_mark_implies_observation (d : Demand) (shape : RecordSurface d)
    (mem : .record ∈ DisjointDomain.tags d) (c : CastTable) (k : Nat) :
    Probe.holdsAt c k d .records := by
  cases d with
  | param x => exact nomatch x
  | any => cases mem
  | record => cases k <;> exact True.intro
  | inter l r =>
    apply (Order.demand_inter_probes _ _ _ _ _).mpr
    rcases List.mem_append.mp mem with early | late
    · exact .inl (records_mark_implies_observation l shape.1 early c k)
    · exact .inr (records_mark_implies_observation r shape.2 late c k)
  | _ => cases shape
termination_by sizeOf d

private theorem least_for_disjoint (d : Demand) (bad : DisjointDomain.disjoint d = true) :
    LeastProducer d .never := by
  refine ⟨Order.never_accepts_all_demands _ _,?_⟩
  intro p accepts c k probe _
  exact DisjointDomain.universal_from_disjoint d bad c k p
    (fun q h => FunctionOrder.holds_from_empty c k p q (accepts k q h)) probe

#print axioms atom_envelope_least
#print axioms least_for_disjoint

private def atomGreat (p : MonoTy) : Demand :=
  match producerHeads p with
  | none => .any
  | some [] => .never
  | some (first::rest) =>
    if rest.all (fun a => decide (a=first)) then headType .demand first else .any

private theorem atom_great_accepts (p : MonoTy) : Accepts CastTable.empty p (atomGreat p) := by
  cases found : producerHeads p with
  | none => simpa [atomGreat,found] using FunctionOrder.acceptsAny CastTable.empty p
  | some xs =>
    cases xs with
    | nil =>
      exact fun k q _ => bottom_profile_observes p found CastTable.empty k q
    | cons head rest =>
      by_cases same : rest.all (fun a => decide (a=head)) = true
      · simp only [atomGreat,found,same,↓reduceIte]
        apply (atomic_acceptance_iff _ 0 _ _).mpr
        refine (producer_heads_exact _ _ _ _).mpr ⟨head::rest,found,?_⟩
        intro a read
        rcases List.mem_cons.mp read with rfl | old
        · exact .inl rfl
        · exact .inl (of_decide_eq_true (List.all_eq_true.mp same _ old))
      · simp [atomGreat,found,same,FunctionOrder.acceptsAny]

private theorem atom_great_covers_atom (p : MonoTy) (h : Head)
    (accepted : Accepts CastTable.empty p (headType .demand h)) :
    DemandContainment.Includes (headType .demand h) (atomGreat p) := by
  obtain ⟨heads,found,all⟩ := (producer_heads_exact CastTable.empty 0 p h).mp
    ((atomic_acceptance_iff _ 0 _ _).mp accepted)
  cases heads with
  | nil =>
    intro c k q _
    simpa [atomGreat,found] using (FunctionOrder.neverProbe (p := .demand) c k q)
  | cons first rest =>
    have fp : first = h := (all first List.mem_cons_self).resolve_right id
    subst first
    have many : rest.all (fun a => decide (a=h)) = true := List.all_eq_true.mpr (fun a used =>
      decide_eq_true ((all a (List.mem_cons_of_mem _ used)).resolve_right id))
    simp only [atomGreat,found,many,↓reduceIte]
    exact fun _ _ _ x => x

private theorem atom_great_covers_terminal (p : MonoTy)
    (recAbsent : recordsProfile p = false) (callAbsent : callProfile p = none)
    (d : Demand) (accepted : Accepts CastTable.empty p d) :
    DemandContainment.Includes d (atomGreat p) := by
  cases d with
  | param x => exact nomatch x
  | never =>
    have seeInt := accepted 0 .int True.intro
    have seeBool := accepted 0 .bool True.intro
    have bottom := at_least_two_atomic_demands_is_bottom p .int .bool (by decide) seeInt seeBool
    intro c k q _
    simpa [atomGreat,bottom] using (FunctionOrder.neverProbe (p := .demand) c k q)
  | any => exact any_included _
  | int => exact atom_great_covers_atom p .int accepted
  | bool => exact atom_great_covers_atom p .bool accepted
  | unit => exact atom_great_covers_atom p .unit accepted
  | nominal f => exact atom_great_covers_atom p (.nominal f) accepted
  | record _ =>
    have bad := (records_profile_exact p CastTable.empty 0).mp (accepted 0 .records True.intro)
    simp [recAbsent] at bad
  | arrow i o =>
    obtain ⟨_,bad,_,_⟩ := (call_profile_accepts_empty p i o).mp accepted
    simp [callAbsent] at bad
  | inter l r =>
    obtain ⟨hl,hr⟩ := (Order.accepts_inter_iff _ _ _ _).mp accepted
    intro c k q obs
    rcases (Order.demand_inter_probes _ _ _ _ _).mp obs with left | right
    · exact atom_great_covers_terminal p recAbsent callAbsent l hl c k q left
    · exact atom_great_covers_terminal p recAbsent callAbsent r hr c k q right
termination_by sizeOf d

theorem greatest_demand_without_structural_observations (p : MonoTy)
    (recAbsent : recordsProfile p = false) (callAbsent : callProfile p = none) :
    GreatestDemand p (atomGreat p) :=
  ⟨atom_great_accepts p,fun _ accepted => atom_great_covers_terminal p recAbsent callAbsent _ accepted⟩

private theorem greatest_bottom (p : MonoTy) (bottom : producerHeads p = some []) :
    GreatestDemand p .never :=
  ⟨fun k q _ => bottom_profile_observes p bottom _ k q,
    fun _ _ c k q _ => FunctionOrder.neverProbe c k q⟩

#print axioms greatest_demand_without_structural_observations

private def printRow {p : Polarity} (atLabel : Nat → Option (Ty Empty p)) :
    List Nat → RecordTy Empty p
  | [] => .nil
  | label::rest =>
    match atLabel label with
    | none => printRow atLabel rest
    | some value => .cons label value (printRow atLabel rest)

private theorem print_row_select {p : Polarity} (atLabel : Nat → Option (Ty Empty p))
    (labels : List Nat) (label : Nat) :
    CastExtension.fieldAt (printRow atLabel labels) label =
      if label ∈ labels then atLabel label else none := by
  induction labels with
  | nil => simp [printRow,CastExtension.fieldAt]
  | cons key rest ih =>
    by_cases same : key = label
    · subst key
      cases chosen : atLabel label <;> simp [printRow,chosen,CastExtension.fieldAt,ih]
    · have backwards : label ≠ key := fun eq => same eq.symm
      cases chosen : atLabel key <;>
        simp [printRow,chosen,CastExtension.fieldAt,ih,same,backwards]

private theorem row_read_member {p : Polarity} {atLabel : Nat → Option (Ty Empty p)}
    {labels : List Nat} {l : Nat} {q : Ty Empty p}
    (read : CastExtension.fieldAt (printRow atLabel labels) l = some q) :
    atLabel l = some q := by
  rw [print_row_select] at read
  split at read
  · exact read
  · contradiction

private theorem record_conflict (p : MonoTy) (record : recordsProfile p = true)
    (bottom : producerHeads p ≠ some []) (d : Demand)
    (clashes : DisjointDomain.disjoint (.inter (.record .nil) d) = true)
    (admitted : Accepts CastTable.empty p d) : False := by
  have each := (Order.accepts_inter_iff _ _ _ _).mpr
    ⟨(records_acceptance_exact p).mpr record,admitted⟩
  have intSeen := DisjointDomain.universal_from_disjoint _ clashes CastTable.empty 0 p (each 0) .int
  have boolSeen := DisjointDomain.universal_from_disjoint _ clashes CastTable.empty 0 p (each 0) .bool
  exact bottom (at_least_two_atomic_demands_is_bottom p .int .bool (by decide) intSeen boolSeen)

private def ProducerFieldExtrema (p : MonoTy) (atLabel : Nat → Option Demand) : Prop :=
  ∀ label,
    match producerField p label with
    | none => atLabel label = none
    | some payload => ∃ d, atLabel label = some d ∧ GreatestDemand payload d

private theorem record_greatest_covers (p : MonoTy)
    (record : recordsProfile p = true) (bottom : producerHeads p ≠ some [])
    (atLabel : Nat → Option Demand) (extrema : ProducerFieldExtrema p atLabel)
    (d : Demand) (admitted : Accepts CastTable.empty p d) :
    DemandContainment.Includes d (.record (printRow atLabel (writtenLabels p))) := by
  cases d with
  | param x => exact nomatch x
  | any => exact any_included _
  | never => exact False.elim (record_conflict p record bottom .never rfl admitted)
  | int => exact False.elim (record_conflict p record bottom .int rfl admitted)
  | bool => exact False.elim (record_conflict p record bottom .bool rfl admitted)
  | unit => exact False.elim (record_conflict p record bottom .unit rfl admitted)
  | nominal f => exact False.elim (record_conflict p record bottom (.nominal f) rfl admitted)
  | arrow i o => exact False.elim (record_conflict p record bottom (.arrow i o) rfl admitted)
  | inter l r =>
    obtain ⟨left,right⟩ := (Order.accepts_inter_iff _ _ _ _).mp admitted
    intro c k obs provided
    rcases (Order.demand_inter_probes _ _ _ _ _).mp provided with hl | hr
    · exact record_greatest_covers p record bottom atLabel extrema l left c k obs hl
    · exact record_greatest_covers p record bottom atLabel extrema r right c k obs hr
  | record fields =>
    intro c k q observedAt
    cases q
    case field label child =>
      obtain ⟨needed,visible,hold⟩ := (CastExtension.holds_field _ _ _ _ _).mp observedAt
      have select (obs : Probe) (depth : Nat) (seen : Probe.holdsAt CastTable.empty depth needed obs) :
          Probe.holdsAt CastTable.empty depth p (.field label obs) :=
        admitted depth _ ((CastExtension.holds_field _ _ _ _ _).mpr ⟨needed,visible,seen⟩)
      have first := (producer_field_exact CastTable.empty 0 p label .trivial).mp (select _ _ (CastExtension.triv _ _ _))
      cases located : producerField p label with
      | none => simp [located,observed] at first
      | some payload =>
        obtain ⟨w,mapRead,largest⟩ := (show ∃ d, atLabel label = some d ∧ GreatestDemand payload d by
          simpa [located] using extrema label)
        have upper : Accepts CastTable.empty payload needed := by
          intro depth test seen
          have entered := (producer_field_exact CastTable.empty depth p label test).mp (select _ _ seen)
          simpa [located,observed] using entered
        have written := (field_occurs_or_bottom p label payload located).resolve_left bottom
        have printed : CastExtension.fieldAt (printRow atLabel (writtenLabels p)) label = some w := by
          simp [print_row_select,written,mapRead]
        exact (CastExtension.holds_field _ _ _ _ _).mpr
          ⟨w,printed,largest.2 needed upper c k child hold⟩
    all_goals cases k <;> exact observedAt
termination_by sizeOf d

/-- A maximal demand for a non-bottom producer record is obtained by
constructing the maximal demand in each common visible field. -/
theorem greatest_demand_for_record (p : MonoTy) (record : recordsProfile p = true)
    (bottom : producerHeads p ≠ some []) (atLabel : Nat → Option Demand)
    (extrema : ProducerFieldExtrema p atLabel) :
    GreatestDemand p (.record (printRow atLabel (writtenLabels p))) := by
  refine ⟨?_,fun d accepted => record_greatest_covers p record bottom atLabel extrema d accepted⟩
  intro k obs required
  cases obs
  case trivial => exact CastExtension.triv _ _ _
  case records => exact (records_profile_exact p CastTable.empty k).mpr record
  case field label child =>
    obtain ⟨need,printed,hold⟩ := (CastExtension.holds_field _ _ _ _ _).mp required
    have known := row_read_member printed
    cases found : producerField p label with
    | none => have impossible := extrema label; simp [found,known] at impossible
    | some payload =>
      obtain ⟨constructed,agree,greatest⟩ := (show ∃ d, atLabel label = some d ∧ GreatestDemand payload d by
        simpa [found] using extrema label)
      rw [known] at agree
      cases agree
      apply (producer_field_exact CastTable.empty k p label child).mpr
      simpa [found,observed] using greatest.1 k child hold
  all_goals cases k <;> cases required

def requestedLabels {p : Polarity} (t : Ty Empty p) : List Nat :=
  match t with
  | .record fields => RecordDecision.labels fields
  | .inter l r => requestedLabels l ++ requestedLabels r
  | _ => []
termination_by structural t

private theorem demand_field_written (d : Demand) (shape : RecordSurface d)
    (label : Nat) (payload : Demand) (read : demandField d label = some payload) :
    label ∈ requestedLabels d := by
  cases d with
  | param x => exact nomatch x
  | any => cases read
  | record fs => exact RecordDecision.labels_complete fs label payload read
  | inter l r =>
    obtain ⟨sL,sR⟩ := shape
    cases left : demandField l label with
    | none =>
      cases right : demandField r label with
      | none => simp [demandField,orDemand,left,right] at read
      | some p => exact List.mem_append_right _ (demand_field_written r sR label p right)
    | some p => exact List.mem_append_left _ (demand_field_written l sL label p left)
  | _ => cases shape
termination_by sizeOf d

private def recordOnlyProbe : Probe → Prop
  | .trivial | .records | .field .. => False
  | _ => True

private theorem record_demand_does_not_see_other (d : Demand) (shape : RecordSurface d)
    (c : CastTable) (k : Nat) (probe : Probe) (other : recordOnlyProbe probe) :
    ¬ Probe.holdsAt c k d probe := by
  cases d with
  | param x => exact nomatch x
  | record | any => cases k <;> cases probe <;> simp_all [recordOnlyProbe,Probe.holdsAt,Probe.step]
  | inter l r =>
    intro h
    obtain ⟨sL,sR⟩ := shape
    rcases (Order.demand_inter_probes _ _ _ _ _).mp h with left | right
    · exact record_demand_does_not_see_other l sL c k probe other left
    · exact record_demand_does_not_see_other r sR c k probe other right
  | _ => cases shape
termination_by sizeOf d

private def DemandFieldExtrema (p : Demand) (atLabel : Nat → Option MonoTy) : Prop :=
  ∀ label,
    match demandField p label with
    | none => atLabel label = none
    | some payload => ∃ t, atLabel label = some t ∧ LeastProducer payload t

/-- A record requirement is met by a producer containing every requested
field, using a least observable producer in each merged field. -/
theorem least_producer_for_record_requirements (d : Demand) (shape : RecordSurface d)
    (mark : DisjointDomain.Tag.record ∈ DisjointDomain.tags d) (atLabel : Nat → Option MonoTy)
    (extrema : DemandFieldExtrema d atLabel) :
    LeastProducer d (.record (printRow atLabel (requestedLabels d))) := by
  constructor
  · intro k q observedAt
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case records => cases k <;> exact True.intro
    case field label child =>
      have fromD := (demand_field_exact CastTable.empty k d label child).mp observedAt
      cases demandRead : demandField d label with
      | none => simp [demandRead,observed] at fromD
      | some req =>
        obtain ⟨made,selected,least⟩ := (show ∃ t, atLabel label = some t ∧ LeastProducer req t by
          simpa [demandRead] using extrema label)
        have written := demand_field_written d shape label req demandRead
        exact (CastExtension.holds_field _ _ _ _ _).mpr
          ⟨made,by simp [print_row_select,written,selected],least.1 k child (by simpa [demandRead,observed] using fromD)⟩
    case int => exact False.elim (record_demand_does_not_see_other d shape _ k .int True.intro observedAt)
    case bool => exact False.elim (record_demand_does_not_see_other d shape _ k .bool True.intro observedAt)
    case unit => exact False.elim (record_demand_does_not_see_other d shape _ k .unit True.intro observedAt)
    case nominal f => exact False.elim (record_demand_does_not_see_other d shape _ k (.nominal f) True.intro observedAt)
    case call arg probe => exact False.elim (record_demand_does_not_see_other d shape _ k (.call arg probe) True.intro observedAt)
  · intro other granted c k q observedAt
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case records =>
      have probe := records_mark_implies_observation d shape mark CastTable.empty 0
      exact (records_profile_exact other c k).mpr
        ((records_profile_exact other CastTable.empty 0).mp (granted 0 .records probe))
    case field label obs =>
      obtain ⟨output,seen,ready⟩ := (CastExtension.holds_field _ _ _ _ _).mp observedAt
      have outputRead := row_read_member seen
      cases leading : demandField d label with
      | none => have clash := extrema label; simp [leading,outputRead] at clash
      | some req =>
        obtain ⟨made,selected,least⟩ := (show ∃ t, atLabel label = some t ∧ LeastProducer req t by
          simpa [leading] using extrema label)
        rw [outputRead] at selected
        cases selected
        have get (depth : Nat) (probe : Probe) (given : Probe.holdsAt CastTable.empty depth req probe) :
            Probe.holdsAt CastTable.empty depth other (.field label probe) :=
          granted depth _ ((demand_field_exact _ _ _ _ _).mpr
            (by simpa [leading,observed] using given))
        have hit := (producer_field_exact CastTable.empty 0 other label .trivial).mp
          (get 0 _ (CastExtension.triv _ _ _))
        cases choose : producerField other label with
        | none => simp [choose,observed] at hit
        | some got =>
          have accepted : Accepts CastTable.empty got req := by
            intro i probe shown
            have yes := (producer_field_exact CastTable.empty i other label probe).mp (get i probe shown)
            simpa [choose,observed] using yes
          apply (producer_field_exact c k other label obs).mpr
          simpa [choose,observed] using least.2 got accepted c k obs ready
    all_goals cases k <;> cases observedAt

#print axioms greatest_demand_for_record
#print axioms least_producer_for_record_requirements

mutual
  def canonicalHeight {p : Polarity} (t : Ty Empty p) : Nat :=
    match t with
    | .record fields => canonicalRowHeight fields + 1
    | .arrow input output => max (canonicalHeight input) (canonicalHeight output) + 1
    | .union l r => max (canonicalHeight l) (canonicalHeight r)
    | .inter l r => max (canonicalHeight l) (canonicalHeight r)
    | _ => 0
  termination_by structural t

  def canonicalRowHeight {p : Polarity} (fields : RecordTy Empty p) : Nat :=
    match fields with
    | .nil => 0
    | .cons _ value rest => max (canonicalHeight value) (canonicalRowHeight rest)
  termination_by structural fields
end

private theorem canon_visible_height {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (value : Ty Empty p) (found : CastExtension.fieldAt fields label = some value) :
    canonicalHeight value ≤ canonicalRowHeight fields := by
  revert value found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => ∀ (t : Ty Empty p),
      CastExtension.fieldAt fs label = some t → canonicalHeight t ≤ canonicalRowHeight fs)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro p t found; simp [CastExtension.fieldAt] at found
  case cons =>
    intro p key t tail _ ih wanted found
    by_cases same : key = label
    · have eq : t = wanted := by simpa [CastExtension.fieldAt,same] using found
      subst wanted
      exact Nat.le_max_left _ _
    · have locate : CastExtension.fieldAt tail label = some wanted := by
        simpa [CastExtension.fieldAt,same] using found
      exact Nat.le_trans (ih _ locate) (Nat.le_max_right _ _)

theorem canonical_field_progress (t : MonoTy) (label : Nat) (q : MonoTy)
    (found : producerField t label = some q) :
    canonicalHeight q < canonicalHeight t ∨ producerHeads t = some [] ∧ canonicalHeight q = 0 := by
  cases t with
  | param x => exact nomatch x
  | never =>
    cases found
    exact .inr ⟨rfl,rfl⟩
  | record fields =>
    exact .inl (Nat.lt_succ_of_le (canon_visible_height fields label q found))
  | union l r =>
    cases first : producerField l label <;> cases last : producerField r label <;>
      simp [producerField,andProducer,first,last] at found
    subst q
    have merged := merge_progress (canonical_field_progress l _ _ first) (canonical_field_progress r _ _ last)
    rcases merged with progress | ⟨⟨bl,br⟩,zero⟩
    · exact .inl progress
    · exact .inr ⟨by simp [producerHeads,bl,br],zero⟩
  | _ => simp [producerField] at found
termination_by sizeOf t

theorem canonical_call_progress (t : MonoTy) (q : CallProfile) (found : callProfile t = some q) :
    (canonicalHeight q.formal < canonicalHeight t ∨ producerHeads t = some [] ∧ canonicalHeight q.formal = 0) ∧
    (canonicalHeight q.output < canonicalHeight t ∨ producerHeads t = some [] ∧ canonicalHeight q.output = 0) := by
  cases t with
  | param x => exact nomatch x
  | never =>
    cases found
    exact ⟨.inr ⟨rfl,rfl⟩,.inr ⟨rfl,rfl⟩⟩
  | arrow i o =>
    cases found
    exact ⟨.inl (Nat.lt_succ_of_le (Nat.le_max_left _ _)),
      .inl (Nat.lt_succ_of_le (Nat.le_max_right _ _))⟩
  | union l r =>
    cases first : callProfile l <;> cases last : callProfile r <;>
      simp [callProfile,first,last] at found
    subst q
    obtain ⟨fL,oL⟩ := canonical_call_progress l _ first
    obtain ⟨fR,oR⟩ := canonical_call_progress r _ last
    constructor
    · rcases merge_progress fL fR with h | ⟨⟨bL,bR⟩,z⟩
      · exact .inl h
      · exact .inr ⟨by simp [producerHeads,bL,bR],z⟩
    · rcases merge_progress oL oR with h | ⟨⟨bL,bR⟩,z⟩
      · exact .inl h
      · exact .inr ⟨by simp [producerHeads,bL,bR],z⟩
  | _ => simp [callProfile] at found
termination_by sizeOf t

theorem canonical_required_call_progress (d : Demand) (q : RequiredCallProfile) (found : requiredCalls d = some q) :
    canonicalHeight q.arguments < canonicalHeight d ∧ canonicalHeight q.returns < canonicalHeight d := by
  cases d with
  | param x => exact nomatch x
  | arrow input result =>
    cases found
    exact ⟨Nat.lt_succ_of_le (Nat.le_max_left _ _),Nat.lt_succ_of_le (Nat.le_max_right _ _)⟩
  | inter l r =>
    cases first : requiredCalls l <;> cases last : requiredCalls r <;>
      simp [requiredCalls,first,last] at found
    · subst q
      obtain ⟨a,b⟩ := canonical_required_call_progress r _ last
      exact ⟨Nat.lt_of_lt_of_le a (Nat.le_max_right _ _),Nat.lt_of_lt_of_le b (Nat.le_max_right _ _)⟩
    · subst q
      obtain ⟨a,b⟩ := canonical_required_call_progress l _ first
      exact ⟨Nat.lt_of_lt_of_le a (Nat.le_max_left _ _),Nat.lt_of_lt_of_le b (Nat.le_max_left _ _)⟩
    · subst q
      obtain ⟨argL,outL⟩ := canonical_required_call_progress l _ first
      obtain ⟨argR,outR⟩ := canonical_required_call_progress r _ last
      exact ⟨Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le argL (Nat.le_max_left _ _),
        Nat.lt_of_lt_of_le argR (Nat.le_max_right _ _)⟩,
        Nat.max_lt.mpr ⟨Nat.lt_of_lt_of_le outL (Nat.le_max_left _ _),
          Nat.lt_of_lt_of_le outR (Nat.le_max_right _ _)⟩⟩
  | _ => simp [requiredCalls] at found
termination_by sizeOf d

theorem canonical_demand_field_progress (d : Demand) (shape : RecordSurface d)
    (label : Nat) (q : Demand) (found : demandField d label = some q) :
    canonicalHeight q < canonicalHeight d := by
  cases d with
  | param x => exact nomatch x
  | any => cases found
  | record fields =>
    exact Nat.lt_succ_of_le (canon_visible_height fields label q found)
  | inter l r =>
    obtain ⟨sL,sR⟩ := shape
    cases first : demandField l label <;> cases last : demandField r label <;>
      simp [demandField,orDemand,first,last] at found
    · subst q
      exact Nat.lt_of_lt_of_le (canonical_demand_field_progress r sR _ _ last) (Nat.le_max_right _ _)
    · subst q
      exact Nat.lt_of_lt_of_le (canonical_demand_field_progress l sL _ _ first) (Nat.le_max_left _ _)
    · subst q
      exact Nat.max_lt.mpr
        ⟨Nat.lt_of_lt_of_le (canonical_demand_field_progress l sL _ _ first) (Nat.le_max_left _ _),
          Nat.lt_of_lt_of_le (canonical_demand_field_progress r sR _ _ last) (Nat.le_max_right _ _)⟩
  | _ => cases shape
termination_by sizeOf d

private theorem required_profile_has_call_mark (d : Demand) (p : RequiredCallProfile)
    (read : requiredCalls d = some p) : DisjointDomain.Tag.call ∈ DisjointDomain.tags d := by
  cases d with
  | param x => exact nomatch x
  | arrow i o => exact List.mem_cons_self
  | inter l r =>
    cases first : requiredCalls l <;> cases last : requiredCalls r <;>
      simp [requiredCalls,first,last] at read
    · exact List.mem_append_right _ (required_profile_has_call_mark r _ last)
    · exact List.mem_append_left _ (required_profile_has_call_mark l _ first)
    · exact List.mem_append_left _ (required_profile_has_call_mark l _ first)
  | _ => simp [requiredCalls] at read
termination_by sizeOf d

private theorem surface_for_required_calls (d : Demand)
    (notClash : DisjointDomain.disjoint d = false) (p : RequiredCallProfile)
    (read : requiredCalls d = some p) : ArrowSurface d := by
  apply call_tags_surface
  intro tag h
  have no := disjoint_false_keeps notClash (required_profile_has_call_mark d p read) h
  cases tag <;> simp_all [DisjointDomain.clash]

private theorem leftover_records (d : Demand) (notClash : DisjointDomain.disjoint d = false)
    (notAtomic : AtomDomain.read d = none) (notCall : requiredCalls d = none) :
    RecordSurface d ∧ DisjointDomain.Tag.record ∈ DisjointDomain.tags d := by
  have rmem : DisjointDomain.Tag.record ∈ DisjointDomain.tags d := by
    rcases atomic_read_or_tag d with ⟨tree,actual⟩ | call | record
    · simp [notAtomic] at actual
    · have only := call_tags_surface d (fun tag seen => by
        have no := disjoint_false_keeps notClash call seen
        cases tag <;> simp_all [DisjointDomain.clash])
      obtain ⟨_,yes⟩ := call_mark_ensures_profile d call only
      simp [notCall] at yes
    · exact record
  refine ⟨record_tags_surface _ ?_,rmem⟩
  intro tag seen
  have no := disjoint_false_keeps notClash rmem seen
  cases tag <;> simp_all [DisjointDomain.clash]

#print axioms canonical_call_progress
#print axioms canonical_demand_field_progress


mutual
  private def greatestWithin : Nat → MonoTy → Demand
    | 0,_ => .any
    | n+1,p =>
      if producerHeads p = some [] then .never
      else if recordsProfile p then
        .record (printRow (fun label => (producerField p label).map (greatestWithin n)) (writtenLabels p))
      else
        match callProfile p with
        | some profile => .arrow (leastWithin n profile.formal) (greatestWithin n profile.output)
        | none => atomGreat p
  private def leastWithin : Nat → Demand → MonoTy
    | 0,_ => .never
    | n+1,d =>
      if DisjointDomain.disjoint d then .never
      else
        match AtomDomain.read d with
        | some tree => atomEnvelope tree
        | none =>
          match requiredCalls d with
          | some profile => .arrow (greatestWithin n profile.arguments) (leastWithin n profile.returns)
          | none =>
            .record (printRow (fun label => (demandField d label).map (leastWithin n)) (requestedLabels d))
end

private theorem extrema_within (n : Nat) :
    (∀ p : MonoTy, canonicalHeight p < n → GreatestDemand p (greatestWithin n p)) ∧
    (∀ d : Demand, canonicalHeight d < n → LeastProducer d (leastWithin n d)) := by
  induction n with
  | zero => exact ⟨fun _ h => False.elim (Nat.not_lt_zero _ h),fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
    obtain ⟨great,least⟩ := ih
    constructor
    · intro p size
      by_cases bottom : producerHeads p = some []
      · simpa [greatestWithin,bottom] using greatest_bottom p bottom
      cases record : recordsProfile p with
      | true =>
        rw [greatestWithin,ite_eq_right bottom,ite_eq_left record]
        apply greatest_demand_for_record p record bottom
        intro label
        cases located : producerField p label with
        | none => simp [located]
        | some payload =>
          have down := (canonical_field_progress p label payload located).resolve_right (fun h => bottom h.1)
          exact ⟨greatestWithin n payload,by simp [located],
            great payload (Nat.lt_of_lt_of_le down (Nat.lt_succ_iff.mp size))⟩
      | false =>
        cases read : callProfile p with
        | none =>
          simpa [greatestWithin,bottom,record,read] using greatest_demand_without_structural_observations p record read
        | some profile =>
          obtain ⟨inputOr,outputOr⟩ := canonical_call_progress p profile read
          have input := inputOr.resolve_right (fun h => bottom h.1)
          have output := outputOr.resolve_right (fun h => bottom h.1)
          have upper := Nat.lt_succ_iff.mp size
          simpa [greatestWithin,bottom,record,read] using
            greatest_demand_for_calls p profile read bottom _ _
              (least profile.formal (Nat.lt_of_lt_of_le input upper))
              (great profile.output (Nat.lt_of_lt_of_le output upper))
    · intro d size
      cases clash : DisjointDomain.disjoint d with
      | true => simpa [leastWithin,clash] using least_for_disjoint d clash
      | false =>
        cases atom : AtomDomain.read d with
        | some tree =>
          have exactTree := AtomDomain.read_type d tree atom
          simpa [leastWithin,clash,atom] using (by rw [exactTree]; exact atom_envelope_least tree : LeastProducer d (atomEnvelope tree))
        | none =>
          cases read : requiredCalls d with
          | some profile =>
            obtain ⟨input,output⟩ := canonical_required_call_progress d profile read
            have upper := Nat.lt_succ_iff.mp size
            simpa [leastWithin,clash,atom,read] using
              least_producer_for_call_requirements d (surface_for_required_calls d clash profile read) profile read _ _
                (great profile.arguments (Nat.lt_of_lt_of_le input upper))
                (least profile.returns (Nat.lt_of_lt_of_le output upper))
          | none =>
            obtain ⟨shape,mark⟩ := leftover_records d clash atom read
            simp only [leastWithin,clash,Bool.false_eq_true,ite_false,atom,read]
            apply least_producer_for_record_requirements d shape mark
            intro label
            cases located : demandField d label with
            | none => simp [located]
            | some payload =>
              have down := canonical_demand_field_progress d shape label payload located
              exact ⟨leastWithin n payload,by simp [located],
                least payload (Nat.lt_of_lt_of_le down (Nat.lt_succ_iff.mp size))⟩

/-- Closed demand of greatest observation inclusion among demands admitted by `p`
at the empty cast table. Recursive depth is derived from the input type. -/
def canonicalGreat (p : MonoTy) : Demand :=
  greatestWithin (canonicalHeight p + 1) p

/-- Closed producer of least observation inclusion among producers admitted by `d`
at the empty cast table. Recursive depth is derived from the input type. -/
def canonicalLeast (d : Demand) : MonoTy :=
  leastWithin (canonicalHeight d + 1) d

theorem canonical_greatest (p : MonoTy) : GreatestDemand p (canonicalGreat p) :=
  (extrema_within _).1 p (Nat.lt_succ_self _)

theorem canonical_least (d : Demand) : LeastProducer d (canonicalLeast d) :=
  (extrema_within _).2 d (Nat.lt_succ_self _)

#print axioms canonicalGreat
#print axioms canonicalLeast
#print axioms canonical_greatest
#print axioms canonical_least


/-- For any finite collection of closed lower and upper producers, one
admissible demand covers every upper exactly when the canonical greatest
demand of the joined lowers covers every upper. The remaining comparison
retains its full cast-table and observation-depth quantifiers. -/
theorem closed_boundary_iff (lower upper : List MonoTy) :
    (∃ d : Demand, (∀ p ∈ lower, Accepts CastTable.empty p d) ∧
      (∀ q ∈ upper, ObsCoherent d q)) ↔
    ∀ q ∈ upper, ObsCoherent (canonicalGreat (joinLower lower)) q := by
  have best := canonical_greatest (joinLower lower)
  constructor
  · rintro ⟨d,fits,covers⟩ q member c k obs hit
    exact best.2 d ((join_lower_exact _ _).mpr fits) c k obs (covers q member c k obs hit)
  · exact fun needs => ⟨canonicalGreat (joinLower lower),(join_lower_exact _ _).mp best.1,needs⟩

/-- Solve a finite family of closed lower/upper obligations for one
demand. The witness is constructed from the lower bounds, not enumerated.
This uses the exact reference checker for its remaining closed rows. -/
def checkClosedBoundary (lower upper : List MonoTy) : Bool :=
  let d := canonicalGreat (joinLower lower)
  upper.all (ClosedSpine.checkPair d)

theorem check_closed_boundary_exact (lower upper : List MonoTy) :
    checkClosedBoundary lower upper = true ↔
      ∃ d : Demand, (∀ p ∈ lower, Accepts CastTable.empty p d) ∧
        (∀ q ∈ upper, ObsCoherent d q) := by
  rw [closed_boundary_iff,checkClosedBoundary,List.all_eq_true]
  constructor
  · intro every q hq
    exact (ClosedSpine.check_pair_exact _ q).mp (every q hq)
  · intro every q hq
    exact (ClosedSpine.check_pair_exact _ q).mpr (every q hq)

#print axioms checkClosedBoundary
#print axioms check_closed_boundary_exact

theorem canonical_bridge_iff (source target : MonoTy) :
    FullBridge source target ↔ ObsCoherent (canonicalGreat source) target :=
  greatest_demand_decouples (canonical_greatest source) target

#print axioms closed_boundary_iff
#print axioms canonical_bridge_iff


/-- A uniform saturated-slot refutation.  A subtype row cannot be read
as arbitrary probe inclusion.  The chosen probe must be realized by one
closed demand that the upper producer accepts in the very same cast
table.  This premise is enough to carry the probe across that row. -/
theorem saturated_slot_refutes_via_demand (s : Scheme) (i : Fin s.parameters)
    (target : MonoTy) (found : target ∈ (saturate s).filterMap (fromProducerSlot i))
    (table : CastTable) (test : Demand) (depth : Nat) (probe : Probe)
    (realizes : Probe.holdsAt CastTable.empty depth test probe)
    (targetAccepts : Accepts table target test)
    (missing : ¬ Probe.holdsAt table depth
      (canonicalGreat (joinLower ((saturate s).filterMap (toDemandSlot i)))) probe) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨t,typed⟩
  obtain ⟨a,model,_⟩ := (saturate_instance_exact s t).mp typed
  have coherent := ((model_exact s a).mp ((saturate_model_exact s a).mp model)).1
  let lower := (saturate s).filterMap (toDemandSlot i)
  have each : ∀ p ∈ lower, Accepts CastTable.empty p (a .demand i) := by
    intro p member
    obtain ⟨row,used,read⟩ := List.mem_filterMap.mp member
    exact to_slot_sound a i read (model row used)
  obtain ⟨row,used,read⟩ := List.mem_filterMap.mp found
  have above : Accepts table (a .producer i) test := by
    unfold fromProducerSlot at read
    split at read
    · rename_i slot body
      split at read
      · rename_i eq
        cases read
        subst slot
        have good := model _ used
        exact good table test (fun k q h => least_view a body table k q (targetAccepts k q h))
      · contradiction
    · contradiction
  have admitted := (join_lower_exact lower _).mpr each
  have largest := canonical_greatest (joinLower lower)
  exact missing (largest.2 _ admitted table depth probe (coherent i table depth probe (above depth probe realizes)))

#print axioms saturated_slot_refutes_via_demand


private theorem same_heads (t : AtomDomain.Tree) (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k t.demand q ↔
      q = .trivial ∨ ∃ h ∈ t.heads, q = headProbe h := by
  simpa only [show AtomOrderExact.observes = headProbe by
    funext h; cases h <;> rfl] using AtomDomain.holds_iff t k q

private def testsWithin (expected : MonoTy) (tree : AtomDomain.Tree) : Prop :=
  ∀ k q, Probe.holdsAt CastTable.empty k expected q →
    Probe.holdsAt CastTable.empty k tree.demand q

private theorem atomic_call_inputs (arg : MonoTy) (table : CastTable) (depth : Nat) (tree : AtomDomain.Tree) :
    FitsAt table (depth+1) arg tree.demand ↔
      ∀ h ∈ tree.heads, Probe.holdsAt table depth arg (headProbe h) := by
  constructor
  · intro fits h used
    exact fits _ ((same_heads tree depth _).mpr (.inr ⟨h,used,rfl⟩))
  · intro all q required
    rcases (same_heads tree depth q).mp required with rfl | ⟨h,used,rfl⟩
    · exact CastExtension.triv _ _ _
    · exact all h used

private def colors (n : Nat) (heads : List Head) : CastTable :=
  fun src dst => src = .nominal n ∧ dst ∈ heads

private theorem coloring_recovers (n : Nat) (heads : List Head) (k : Nat) (q : Probe)
    (fresh : q ≠ .nominal n)
    (seen : Probe.holdsAt (colors n heads) k (.nominal n : MonoTy) q) :
    q = .trivial ∨ ∃ h ∈ heads, q = headProbe h := by
  cases q
  case trivial => exact .inl rfl
  case int => exact .inr ⟨.int,((atom_probe_exact _ k .producer (.nominal n) .int).mp seen).elim (fun impossible => nomatch impossible) And.right,rfl⟩
  case bool => exact .inr ⟨.bool,((atom_probe_exact _ k .producer (.nominal n) .bool).mp seen).elim (fun impossible => nomatch impossible) And.right,rfl⟩
  case unit => exact .inr ⟨.unit,((atom_probe_exact _ k .producer (.nominal n) .unit).mp seen).elim (fun impossible => nomatch impossible) And.right,rfl⟩
  case nominal label =>
    have unequal : n ≠ label := fun eq => fresh (by simp [eq])
    exact .inr ⟨.nominal label,((atom_probe_exact _ k .producer (.nominal n) (.nominal label)).mp seen).elim
      (fun eq => False.elim (unequal (Head.nominal.inj eq))) And.right,rfl⟩
  all_goals cases k <;> cases seen

/-- No exact positive representation of the formal is needed.  A
fresh nominal with precisely its listed casts separates any proposed
extra empty-table probe of the arrow's written argument. -/
theorem call_coherence_atomic_formal (target expected : MonoTy) (out : Demand)
    (profile : CallProfile) (known : callProfile target = some profile)
    (tree : AtomDomain.Tree) (typedFormal : profile.formal = tree.demand) :
    CallCoherent (.arrow expected out) target ↔
      testsWithin expected tree ∧ ObsCoherent out profile.output := by
  constructor
  · intro contains
    constructor
    · intro k q required
      let label : Nat := match q with | .nominal l => l+1 | _ => 0
      have fresh : q ≠ .nominal label := by cases q <;> simp [label]
      let table := colors label tree.heads
      have fits : FitsAt table (k+1) (.nominal label) profile.formal := by
        rw [typedFormal,atomic_call_inputs]
        intro h used
        exact (atom_probe_exact table k .producer (.nominal label) h).mpr (.inr ⟨rfl,used⟩)
      have knownCall := (call_profile_exact table (k+1) target (.nominal label) .trivial).mpr
        ⟨profile,known,fits,CastExtension.triv _ _ _⟩
      have reaches := contains table (k+1) (.nominal label) .trivial knownCall
      exact (same_heads tree k q).mpr (coloring_recovers label tree.heads k q fresh (reaches.1 q required))
    · intro c k q supplied
      have seen := (call_profile_exact c k target .never q).mpr ⟨profile,known,fits_never _ _ _,supplied⟩
      cases k with
      | zero => exact (contains c 0 .never q seen).2
      | succ k => exact (contains c (k+1) .never q seen).2
  · rintro ⟨domains,codomain⟩ c k arg q seen
    obtain ⟨found,read,works,output⟩ := (call_profile_exact c k target arg q).mp seen
    rw [known] at read
    cases read
    cases k with
    | zero => exact ⟨True.intro,codomain c 0 q output⟩
    | succ k =>
      exact ⟨fun t appears => works t (typedFormal ▸ domains k t appears),codomain c (k+1) q output⟩

#print axioms call_coherence_atomic_formal


private theorem field_implies_records (t : MonoTy) (label : Nat) (p : MonoTy)
    (found : producerField t label = some p) : recordsProfile t = true := by
  cases t with
  | param x => exact nomatch x
  | record f => rfl
  | never => rfl
  | union l r =>
    cases first : producerField l label <;> cases second : producerField r label <;>
      simp [producerField,andProducer,first,second] at found
    simp [recordsProfile,field_implies_records l _ _ first,field_implies_records r _ _ second]
  | _ => simp [producerField] at found
termination_by sizeOf t

def atomInputCheck (p : MonoTy) (tree : AtomDomain.Tree) : Bool :=
  !recordsProfile p && (callProfile p).isNone &&
    match producerHeads p with
    | none => true
    | some [] => false
    | some (h::rest) => !(rest.all fun a => decide (a=h)) || AtomDomain.includes tree.heads h

private theorem tree_lacks_records (tree : AtomDomain.Tree) (k : Nat) :
    ¬ Probe.holdsAt CastTable.empty k tree.demand .records := by
  intro seen
  rcases (same_heads tree k .records).mp seen with h | ⟨b,_,h⟩
  · cases h
  · cases b <;> cases h

private theorem tree_lacks_call (tree : AtomDomain.Tree) (k : Nat) (a : MonoTy) (q : Probe) :
    ¬ Probe.holdsAt CastTable.empty k tree.demand (.call a q) := by
  intro seen
  rcases (same_heads tree k (.call a q)).mp seen with h | ⟨b,_,h⟩
  · cases h
  · cases b <;> cases h

private theorem tree_lacks_field (tree : AtomDomain.Tree) (k label : Nat) (q : Probe) :
    ¬ Probe.holdsAt CastTable.empty k tree.demand (.field label q) := by
  intro seen
  rcases (same_heads tree k (.field label q)).mp seen with h | ⟨b,_,h⟩
  · cases h
  · cases b <;> cases h

private theorem headProbe_unique {h j : Head} (same : headProbe h = headProbe j) : h=j := by
  cases h <;> cases j <;> simp_all [headProbe]

theorem atom_input_check_exact (p : MonoTy) (tree : AtomDomain.Tree) :
    atomInputCheck p tree = true ↔ testsWithin p tree := by
  constructor
  · intro checked
    obtain ⟨⟨noRecord,noCall⟩,heads⟩ := (Bool.and_eq_true_iff.mp checked).imp_left Bool.and_eq_true_iff.mp
    have nr : recordsProfile p = false := by cases mark : recordsProfile p <;> simp_all
    have nc : callProfile p = none := by cases h : callProfile p <;> simp_all
    have atoms : ∀ k h, Probe.holdsAt CastTable.empty k p (headProbe h) →
        Probe.holdsAt CastTable.empty k tree.demand (headProbe h) := by
      intro k h seen
      obtain ⟨basis,found,all⟩ := (producer_heads_exact _ _ _ _).mp seen
      cases basis with
      | nil => simp [found] at heads
      | cons first rest =>
        have same : first = h := (all first List.mem_cons_self).resolve_right id
        subst first
        have allEqual : rest.all (fun a => decide (a=h)) = true :=
          List.all_eq_true.mpr (fun a used => decide_eq_true ((all a (List.mem_cons_of_mem _ used)).resolve_right id))
        have fits : AtomDomain.includes tree.heads h = true := by simpa [found,allEqual] using heads
        exact (same_heads tree k _).mpr (.inr ⟨h,(AtomDomain.includes_iff _ _).mp fits,rfl⟩)
    intro k q observed
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case int => exact atoms k .int observed
    case bool => exact atoms k .bool observed
    case unit => exact atoms k .unit observed
    case nominal n => exact atoms k (.nominal n) observed
    case records => exact False.elim (Bool.noConfusion (nr.symm.trans ((records_profile_exact _ _ _).mp observed)))
    case field label q =>
      have projected := (producer_field_exact _ _ _ _ _).mp observed
      cases found : producerField p label with
      | none => rw [found] at projected; exact False.elim projected
      | some t => exact False.elim (Bool.noConfusion (nr.symm.trans (field_implies_records _ _ _ found)))
    case call arg q =>
      obtain ⟨pr,found,_,_⟩ := (call_profile_exact _ _ _ _ _).mp observed
      rw [nc] at found
      cases found
  · intro included
    have noRec : recordsProfile p = false := by
      cases mark : recordsProfile p
      · rfl
      · exact False.elim (tree_lacks_records tree 0 (included 0 .records ((records_profile_exact _ _ _).mpr mark)))
    have noCall : callProfile p = none := by
      cases view : callProfile p
      · rfl
      · exact False.elim (tree_lacks_call tree 0 .never .trivial (included 0 (.call .never .trivial)
          ((call_profile_exact _ _ _ _ _).mpr ⟨_,view,True.intro,CastExtension.triv _ _ _⟩)))
    cases found : producerHeads p with
    | none => simp [atomInputCheck,noRec,noCall,found]
    | some basis =>
      cases basis with
      | nil =>
        exact False.elim (tree_lacks_records tree 0 (included 0 .records
          (bottom_profile_observes _ found _ _ _)))
      | cons h rest =>
        by_cases same : rest.all (fun a => decide (a=h)) = true
        · have observed : Probe.holdsAt CastTable.empty 0 p (headProbe h) :=
            (producer_heads_exact _ _ _ _).mpr ⟨h::rest,found,fun a used => .inl (by
              rcases List.mem_cons.mp used with rfl | restHit
              · rfl
              · exact of_decide_eq_true (List.all_eq_true.mp same _ restHit))⟩
          have must := (same_heads tree 0 _).mp (included 0 _ observed)
          obtain ⟨j,there,eq⟩ := must.resolve_left (by cases h <;> simp [headProbe])
          have fits := (AtomDomain.includes_iff _ _).mpr ((headProbe_unique eq).symm ▸ there)
          simpa [atomInputCheck,noRec,noCall,found,same] using fits
        · simp [atomInputCheck,noRec,noCall,found,same]

theorem arrow_coherence_atomic_formal (target expected : MonoTy) (out : Demand)
    (profile : CallProfile) (known : callProfile target = some profile)
    (live : producerHeads target ≠ some []) (tree : AtomDomain.Tree)
    (typedFormal : profile.formal = tree.demand) :
    ObsCoherent (.arrow expected out) target ↔
      atomInputCheck expected tree = true ∧ ObsCoherent out profile.output := by
  rw [atom_input_check_exact,← call_coherence_atomic_formal target expected out profile known tree typedFormal]
  constructor
  · exact fun all c k a q h => all c k (.call a q) h
  · intro calls c k q has
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case call a q => exact calls c k a q has
    all_goals exact False.elim (callable_nonBottom_has_no_other target profile known live c k _ (by trivial) has)

#print axioms atomInputCheck
#print axioms atom_input_check_exact
#print axioms arrow_coherence_atomic_formal


/-- Exact bridge reduction, including a target formal with no exact
positive representative. The rest of the bridge concerns the strictly
smaller returned producers. -/
theorem atomic_formal_bridge_reduces (source target : MonoTy)
    (left right : CallProfile)
    (onLeft : callProfile source = some left) (onRight : callProfile target = some right)
    (sourceLive : producerHeads source ≠ some []) (targetLive : producerHeads target ≠ some [])
    (tree : AtomDomain.Tree) (known : right.formal = tree.demand) :
    FullBridge source target ↔
      atomInputCheck (canonicalLeast left.formal) tree = true ∧ FullBridge left.output right.output := by
  have maxDemand := greatest_demand_for_calls source left onLeft sourceLive
    (canonicalLeast left.formal) (canonicalGreat left.output)
    (canonical_least left.formal) (canonical_greatest left.output)
  rw [greatest_demand_decouples maxDemand,
    arrow_coherence_atomic_formal _ _ _ right onRight targetLive tree known,
    ← canonical_bridge_iff]

#print axioms atomic_formal_bridge_reduces


mutual
  /-- Signed syntactic guard. A positive occurrence of the same parameter
  is allowed and is not rewritten. An arrow flips polarity only in its input. -/
  def avoidsDemand {n : Nat} (i : Fin n) {p : Polarity} (t : Ty (Fin n) p) : Bool :=
    match t with
    | .param j => match p with | .producer => true | .demand => decide (j ≠ i)
    | .arrow domain out => avoidsDemand i domain && avoidsDemand i out
    | .union l r | .inter l r => avoidsDemand i l && avoidsDemand i r
    | .record fields => avoidsDemandRow i fields
    | _ => true
  termination_by structural t
  def avoidsDemandRow {n : Nat} (i : Fin n) {p : Polarity} (row : RecordTy (Fin n) p) : Bool :=
    match row with
    | .nil => true
    | .cons _ t tail => avoidsDemand i t && avoidsDemandRow i tail
  termination_by structural row
end

def replaceDemand {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand) : Assignment n :=
  fun p j => match p with
  | .producer => a .producer j
  | .demand => if j=i then d else a .demand j

theorem avoided_subst_unchanged {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    {p : Polarity} (t : Ty (Fin n) p) (safe : avoidsDemand i t = true) :
    t.subst (replaceDemand a i d) = t.subst a := by
  revert safe
  apply Ty.rec (motive_1 := fun _ ty =>
      avoidsDemand i ty = true → ty.subst (replaceDemand a i d) = ty.subst a)
    (motive_2 := fun _ row =>
      avoidsDemandRow i row = true → row.subst (replaceDemand a i d) = row.subst a) (t := t)
  case param =>
    intro p j safe
    cases p <;> simp_all [avoidsDemand,replaceDemand,Ty.subst]
  case arrow =>
    intro _ domain out left right safe
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    simp [Ty.subst,left l,right r]
  case union =>
    intro l r left right safe
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp safe
    simp [Ty.subst,left hl,right hr]
  case inter =>
    intro l r left right safe
    obtain ⟨hl,hr⟩ := Bool.and_eq_true_iff.mp safe
    simp [Ty.subst,left hl,right hr]
  case record =>
    intro _ fs ih safe
    simp [Ty.subst,ih safe]
  case cons =>
    intro _ label field tail left right safe
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    simp [RecordTy.subst,left l,right r]
  all_goals intro; intros; rfl

private def directDemandInput {n : Nat} (i : Fin n) : Bound (Fin n) → Option (Ty (Fin n) .producer)
  | .accepts q (.param j) => if j=i then some q else none
  | _ => none

private def avoidsDemandBound {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .accepts p d => avoidsDemand i p && avoidsDemand i d
  | .subtype p q => avoidsDemand i p && avoidsDemand i q

def peelableDemandBound {n : Nat} (i : Fin n) (row : Bound (Fin n)) : Bool :=
  match directDemandInput i row with
  | some source => avoidsDemand i source
  | none => avoidsDemandBound i row

private theorem direct_input_exact {n : Nat} {i : Fin n} {row : Bound (Fin n)}
    {p : Ty (Fin n) .producer} (found : directDemandInput i row = some p) :
    row = .accepts p (.param i) := by
  cases row with
  | subtype l r => cases found
  | accepts l r =>
    cases r <;> simp [directDemandInput] at found
    obtain ⟨rfl,rfl⟩ := found
    rfl

private theorem avoided_bound_unchanged {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    (row : Bound (Fin n)) (ok : avoidsDemandBound i row = true) :
    Apply.Holds (replaceDemand a i d) row ↔ Apply.Holds a row := by
  cases row with
  | subtype p q =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    change Subtype (p.subst (replaceDemand a i d)) (q.subst (replaceDemand a i d)) ↔ _
    rw [avoided_subst_unchanged a i d _ l,avoided_subst_unchanged a i d _ r]
  | accepts p q =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    change Accepts CastTable.empty (p.subst (replaceDemand a i d)) (q.subst (replaceDemand a i d)) ↔ _
    rw [avoided_subst_unchanged a i d _ l,avoided_subst_unchanged a i d _ r]

private theorem direct_bound_exact {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    {row : Bound (Fin n)} {p : Ty (Fin n) .producer} (found : directDemandInput i row = some p)
    (ok : peelableDemandBound i row = true) :
    Apply.Holds (replaceDemand a i d) row ↔ Accepts CastTable.empty (p.subst a) d := by
  have safe : avoidsDemand i p = true := by simpa [peelableDemandBound,found] using ok
  rw [direct_input_exact found]
  change Accepts CastTable.empty (p.subst (replaceDemand a i d)) ((Ty.param i).subst (replaceDemand a i d)) ↔ _
  simp [avoided_subst_unchanged _ _ _ _ safe,Ty.subst,replaceDemand]

private def openLowers (s : Scheme) (a : Assignment s.parameters) (i : Fin s.parameters) : List MonoTy :=
  ((s.bounds.filterMap (directDemandInput i)).map (Ty.subst a))

def chooseDemand (s : Scheme) (a : Assignment s.parameters) (i : Fin s.parameters) : Demand :=
  canonicalGreat (joinLower (openLowers s a i))

/-- Once the other signed views are fixed, a slot used on the demand side
only by direct lower rows can be eliminated. Its occurrences on the
producer side remain untouched. This theorem changes neither the set of
admissible choices of those other views nor any independent result body. -/
theorem peel_demand_exact (s : Scheme) (a : Assignment s.parameters) (i : Fin s.parameters)
    (guard : ∀ row ∈ s.bounds, peelableDemandBound i row = true) :
    (∃ d : Demand, Model (facts s) (replaceDemand a i d)) ↔
      Model (facts s) (replaceDemand a i (chooseDemand s a i)) := by
  constructor
  · rintro ⟨old,model⟩
    obtain ⟨compat,valid⟩ := (model_exact s _).mp model
    have accepted : ∀ t ∈ openLowers s a i, Accepts CastTable.empty t old := by
      intro t member
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp member
      obtain ⟨row,used,read⟩ := List.mem_filterMap.mp hp
      exact (direct_bound_exact a i old read (guard row used)).mp (valid row used)
    have best := canonical_greatest (joinLower (openLowers s a i))
    have covers := best.2 old ((join_lower_exact _ _).mpr accepted)
    have fits := (join_lower_exact _ _).mp best.1
    apply (model_exact s _).mpr
    constructor
    · intro j c k q seen
      by_cases same : j = i
      · subst j
        simpa [chooseDemand,replaceDemand] using (covers c k q (by simpa [replaceDemand] using compat i c k q seen))
      · simpa [replaceDemand,same] using compat j c k q seen
    · intro row used
      cases read : directDemandInput i row with
      | none =>
        have avoid : avoidsDemandBound i row = true := by simpa [peelableDemandBound,read] using guard row used
        exact (avoided_bound_unchanged _ _ _ row avoid).mpr
          ((avoided_bound_unchanged _ _ _ row avoid).mp (valid row used))
      | some p =>
        exact (direct_bound_exact a i _ read (guard row used)).mpr
          (fits _ (List.mem_map.mpr ⟨p,List.mem_filterMap.mpr ⟨row,used,read⟩,rfl⟩))
  · exact fun model => ⟨chooseDemand s a i,model⟩

theorem peel_preserves_result (s : Scheme) (i : Fin s.parameters)
    (guard : ∀ row ∈ s.bounds, peelableDemandBound i row = true)
    (bodyGuard : avoidsDemand i s.body = true) (t : MonoTy) :
    s.Instance t ↔ ∃ base : Assignment s.parameters,
      Model (facts s) (replaceDemand base i (chooseDemand s base i)) ∧ s.body.subst base = t := by
  constructor
  · rintro ⟨a,compat,valid,result⟩
    have original := (model_exact s a).mpr ⟨compat,fun row used => by cases row <;> exact valid _ used⟩
    have same : replaceDemand a i (a .demand i) = a := by
      funext p j
      cases p with
      | producer => rfl
      | demand => by_cases eq : j=i <;> simp_all [replaceDemand]
    exact ⟨a,(peel_demand_exact s a i guard).mp ⟨a .demand i,same.symm ▸ original⟩,result⟩
  · rintro ⟨a,model,result⟩
    obtain ⟨compat,valid⟩ := (model_exact s _).mp model
    exact ⟨replaceDemand a i (chooseDemand s a i),compat,(fun row used => by cases row <;> exact valid _ used),(avoided_subst_unchanged a i _ s.body bodyGuard).trans result⟩

#print axioms avoidsDemand
#print axioms chooseDemand
#print axioms peel_demand_exact
#print axioms peel_preserves_result


private theorem read_atomic {p : Polarity} (h : Head) :
    (BoundlessLet.read (headType p h)).isSome = true := by cases h <;> rfl

private theorem read_atom_envelope (t : AtomDomain.Tree) :
    (BoundlessLet.read (atomEnvelope t)).isSome = true := by
  cases list : t.heads with
  | nil => simp [atomEnvelope,list]; rfl
  | cons h rest =>
    by_cases all : rest.all (fun a => decide (a=h)) = true
    · simpa [atomEnvelope,list,all] using read_atomic (p := .producer) h
    · simp [atomEnvelope,list,all]; rfl

private theorem read_atom_great (p : MonoTy) :
    (BoundlessLet.read (atomGreat p)).isSome = true := by
  cases found : producerHeads p with
  | none => simp [atomGreat,found]; rfl
  | some xs =>
    cases xs with
    | nil => simp [atomGreat,found]; rfl
    | cons h rest =>
      by_cases all : rest.all (fun a => decide (a=h)) = true
      · simpa [atomGreat,found,all] using read_atomic (p := .demand) h
      · simp [atomGreat,found,all]; rfl

private theorem read_print_row {p : Polarity} (get : Nat → Option (Ty Empty p))
    (ok : ∀ l field, get l = some field → (BoundlessLet.read field).isSome = true)
    (labels : List Nat) : (BoundlessLet.readRow (printRow get labels)).isSome = true := by
  induction labels with
  | nil => rfl
  | cons l ls ih =>
    cases read : get l with
    | none => simpa [printRow,read] using ih
    | some field =>
      have hf := ok l _ read
      cases a : BoundlessLet.read field <;> cases b : BoundlessLet.readRow (printRow get ls) <;>
        simp_all [printRow,BoundlessLet.readRow]

private theorem canonical_outputs_read (n : Nat) :
    (∀ p, (BoundlessLet.read (greatestWithin n p)).isSome = true) ∧
    (∀ d, (BoundlessLet.read (leastWithin n d)).isSome = true) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun _ => rfl⟩
  | succ n ih =>
    constructor
    · intro p
      by_cases bottom : producerHeads p = some []
      · simp [greatestWithin,bottom]; rfl
      cases form : recordsProfile p with
      | true =>
        have row := read_print_row (fun l => (producerField p l).map (greatestWithin n))
          (fun l d h => by
            cases located : producerField p l <;> simp [located] at h
            subst d
            exact ih.1 _) (writtenLabels p)
        cases read : BoundlessLet.readRow (printRow
          (fun l => (producerField p l).map (greatestWithin n)) (writtenLabels p))
        · simp [read] at row
        · simp [greatestWithin,bottom,form,BoundlessLet.read,read]
      | false =>
        cases read : callProfile p with
        | none => simpa [greatestWithin,bottom,form,read] using read_atom_great p
        | some profile =>
          have l := ih.2 profile.formal
          have r := ih.1 profile.output
          cases hd : BoundlessLet.read (leastWithin n profile.formal)
          · simp [hd] at l
          · cases hr : BoundlessLet.read (greatestWithin n profile.output)
            · simp [hr] at r
            · simp only [greatestWithin,bottom,form,read,Bool.false_eq_true,ite_false]
              change ((BoundlessLet.read (leastWithin n profile.formal)).bind fun a =>
                (BoundlessLet.read (greatestWithin n profile.output)).map (AnnotationTy.arrow a)).isSome = true
              rw [hd,hr]
              rfl
    · intro d
      cases clash : DisjointDomain.disjoint d with
      | true => simp [leastWithin,clash]; rfl
      | false =>
        cases found : AtomDomain.read d with
        | some t => simpa [leastWithin,clash,found] using read_atom_envelope t
        | none =>
          cases picked : requiredCalls d with
          | none =>
            have row := read_print_row (fun l => (demandField d l).map (leastWithin n))
              (fun l p h => by
                cases located : demandField d l <;> simp [located] at h
                subst p
                exact ih.2 _) (requestedLabels d)
            cases read : BoundlessLet.readRow (printRow
              (fun l => (demandField d l).map (leastWithin n)) (requestedLabels d))
            · simp [read] at row
            · simp [leastWithin,clash,found,picked,BoundlessLet.read,read]
          | some profile =>
            have l := ih.1 profile.arguments
            have r := ih.2 profile.returns
            cases hd : BoundlessLet.read (greatestWithin n profile.arguments)
            · simp [hd] at l
            · cases hr : BoundlessLet.read (leastWithin n profile.returns)
              · simp [hr] at r
              · simp only [leastWithin,clash,found,picked,Bool.false_eq_true,ite_false]
                change ((BoundlessLet.read (greatestWithin n profile.arguments)).bind fun a =>
                  (BoundlessLet.read (leastWithin n profile.returns)).map (AnnotationTy.arrow a)).isSome = true
                rw [hd,hr]
                rfl

/-- The canonical output is readable without a join or meet constructor;
the default is unreachable on a canonical least producer. -/
def mirrorLeast (d : Demand) : Demand :=
  ((BoundlessLet.read (canonicalLeast d)).map (AnnotationTy.toTy .demand)).getD .any

theorem least_has_exact_mirror (d : Demand) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (canonicalLeast d) q ↔ Probe.holdsAt c k (mirrorLeast d) q := by
  have accepted := (canonical_outputs_read (canonicalHeight d + 1)).2 d
  change (BoundlessLet.read (canonicalLeast d)).isSome = true at accepted
  cases read : BoundlessLet.read (canonicalLeast d) with
  | none => simp [read] at accepted
  | some ann =>
    have picked : mirrorLeast d = ann.toTy .demand := by simp [mirrorLeast,read]
    rw [picked,← BoundlessLet.reads_exact _ _ read]
    exact (AnnotationViews.holds_eq c k ann q).symm

inductive DirectReaches {n : Nat} (edge : Fin n → Fin n → Prop) : Fin n → Fin n → Prop
  | reflexive (i) : DirectReaches edge i i
  | step {i j k} : edge i j → DirectReaches edge j k → DirectReaches edge i k

/-- The direct-variable cycle theorem needs only the finite propagated lists,
with membership specified by ordinary directed reachability. The equivalence
does not unroll a cyclic type, and never identifies the original two views. -/
theorem direct_graph_exact {n : Nat} (edge : Fin n → Fin n → Prop)
    (low : Fin n → List MonoTy) (hard reached : Fin n → List Demand)
    (complete : ∀ i d, d ∈ reached i ↔ ∃ j, DirectReaches edge i j ∧ d ∈ hard j) :
    (∃ a : Assignment n, Intro.Compatible a ∧
      (∀ i p, p ∈ low i → Accepts CastTable.empty p (a .demand i)) ∧
      (∀ i d, d ∈ hard i → Accepts CastTable.empty (a .producer i) d) ∧
      (∀ i j, edge i j → Accepts CastTable.empty (a .producer i) (a .demand j))) ↔
    ∀ i p, p ∈ low i → ∀ k q, Probe.holdsAt CastTable.empty k (canonicalLeast (together (reached i))) q →
      Probe.holdsAt CastTable.empty k p q := by
  let chosen := fun i => canonicalLeast (together (reached i))
  have extremal : ∀ i, LeastProducer (together (reached i)) (chosen i) :=
    fun i => canonical_least (together (reached i))
  constructor
  · rintro ⟨a,cohere,bottom,hardFit,edges⟩ i p used k q obs
    have carries : ∀ {i j : Fin n}, DirectReaches edge i j →
        ∀ d ∈ hard j, Accepts CastTable.empty (a .producer i) d := by
      intro i j journey
      induction journey with
      | reflexive i => exact hardFit i
      | step link _ ih =>
        intro d inList k test need
        exact edges _ _ link k test (cohere _ CastTable.empty k test (ih d inList k test need))
    have holdsAll : Accepts CastTable.empty (a .producer i) (together (reached i)) := by
      apply together_accepts
      intro D got
      obtain ⟨j,journey,necessary⟩ := (complete i D).mp got
      exact carries journey D necessary
    exact bottom i p used k q (cohere i CastTable.empty k q ((extremal i).2 _ holdsAll CastTable.empty k q obs))
  · intro closed
    let req := fun i => mirrorLeast (together (reached i))
    have same : ∀ i c k q, Probe.holdsAt c k (chosen i) q ↔ Probe.holdsAt c k (req i) q :=
      fun i c k q => least_has_exact_mirror _ c k q
    let a : Assignment n := fun p i => match p with | .producer => chosen i | .demand => req i
    refine ⟨a,fun i c k q h => (same i c k q).mp h,?_,?_,?_⟩
    · intro i p member k q tested
      exact closed i p member k q ((same i CastTable.empty k q).mpr tested)
    · intro i d inList k q need
      have member := (complete i d).mpr ⟨i,.reflexive i,inList⟩
      exact (extremal i).1 k q (together_observes member need)
    · intro i j link k q verified
      have subset : Accepts CastTable.empty (chosen i) (together (reached j)) := by
        apply together_accepts
        intro d used depth test need
        obtain ⟨endAt,journey,needed⟩ := (complete j d).mp used
        have prolonged := (complete i d).mpr ⟨endAt,.step link journey,needed⟩
        exact (extremal i).1 depth test (together_observes prolonged need)
      exact (extremal j).2 _ subset CastTable.empty k q ((same j CastTable.empty k q).mpr verified)

#print axioms least_has_exact_mirror
#print axioms direct_graph_exact


private def tagged {n : Nat} (hard : Fin n → List Demand) : List (Fin n × Demand) :=
  (List.finRange n).flatMap fun i => (hard i).map (Prod.mk i)

private theorem tagged_iff {n : Nat} (hard : Fin n → List Demand) (i : Fin n) (d : Demand) :
    (i,d) ∈ tagged hard ↔ d ∈ hard i := by simp [tagged]

private def sendDirect {n : Nat} (edges : List (Fin n × Fin n)) (seen : List (Fin n × Demand)) :
    List (Fin n × Demand) :=
  edges.flatMap fun (i,j) => (seen.filterMap fun (v,d) => if v=j then some (i,d) else none)

private theorem send_direct_iff {n : Nat} (edges : List (Fin n × Fin n))
    (seen : List (Fin n × Demand)) (i : Fin n) (d : Demand) :
    (i,d) ∈ sendDirect edges seen ↔ ∃ j, (i,j) ∈ edges ∧ (j,d) ∈ seen := by
  constructor
  · intro member
    obtain ⟨⟨src,dst⟩,allowed,produced⟩ := List.mem_flatMap.mp member
    obtain ⟨⟨slot,req⟩,prior,eq⟩ := List.mem_filterMap.mp produced
    by_cases matched : slot = dst
    · simp [matched] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨dst,allowed,matched ▸ prior⟩
    · simp [matched] at eq
  · rintro ⟨j,edge,prior⟩
    exact List.mem_flatMap.mpr ⟨(i,j),edge,
      List.mem_filterMap.mpr ⟨(j,d),prior,by simp⟩⟩

private def directUniverse {n : Nat} (hard : Fin n → List Demand) : List (Fin n × Demand) :=
  (List.finRange n).flatMap fun i => ((List.finRange n).flatMap hard).map (Prod.mk i)

private def directClosure {n : Nat} (edges : List (Fin n × Fin n)) (hard : Fin n → List Demand) :
    List (Fin n × Demand) :=
  ConstraintWorklist.close (sendDirect edges) (directUniverse hard) (tagged hard)

def directNeeds {n : Nat} (edges : List (Fin n × Fin n)) (hard : Fin n → List Demand) (i : Fin n) : List Demand :=
  (directClosure edges hard).filterMap fun (v,d) => if v=i then some d else none

theorem direct_needs_exact {n : Nat} (edges : List (Fin n × Fin n)) (hard : Fin n → List Demand)
    (i : Fin n) (d : Demand) :
    d ∈ directNeeds edges hard i ↔
      ∃ j, DirectReaches (fun x y => (x,y) ∈ edges) i j ∧ d ∈ hard j := by
  have select_iff : d ∈ directNeeds edges hard i ↔ (i,d) ∈ directClosure edges hard := by
    constructor
    · intro member
      obtain ⟨⟨v,x⟩,inside,read⟩ := List.mem_filterMap.mp member
      by_cases same : v=i
      · subst v
        simp at read
        subst x
        exact inside
      · simp [same] at read
    · intro member
      exact List.mem_filterMap.mpr ⟨(i,d),member,by simp⟩
  rw [select_iff]
  constructor
  · intro known
    let inv : Fin n × Demand → Prop := fun (v,q) =>
      ∃ u, DirectReaches (fun x y => (x,y) ∈ edges) v u ∧ q ∈ hard u
    apply ConstraintWorklist.preserves (sendDirect edges) (directUniverse hard) (tagged hard) inv _ _ _ known
    · rintro ⟨v,q⟩ used
      exact ⟨v,.reflexive v,(tagged_iff hard _ _).mp used⟩
    · intro state ih
      rintro ⟨v,q⟩ new
      obtain ⟨w,link,here⟩ := (send_direct_iff edges state v q).mp new
      obtain ⟨u,path,emitted⟩ := ih _ here
      exact ⟨u,.step link path,emitted⟩
  · rintro ⟨j,path,member⟩
    clear select_iff
    have finiteClosure := ConstraintWorklist.closed (sendDirect edges) (directUniverse hard) (tagged hard)
    induction path with
    | reflexive v => exact finiteClosure.1 ((tagged_iff hard _ _).mpr member)
    | @step src via last link _ ih =>
      apply finiteClosure.2.2
      · exact (send_direct_iff edges (directClosure edges hard) _ _).mpr ⟨via,link,ih member⟩
      · exact List.mem_append_right _ (by
          exact List.mem_flatMap.mpr ⟨src,List.mem_finRange src,List.mem_map.mpr ⟨d,
            List.mem_flatMap.mpr ⟨last,List.mem_finRange last,member⟩,rfl⟩⟩)

def directCheck {n : Nat} (edges : List (Fin n × Fin n)) (low : Fin n → List MonoTy)
    (hard : Fin n → List Demand) : Bool :=
  (List.finRange n).all fun i => (low i).all fun p =>
    GroundCheck.accepts p (mirrorLeast (together (directNeeds edges hard i)))

theorem direct_check_exact {n : Nat} (edges : List (Fin n × Fin n)) (low : Fin n → List MonoTy)
    (hard : Fin n → List Demand) :
    directCheck edges low hard = true ↔
    ∃ a : Assignment n, Intro.Compatible a ∧
      (∀ i p, p ∈ low i → Accepts CastTable.empty p (a .demand i)) ∧
      (∀ i d, d ∈ hard i → Accepts CastTable.empty (a .producer i) d) ∧
      (∀ i j, (i,j) ∈ edges → Accepts CastTable.empty (a .producer i) (a .demand j)) := by
  rw [direct_graph_exact _ _ _ _ (direct_needs_exact edges hard)]
  constructor
  · intro ok i p member k q seen
    have first := List.all_eq_true.mp ok i (List.mem_finRange i)
    have second := List.all_eq_true.mp first p member
    exact (GroundCheck.accepts_iff _ _).mp second k q ((least_has_exact_mirror _ _ _ _).mp seen)
  · intro good
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro p member
    exact (GroundCheck.accepts_iff _ _).mpr (fun k q seen =>
      good i p member k q ((least_has_exact_mirror _ _ _ _).mpr seen))

#print axioms directCheck
#print axioms direct_needs_exact
#print axioms direct_check_exact


mutual
  /-- A variance guard can forbid chosen signed variable occurrences.
  The domain of an arrow flips occurrence polarity. -/
  def withoutViews {n : Nat} (forbid : Polarity → Fin n → Bool)
      {p : Polarity} (t : Ty (Fin n) p) : Bool :=
    match t with
    | .param i => !forbid p i
    | .arrow a b => withoutViews forbid a && withoutViews forbid b
    | .union a b | .inter a b => withoutViews forbid a && withoutViews forbid b
    | .record fields => withoutRowViews forbid fields
    | _ => true
  termination_by structural t
  def withoutRowViews {n : Nat} (forbid : Polarity → Fin n → Bool)
      {p : Polarity} (row : RecordTy (Fin n) p) : Bool :=
    match row with
    | .nil => true
    | .cons _ t rest => withoutViews forbid t && withoutRowViews forbid rest
  termination_by structural row
end

theorem subst_agrees_away {n : Nat} (forbid : Polarity → Fin n → Bool)
    (a b : Assignment n) (same : ∀ p i, forbid p i = false → a p i = b p i)
    {p : Polarity} (t : Ty (Fin n) p) (guard : withoutViews forbid t = true) :
    t.subst a = t.subst b := by
  revert guard
  apply Ty.rec (motive_1 := fun _ ty => withoutViews forbid ty = true → ty.subst a = ty.subst b)
    (motive_2 := fun _ fs => withoutRowViews forbid fs = true → fs.subst a = fs.subst b) (t := t)
  case param =>
    intro p i safe
    have outside : forbid p i = false := by
      cases f : forbid p i <;> simp_all [withoutViews]
    exact same p i outside
  case arrow =>
    intro _ t u left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp [Ty.subst,left l,right r]
  case union =>
    intro t u left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp [Ty.subst,left l,right r]
  case inter =>
    intro t u left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    simp [Ty.subst,left l,right r]
  case record =>
    intro _ fs ih ok
    simp [Ty.subst,ih ok]
  case cons =>
    intro _ l t fs left right ok
    obtain ⟨x,y⟩ := Bool.and_eq_true_iff.mp ok
    simp [RecordTy.subst,left x,right y]
  all_goals intro; intros; rfl

private def onlyPositive {n : Nat} (sel : Fin n → Bool) : Polarity → Fin n → Bool
  | .producer => sel
  | .demand => fun _ => false

private def onlyNegative {n : Nat} (sel : Fin n → Bool) : Polarity → Fin n → Bool
  | .producer => fun _ => false
  | .demand => sel

def keepsOutside {n : Nat} (sel : Fin n → Bool) (original other : Assignment n) : Prop :=
  ∀ p i, sel i = false → other p i = original p i

private def blendViews {n : Nat} (pos neg : Assignment n) : Assignment n
  | .producer,i => pos .producer i
  | .demand,i => neg .demand i

private theorem keep_pos_only {n : Nat} (sel : Fin n → Bool) {old new : Assignment n}
    (same : keepsOutside sel old new) {p : Polarity} (t : Ty (Fin n) p)
    (ok : withoutViews (onlyPositive sel) t = true) :
    t.subst new = t.subst (blendViews old new) := by
  apply subst_agrees_away _ _ _ _ _ ok
  intro p i used
  cases p
  · exact same .producer i used
  · rfl

private theorem keep_neg_only {n : Nat} (sel : Fin n → Bool) {old new : Assignment n}
    (same : keepsOutside sel old new) {p : Polarity} (t : Ty (Fin n) p)
    (ok : withoutViews (onlyNegative sel) t = true) :
    t.subst new = t.subst (blendViews new old) := by
  apply subst_agrees_away _ _ _ _ _ ok
  intro p i used
  cases p
  · rfl
  · exact same .demand i used

private def residualGuard {n : Nat} (sel : Fin n → Bool) : Bound (Fin n) → Bool
  | .accepts p d => withoutViews (onlyPositive sel) p && withoutViews (onlyPositive sel) d
  | .subtype p q => withoutViews (onlyPositive sel) p && withoutViews (onlyNegative sel) q

/-- Shrinking the paired views preserves each remaining structurally
covariant row. Arrows are handled by the existing signed substitution
theorem, not by a new rule for any source form. -/
theorem block_shrink_preserves_residual {n : Nat} (sel : Fin n → Bool)
    (a b : Assignment n) (same : keepsOutside sel a b)
    (smaller : ∀ p i, DemandContainment.Includes (b p i) (a p i))
    (r : Bound (Fin n)) (guard : residualGuard sel r = true) (known : Apply.Holds a r) :
    Apply.Holds b r := by
  have posGuard {p : Polarity} (t : Ty (Fin n) p) : OrderedView a (blendViews a b) t :=
    signed_substitution a (blendViews a b) (fun _ _ _ _ h => h) (fun i => smaller .demand i) t
  have negGuard {p : Polarity} (t : Ty (Fin n) p) : OrderedView (blendViews b a) a t :=
    signed_substitution (blendViews b a) a (fun i => smaller .producer i) (fun _ _ _ _ h => h) t
  cases r with
  | accepts p d =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp guard
    have incP : DemandContainment.Includes (p.subst a) (p.subst b) := by
      rw [keep_pos_only sel same p lhs]
      exact posGuard p
    have incD : DemandContainment.Includes (d.subst b) (d.subst a) := by
      rw [keep_pos_only sel same d rhs]
      exact posGuard d
    intro k q needed
    exact incP _ k q (known k q (incD _ k q needed))
  | subtype p q =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp guard
    have incP : DemandContainment.Includes (p.subst a) (p.subst b) := by
      rw [keep_pos_only sel same p lhs]
      exact posGuard p
    have incQ : DemandContainment.Includes (q.subst b) (q.subst a) := by
      rw [keep_neg_only sel same q rhs]
      exact negGuard q
    intro c d haveQ k q needed
    exact incP c k q (known c d (fun k q test => incQ c k q (haveQ k q test)) k q needed)

#print axioms subst_agrees_away
#print axioms block_shrink_preserves_residual


private def asBlockEdge {n : Nat} (sel : Fin n → Bool) : Bound (Fin n) → Option (Fin n × Fin n)
  | .accepts (.param i) (.param j) => if sel i && sel j then some (i,j) else none
  | _ => none

private def asBlockNeed {n : Nat} (sel : Fin n → Bool) :
    Bound (Fin n) → Option (Fin n × Ty (Fin n) .demand)
  | .accepts (.param i) d => if sel i && withoutViews (fun _ => sel) d then some (i,d) else none
  | _ => none

def blockRowGuard {n : Nat} (sel : Fin n → Bool) (r : Bound (Fin n)) : Bool :=
  (asBlockEdge sel r).isSome || (asBlockNeed sel r).isSome || residualGuard sel r

private theorem edge_shape {n : Nat} {sel : Fin n → Bool} {r : Bound (Fin n)} {i j : Fin n}
    (read : asBlockEdge sel r = some (i,j)) :
    r = .accepts (.param i) (.param j) ∧ sel i = true ∧ sel j = true := by
  cases r with
  | subtype p q => cases read
  | accepts p d =>
    cases p <;> try cases read
    rename_i v
    cases d <;> try cases read
    rename_i w
    by_cases ok : (sel v && sel w) = true
    · simp [asBlockEdge,ok] at read
      rcases read with ⟨rfl,rfl⟩
      exact ⟨rfl,(Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩
    · simp [asBlockEdge,ok] at read

private theorem need_shape {n : Nat} {sel : Fin n → Bool} {r : Bound (Fin n)} {i : Fin n}
    {d : Ty (Fin n) .demand} (read : asBlockNeed sel r = some (i,d)) :
    r = .accepts (.param i) d ∧ sel i = true ∧ withoutViews (fun _ => sel) d = true := by
  cases r with
  | subtype p q => cases read
  | accepts p q =>
    cases p <;> try cases read
    rename_i v
    by_cases ok : (sel v && withoutViews (fun _ => sel) q) = true
    · simp [asBlockNeed,ok] at read
      rcases read with ⟨rfl,rfl⟩
      exact ⟨rfl,(Bool.and_eq_true_iff.mp ok).1,(Bool.and_eq_true_iff.mp ok).2⟩
    · simp [asBlockNeed,ok] at read

private def blockEdges {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool) :=
  rows.filterMap (asBlockEdge sel)

private def blockHard {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base : Assignment n) (i : Fin n) : List Demand :=
  rows.filterMap fun r =>
    (asBlockNeed sel r).bind fun (j,d) => if j=i then some (d.subst base) else none

private theorem edge_member {n : Nat} {rows : List (Bound (Fin n))} {sel : Fin n → Bool}
    {i j : Fin n} (used : (i,j) ∈ blockEdges rows sel) :
    .accepts (.param i) (.param j) ∈ rows ∧ sel i = true ∧ sel j = true := by
  obtain ⟨r,listed,read⟩ := List.mem_filterMap.mp used
  obtain ⟨rfl,hi,hj⟩ := edge_shape read
  exact ⟨listed,hi,hj⟩

private theorem hard_member {n : Nat} {rows : List (Bound (Fin n))} {sel : Fin n → Bool}
    {base : Assignment n} {i : Fin n} {d : Demand} (used : d ∈ blockHard rows sel base i) :
    ∃ q : Ty (Fin n) .demand, .accepts (.param i) q ∈ rows ∧ sel i = true ∧
      withoutViews (fun _ => sel) q = true ∧ q.subst base = d := by
  obtain ⟨r,listed,read⟩ := List.mem_filterMap.mp used
  cases h : asBlockNeed sel r with
  | none => simp [h] at read
  | some v =>
    rcases v with ⟨j,q⟩
    by_cases same : j=i
    · subst j
      have equal : q.subst base = d := by simpa [h] using read
      obtain ⟨rfl,hi,hq⟩ := need_shape h
      exact ⟨q,listed,hi,hq,equal⟩
    · simp [h,same] at read

private theorem need_is_hard {n : Nat} {rows : List (Bound (Fin n))} {sel : Fin n → Bool}
    (a : Assignment n) {r : Bound (Fin n)} {i : Fin n} {d : Ty (Fin n) .demand}
    (used : r ∈ rows) (read : asBlockNeed sel r = some (i,d)) :
    d.subst a ∈ blockHard rows sel a i :=
  List.mem_filterMap.mpr ⟨r,used,by simp [read]⟩

private def gathered {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base : Assignment n) (i : Fin n) : Demand :=
  together (directNeeds (blockEdges rows sel) (blockHard rows sel base) i)

/-- Only the outside assignment is read. The selected views are rebuilt
from the pointed finite worklist of written hard clauses. -/
def canonicalBlock {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base : Assignment n) : Assignment n :=
  fun p i => if sel i then
    match p with
    | .producer => canonicalLeast (gathered rows sel base i)
    | .demand => mirrorLeast (gathered rows sel base i)
  else base p i

theorem canonical_block_outside {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base : Assignment n) : keepsOutside sel base (canonicalBlock rows sel base) := by
  intro p i outside
  simp [canonicalBlock,outside]

private theorem used_need_holds {n : Nat} {rows : List (Bound (Fin n))}
    {sel : Fin n → Bool} {base : Assignment n} {i : Fin n} {d : Demand}
    (found : d ∈ blockHard rows sel base i) :
    Accepts CastTable.empty (canonicalLeast (gathered rows sel base i)) d := by
  have here := (direct_needs_exact (blockEdges rows sel) (blockHard rows sel base) i d).mpr
    ⟨i,.reflexive i,found⟩
  exact fun k q needed => (canonical_least (gathered rows sel base i)).1 k q
    (together_observes here needed)

private theorem used_edge_holds {n : Nat} {rows : List (Bound (Fin n))}
    {sel : Fin n → Bool} (base : Assignment n) {i j : Fin n} (edge : (i,j) ∈ blockEdges rows sel) :
    Accepts CastTable.empty (canonicalLeast (gathered rows sel base i)) (mirrorLeast (gathered rows sel base j)) := by
  have above : Accepts CastTable.empty (canonicalLeast (gathered rows sel base i)) (gathered rows sel base j) := by
    apply together_accepts
    intro d got k q needed
    obtain ⟨v,path,fromHard⟩ := (direct_needs_exact (blockEdges rows sel) (blockHard rows sel base) j d).mp got
    have seen := (direct_needs_exact (blockEdges rows sel) (blockHard rows sel base) i d).mpr
      ⟨v,.step edge path,fromHard⟩
    exact (canonical_least (gathered rows sel base i)).1 k q (together_observes seen needed)
  intro k q needed
  exact (canonical_least (gathered rows sel base j)).2 _ above CastTable.empty k q
    ((least_has_exact_mirror _ _ _ _).mpr needed)

private theorem original_accepts_gathered {n : Nat} {rows : List (Bound (Fin n))}
    {sel : Fin n → Bool} {base a : Assignment n} (same : keepsOutside sel base a)
    (oldCoh : Intro.Compatible a) (oldRows : ∀ r ∈ rows, Apply.Holds a r) (i : Fin n) :
    Accepts CastTable.empty (a .producer i) (gathered rows sel base i) := by
  have extendsHard : ∀ {u v : Fin n}, DirectReaches (fun x y => (x,y) ∈ blockEdges rows sel) u v →
      ∀ d ∈ blockHard rows sel base v, Accepts CastTable.empty (a .producer u) d := by
    intro u v path
    induction path with
    | reflexive u =>
      intro d usage
      obtain ⟨q,listed,_,safe,rfl⟩ := hard_member usage
      have eq := subst_agrees_away (fun _ => sel) a base (fun p i notSel => same p i notSel) q safe
      intro k probe needed
      have passed := oldRows (.accepts (.param u) q) listed
      exact passed k probe (by rw [eq]; exact needed)
    | step edge _ ih =>
      intro d used k probe needed
      obtain ⟨line,_,_⟩ := edge_member edge
      have linked := oldRows _ line
      exact linked k probe (oldCoh _ CastTable.empty k probe (ih d used k probe needed))
  apply together_accepts
  intro d got
  obtain ⟨v,follow,used⟩ := (direct_needs_exact (blockEdges rows sel) (blockHard rows sel base) i d).mp got
  exact extendsHard follow d used

#print axioms canonicalBlock
#print axioms original_accepts_gathered


/-- The canonical block is smaller than every original solution in
both observation orders, even when the rest of the assignment is open. -/
theorem canonical_block_minimal {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base a : Assignment n) (same : keepsOutside sel base a) (oldCoh : Intro.Compatible a)
    (oldRows : ∀ row ∈ rows, Apply.Holds a row) :
    ∀ p i, DemandContainment.Includes (canonicalBlock rows sel base p i) (a p i) := by
  intro p i c k q got
  cases h : sel i with
  | false =>
    rw [canonical_block_outside rows sel base p i h,← same p i h] at got
    exact got
  | true =>
    have reach := original_accepts_gathered same oldCoh oldRows i
    have least := (canonical_least (gathered rows sel base i)).2 _ reach c k q
    cases p with
    | producer => exact least (by simpa [canonicalBlock,h] using got)
    | demand =>
      exact oldCoh i c k q (least ((least_has_exact_mirror _ _ _ _).mpr
        (by simpa [canonicalBlock,h] using got)))

/-- Model existence at the fixed outside assignment reduces to checking
one canonical reconstruction of the selected paired views. Unlike an
isolated direct-graph test, the other rows may contain open nested
arrows and records whenever their signed variance preserves validity. -/
theorem canonical_block_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters)
    (guard : ∀ r ∈ s.bounds, blockRowGuard sel r = true) :
    (∃ a, keepsOutside sel base a ∧ Model (facts s) a) ↔ Model (facts s) (canonicalBlock s.bounds sel base) := by
  constructor
  · rintro ⟨a,same,model⟩
    obtain ⟨cohere,rows⟩ := (model_exact s a).mp model
    have smaller := canonical_block_minimal s.bounds sel base a same cohere rows
    have unchanged : keepsOutside sel a (canonicalBlock s.bounds sel base) :=
      fun p i h => (canonical_block_outside s.bounds sel base p i h).trans (same p i h).symm
    apply (model_exact s _).mpr
    constructor
    · intro i c k q known
      cases h : sel i with
      | false =>
        rw [unchanged .demand i h]
        exact cohere i c k q ((unchanged .producer i h) ▸ known)
      | true =>
        simpa [canonicalBlock,h] using
          (least_has_exact_mirror (gathered s.bounds sel base i) c k q).mp
            (by simpa [canonicalBlock,h] using known)
    · intro row seen
      have safe := guard row seen
      cases ed : asBlockEdge sel row with
      | some pair =>
        rcases pair with ⟨i,j⟩
        have inGraph : (i,j) ∈ blockEdges s.bounds sel := List.mem_filterMap.mpr ⟨row,seen,ed⟩
        obtain ⟨rfl,hi,hj⟩ := edge_shape ed
        simpa [Apply.Holds,Ty.subst,canonicalBlock,hi,hj] using used_edge_holds base inGraph
      | none =>
        cases need : asBlockNeed sel row with
        | some pair =>
          rcases pair with ⟨i,d⟩
          have hard := need_is_hard base seen need
          obtain ⟨rfl,hi,hfree⟩ := need_shape need
          have eq := subst_agrees_away (fun _ => sel) (canonicalBlock s.bounds sel base) base
            (canonical_block_outside s.bounds sel base) d hfree
          change Accepts CastTable.empty (canonicalBlock s.bounds sel base .producer i)
            (d.subst (canonicalBlock s.bounds sel base))
          rw [eq]
          simpa [canonicalBlock,hi] using used_need_holds hard
        | none =>
          have ready : residualGuard sel row = true := by simpa [blockRowGuard,ed,need] using safe
          exact block_shrink_preserves_residual sel a _ unchanged smaller row ready (rows row seen)
  · exact fun model => ⟨_,canonical_block_outside s.bounds sel base,model⟩

theorem canonical_block_preserves_instances (s : Scheme) (sel : Fin s.parameters → Bool)
    (guard : ∀ r ∈ s.bounds, blockRowGuard sel r = true)
    (bodyGuard : withoutViews (fun _ => sel) s.body = true) (t : MonoTy) :
    s.Instance t ↔ ∃ base : Assignment s.parameters,
      Model (facts s) (canonicalBlock s.bounds sel base) ∧ s.body.subst base = t := by
  constructor
  · rintro ⟨base,coh,rows,output⟩
    have model := (model_exact s base).mpr ⟨coh,fun r used => by cases r <;> exact rows _ used⟩
    exact ⟨base,(canonical_block_exact s sel base guard).mp ⟨base,fun _ _ _ => rfl,model⟩,output⟩
  · rintro ⟨base,model,output⟩
    obtain ⟨coh,rows⟩ := (model_exact s _).mp model
    have eq := subst_agrees_away (fun _ => sel) (canonicalBlock s.bounds sel base) base
      (canonical_block_outside s.bounds sel base) s.body bodyGuard
    exact ⟨canonicalBlock s.bounds sel base,coh,(fun r used => by cases r <;> exact rows _ used),eq.trans output⟩

#print axioms canonical_block_minimal
#print axioms canonical_block_exact
#print axioms canonical_block_preserves_instances


/-- The original body may mention selected demand views contravariantly.
If it does not mention their positive views, the constructed instance is below the
original one, even when exact equality of result types is not preserved. -/
theorem canonical_block_covers_instances (s : Scheme) (sel : Fin s.parameters → Bool)
    (guard : ∀ r ∈ s.bounds, blockRowGuard sel r = true)
    (outputGuard : withoutViews (onlyPositive sel) s.body = true) (t : MonoTy)
    (input : s.Instance t) :
    ∃ base : Assignment s.parameters,
      Model (facts s) (canonicalBlock s.bounds sel base) ∧
      Subtype (s.body.subst (canonicalBlock s.bounds sel base)) t := by
  obtain ⟨base,coh,all,rfl⟩ := input
  have rows : ∀ r ∈ s.bounds, Apply.Holds base r := fun r used => by cases r <;> exact all _ used
  have model := (model_exact s base).mpr ⟨coh,rows⟩
  let b := canonicalBlock s.bounds sel base
  have same := canonical_block_outside s.bounds sel base
  have keep := (canonical_block_exact s sel base guard).mp ⟨base,fun _ _ _ => rfl,model⟩
  have less := canonical_block_minimal s.bounds sel base base (fun _ _ _ => rfl) coh rows
  have bodyGreater : DemandContainment.Includes (s.body.subst base) (s.body.subst b) := by
    rw [keep_pos_only sel same s.body outputGuard]
    exact signed_substitution base (blendViews base b) (fun _ _ _ _ seen => seen)
      (fun i => less .demand i) s.body
  exact ⟨base,keep,FunctionOrder.subtype_of_probes bodyGreater⟩

#print axioms canonical_block_covers_instances


private def annotationAt (rows : List (Nat × AnnotationTy Empty)) (label : Nat) : Option (AnnotationTy Empty) :=
  match rows with
  | [] => none
  | (key,a)::rest => if key=label then some a else annotationAt rest label

private def annotationRow (p : Polarity) (rows : List (Nat × AnnotationTy Empty)) : RecordTy Empty p :=
  match (AnnotationTy.record rows).toTy p with
  | .record r => r
  | _ => .nil

private theorem annotation_at_exact (p : Polarity) (rows : List (Nat × AnnotationTy Empty)) (l : Nat) :
    CastExtension.fieldAt (annotationRow p rows) l = (annotationAt rows l).map (AnnotationTy.toTy p) := by
  induction rows with
  | nil => rfl
  | cons hd tail ih =>
    rcases hd with ⟨i,e⟩
    change (if i=l then some (e.toTy p) else CastExtension.fieldAt (annotationRow p tail) l) =
      (if i=l then some e else annotationAt tail l).map (AnnotationTy.toTy p)
    by_cases same : i=l <;> simp [same,ih]

private theorem annotation_child_smaller (rows : List (Nat × AnnotationTy Empty)) (l : Nat)
    (a : AnnotationTy Empty) (located : annotationAt rows l = some a) : sizeOf a < sizeOf rows := by
  induction rows with
  | nil => cases located
  | cons hd rs ih =>
    rcases hd with ⟨i,p⟩
    by_cases atFirst : i=l
    · simp [annotationAt,atFirst] at located
      subst p
      simp +arith
    · have below : sizeOf a < sizeOf rs := ih (by simpa [annotationAt,atFirst] using located)
      simp +arith
      omega

private theorem accepts_visible_annotation (p : MonoTy) (rows : List (Nat × AnnotationTy Empty))
    (checked : Accepts CastTable.empty p ((AnnotationTy.record rows).toTy .demand))
    (l : Nat) (child : AnnotationTy Empty) (found : annotationAt rows l = some child) :
    ∃ value, producerField p l = some value ∧ Accepts CastTable.empty value (child.toTy .demand) := by
  have fieldAt : CastExtension.fieldAt (annotationRow .demand rows) l = some (child.toTy .demand) := by
    rw [annotation_at_exact,found]
    rfl
  have one : Accepts CastTable.empty p (.record (.cons l (child.toTy .demand) .nil)) := by
    intro k probe required
    apply checked
    change Probe.holdsAt CastTable.empty k (.record (annotationRow .demand rows)) probe
    cases probe
    case trivial => exact CastExtension.triv _ _ _
    case records => cases k <;> exact True.intro
    case field sought sub =>
      obtain ⟨payload,used,seen⟩ := (CastExtension.holds_field _ _ _ _ _).mp required
      by_cases eq : l=sought
      · subst sought
        simp [CastExtension.fieldAt] at used
        subst payload
        exact (CastExtension.holds_field _ _ _ _ _).mpr ⟨_,fieldAt,seen⟩
      · simp [CastExtension.fieldAt,eq] at used
    all_goals cases k <;> cases required
  have fits := (producer_field_acceptance _ _ _ _).mp one
  cases row : producerField p l with
  | none => rw [row] at fits; exact False.elim fits
  | some x => exact ⟨x,rfl,by simpa [row,fitsProjected] using fits⟩

/-- For a closed rigid target, its opposite annotation view tests precisely
the all-cast producer obligation. The result does not assume that a
general union/intersection target has such an exact test. -/
theorem rigid_target_observations (spec : AnnotationTy Empty) (source : MonoTy)
    (fits : Accepts CastTable.empty source (spec.toTy .demand)) :
    DemandContainment.Includes (spec.toTy .producer) source := by
  cases spec with
  | param i => exact nomatch i
  | any => exact any_included _
  | never =>
    intro c k q _
    exact FunctionOrder.holds_from_empty c k _ _ (fits k q (FunctionOrder.neverProbe _ _ _))
  | int => exact (least_atomic .int).2 _ fits
  | bool => exact (least_atomic .bool).2 _ fits
  | unit => exact (least_atomic .unit).2 _ fits
  | nominal i => exact (least_atomic (.nominal i)).2 _ fits
  | arrow domain output =>
    obtain ⟨prof,read,argument,returns⟩ :=
      (call_profile_accepts_empty source (domain.toTy .producer) (output.toTy .demand)).mp fits
    have includesResult := rigid_target_observations output prof.output returns
    intro c k q seen
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case call actual test =>
      apply (call_profile_exact _ _ _ _ _).mpr
      refine ⟨prof,read,?_,?_⟩
      · cases k with
        | zero => exact True.intro
        | succ depth =>
          intro atom required
          exact seen.1 atom ((AnnotationViews.holds_eq CastTable.empty depth domain atom).mpr
            (argument depth atom required))
      · cases k with
        | zero => exact includesResult c 0 test seen.2
        | succ k => exact includesResult c (k+1) test seen.2
    all_goals cases k <;> cases seen
  | record rows =>
    intro c k q seen
    cases q
    case trivial => exact CastExtension.triv _ _ _
    case records =>
      have atEmpty : Probe.holdsAt CastTable.empty 0 source .records := fits 0 .records True.intro
      exact (records_profile_exact _ _ _).mpr ((records_profile_exact _ _ _).mp atEmpty)
    case field l test =>
      change Probe.holdsAt c k (.record (annotationRow .producer rows)) (.field l test) at seen
      obtain ⟨v,chosen,has⟩ := (CastExtension.holds_field _ _ _ _ _).mp seen
      rw [annotation_at_exact] at chosen
      cases get : annotationAt rows l with
      | none => simp [get] at chosen
      | some aim =>
        simp [get] at chosen
        subst v
        obtain ⟨p,field,admitted⟩ := accepts_visible_annotation source rows fits l aim get
        have measure : sizeOf aim < sizeOf rows := annotation_child_smaller rows l aim get
        apply (producer_field_exact _ _ _ _ _).mpr
        rw [field]
        exact rigid_target_observations aim p admitted c k test has
    all_goals cases k <;> cases seen
termination_by sizeOf spec
decreasing_by
  all_goals simp_wf; subst spec; simp +arith <;> omega

/-- No comparison over arbitrary tables remains for a rigid upper type.
This is a semantic equivalence, not a change in the cast-table policy. -/
theorem subtype_to_rigid_iff (source : MonoTy) (spec : AnnotationTy Empty) :
    Subtype source (spec.toTy .producer) ↔ Accepts CastTable.empty source (spec.toTy .demand) := by
  constructor
  · intro sub
    exact sub CastTable.empty _ (fun k q seen => (AnnotationViews.holds_eq _ k spec q).mp seen)
  · intro fit
    exact FunctionOrder.subtype_of_probes (rigid_target_observations spec source fit)

#print axioms rigid_target_observations
#print axioms subtype_to_rigid_iff


theorem lifted_closed_has_no_views {n : Nat} (forbid : Polarity → Fin n → Bool)
    {p : Polarity} (t : Ty Empty p) :
    withoutViews forbid (MonomorphicCtor.liftClosed t) = true := by
  apply Ty.rec (motive_1 := fun _ ty => withoutViews forbid (MonomorphicCtor.liftClosed ty) = true)
    (motive_2 := fun _ row => withoutRowViews forbid (row.subst (fun _ x => Empty.elim x)) = true) (t := t)
  case param => intro _ name; exact nomatch name
  all_goals intros; simp_all [MonomorphicCtor.liftClosed,Ty.subst,RecordTy.subst,withoutViews,withoutRowViews]

/-- Specialize only types known from the outside of the block, and
turn a rigid upper check into its exact empty-table obligation. -/
def freezeUpper {n : Nat} (sel : Fin n → Bool) (base : Assignment n)
    (r : Bound (Fin n)) : Bound (Fin n) :=
  match r with
  | .subtype p q =>
    if withoutViews (fun _ => sel) q then
      match BoundlessLet.read (q.subst base) with
      | some ann => .accepts p (MonomorphicCtor.liftClosed (ann.toTy .demand))
      | none => r
    else r
  | .accepts .. => r

theorem freeze_upper_preserves_row {n : Nat} (sel : Fin n → Bool)
    (base a : Assignment n) (same : keepsOutside sel base a) (r : Bound (Fin n)) :
    Apply.Holds a (freezeUpper sel base r) ↔ Apply.Holds a r := by
  cases r with
  | accepts p d => rfl
  | subtype p q =>
    cases closed : withoutViews (fun _ => sel) q with
    | false => simp [freezeUpper,closed]
    | true =>
      cases read : BoundlessLet.read (q.subst base) with
      | none => simp [freezeUpper,closed,read]
      | some ann =>
        have eq := subst_agrees_away (fun _ => sel) a base (fun p i outside => same p i outside) q closed
        have describes := BoundlessLet.reads_exact (q.subst base) ann read
        simp only [freezeUpper,closed,ite_true,read,Apply.Holds,MonomorphicCtor.subst_lift_closed]
        rw [eq,← describes]
        exact (subtype_to_rigid_iff _ _).symm

abbrev frozenPacket (s : Scheme) (sel : Fin s.parameters → Bool) (base : Assignment s.parameters) : Scheme :=
  ⟨s.parameters,s.bounds.map (freezeUpper sel base),s.body⟩

theorem freeze_upper_preserves_model (s : Scheme) (sel : Fin s.parameters → Bool)
    (base a : Assignment s.parameters) (same : keepsOutside sel base a) :
    Model (facts (frozenPacket s sel base)) a ↔ Model (facts s) a := by
  rw [model_exact,model_exact]
  apply and_congr_right
  intro _
  constructor
  · intro checked row member
    exact (freeze_upper_preserves_row sel base a same row).mp
      (checked (freezeUpper sel base row) (List.mem_map.mpr ⟨row,member,rfl⟩))
  · intro checked r member
    obtain ⟨row,used,rfl⟩ := List.mem_map.mp member
    exact (freeze_upper_preserves_row sel base a same row).mpr (checked row used)

theorem canonical_frozen_block_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters)
    (guard : ∀ row ∈ (frozenPacket s sel base).bounds, blockRowGuard sel row = true) :
    (∃ a, keepsOutside sel base a ∧ Model (facts s) a) ↔
    Model (facts s) (canonicalBlock (frozenPacket s sel base).bounds sel base) := by
  let frozen := frozenPacket s sel base
  have reconstructed := canonical_block_outside frozen.bounds sel base
  constructor
  · rintro ⟨a,same,model⟩
    have after := (freeze_upper_preserves_model s sel base a same).mpr model
    have solved := (canonical_block_exact frozen sel base guard).mp ⟨a,same,after⟩
    exact (freeze_upper_preserves_model s sel base _ reconstructed).mp solved
  · intro good
    exact ⟨_,reconstructed,good⟩

#print axioms lifted_closed_has_no_views
#print axioms freeze_upper_preserves_row
#print axioms canonical_frozen_block_exact


open ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation (checkFast check_fast_exact)

/-- Substituting a proposed assignment gives closed types. Checking
that assignment is total, even when finding one is not. -/
private def checkClosedRow {n : Nat} (a : Assignment n) : Bound (Fin n) → Bool
  | .accepts p d => GroundCheck.accepts (p.subst a) (d.subst a)
  | .subtype p q => checkFast (p.subst a) (q.subst a)

private theorem checked_closed_row_exact {n : Nat} (a : Assignment n) (row : Bound (Fin n)) :
    checkClosedRow a row = true ↔ Apply.Holds a row := by
  cases row with
  | accepts p d => exact GroundCheck.accepts_iff _ _
  | subtype p q => exact check_fast_exact _ _

private def checkClosedRows {n : Nat} (a : Assignment n) (rows : List (Bound (Fin n))) : Bool :=
  rows.all (checkClosedRow a)

private theorem checked_rows_exact {n : Nat} (a : Assignment n) (rows : List (Bound (Fin n))) :
    checkClosedRows a rows = true ↔ ∀ row ∈ rows, Apply.Holds a row := by
  rw [checkClosedRows,List.all_eq_true]
  exact ⟨fun h r m => (checked_closed_row_exact a r).mp (h r m),
    fun h r m => (checked_closed_row_exact a r).mpr (h r m)⟩

def OutsideCoherent {n : Nat} (sel : Fin n → Bool) (base : Assignment n) : Prop :=
  ∀ i, sel i = false → ObsCoherent (base .demand i) (base .producer i)

theorem canonical_block_coherent {n : Nat} (rows : List (Bound (Fin n))) (sel : Fin n → Bool)
    (base : Assignment n) (known : OutsideCoherent sel base) :
    Intro.Compatible (canonicalBlock rows sel base) := by
  intro i c k q obs
  cases h : sel i with
  | false =>
    exact (by simpa [canonicalBlock,h] using known i h c k q (by simpa [canonicalBlock,h] using obs))
  | true =>
    simpa [canonicalBlock,h] using (least_has_exact_mirror (gathered rows sel base i) c k q).mp
      (by simpa [canonicalBlock,h] using obs)

/-- Decision within one fibre of the outside assignment. Every completed
Boolean answer is exact. The open-fragment guard may still fail. -/
def checkBlockFibre (s : Scheme) (sel : Fin s.parameters → Bool) (base : Assignment s.parameters) : Option Bool :=
  let rewritten := frozenPacket s sel base
  if rewritten.bounds.all (blockRowGuard sel) then
    some (checkClosedRows (canonicalBlock rewritten.bounds sel base) rewritten.bounds)
  else none

theorem check_block_fibre_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters) (outside : OutsideCoherent sel base)
    (answer : Bool) (returned : checkBlockFibre s sel base = some answer) :
    answer = true ↔ ∃ a, keepsOutside sel base a ∧ Model (facts s) a := by
  let rewritten := frozenPacket s sel base
  let chosen := canonicalBlock rewritten.bounds sel base
  by_cases permitted : rewritten.bounds.all (blockRowGuard sel) = true
  · have result : checkClosedRows chosen rewritten.bounds = answer :=
      by simpa [checkBlockFibre,rewritten,chosen,permitted] using returned
    have every := checked_rows_exact chosen rewritten.bounds
    rw [result] at every
    have same := canonical_block_outside rewritten.bounds sel base
    have coh := canonical_block_coherent rewritten.bounds sel base outside
    have transport : Model (facts rewritten) chosen ↔ Model (facts s) chosen :=
      freeze_upper_preserves_model s sel base chosen same
    have remove := canonical_frozen_block_exact s sel base
      (fun row used => List.all_eq_true.mp permitted row used)
    refine every.trans (Iff.trans ?_ (transport.trans remove.symm))
    exact ⟨fun rows => (model_exact _ _).mpr ⟨coh,rows⟩,fun known => ((model_exact _ _).mp known).2⟩
  · have no : (frozenPacket s sel base).bounds.all (blockRowGuard sel) ≠ true := permitted
    simp [checkBlockFibre,no] at returned

#print axioms canonical_block_coherent
#print axioms checkBlockFibre
#print axioms check_block_fibre_exact


def MaskLE {n : Nat} (a b : Fin n → Bool) : Prop :=
  ∀ i, a i = true → b i = true

theorem without_views_narrows {n : Nat} (a b : Polarity → Fin n → Bool)
    (subset : ∀ p i, a p i = true → b p i = true)
    {p : Polarity} (t : Ty (Fin n) p) (guard : withoutViews b t = true) :
    withoutViews a t = true := by
  revert guard
  apply Ty.rec (motive_1 := fun _ ty => withoutViews b ty = true → withoutViews a ty = true)
    (motive_2 := fun _ row => withoutRowViews b row = true → withoutRowViews a row = true) (t := t)
  case param =>
    intro p i ok
    cases next : a p i
    · simp [withoutViews,next]
    · simp [withoutViews,subset p i next] at ok
  case arrow =>
    intro _ t u left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left l,right r⟩
  case union | inter =>
    intro t u left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left l,right r⟩
  case record => intro _ row ih ok; exact ih ok
  case cons =>
    intro _ _ _ _ left right ok
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨left l,right r⟩
  all_goals intros; rfl

private theorem positive_subset {n : Nat} {a b : Fin n → Bool} (subset : MaskLE a b) :
    ∀ p i, onlyPositive a p i = true → onlyPositive b p i = true := by
  intro p i ok
  cases p
  · exact subset i ok
  · cases ok

private theorem negative_subset {n : Nat} {a b : Fin n → Bool} (subset : MaskLE a b) :
    ∀ p i, onlyNegative a p i = true → onlyNegative b p i = true := by
  intro p i ok
  cases p
  · cases ok
  · exact subset i ok

private theorem residual_guard_narrows {n : Nat} {a b : Fin n → Bool} (sub : MaskLE a b)
    (r : Bound (Fin n)) (ok : residualGuard b r = true) : residualGuard a r = true := by
  cases r with
  | accepts p q =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨without_views_narrows _ _ (positive_subset sub) _ lhs,
      without_views_narrows _ _ (positive_subset sub) _ rhs⟩
  | subtype p q =>
    obtain ⟨lhs,rhs⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨without_views_narrows _ _ (positive_subset sub) _ lhs,
      without_views_narrows _ _ (negative_subset sub) _ rhs⟩

private theorem closed_no_positive {n : Nat} (sel : Fin n → Bool) {p : Polarity} (t : Ty (Fin n) p)
    (free : withoutViews (fun _ => sel) t = true) : withoutViews (onlyPositive sel) t = true := by
  apply without_views_narrows _ _ _ _ free
  intro p i chosen
  cases p
  · exact chosen
  · cases chosen

theorem block_row_guard_narrows {n : Nat} {a b : Fin n → Bool} (sub : MaskLE a b)
    (row : Bound (Fin n)) (ok : blockRowGuard b row = true) :
    blockRowGuard a row = true := by
  cases edge : asBlockEdge b row with
  | some ij =>
    rcases ij with ⟨i,j⟩
    obtain ⟨rfl,_,_⟩ := edge_shape edge
    cases ai : a i <;> cases aj : a j <;>
      simp [blockRowGuard,asBlockEdge,asBlockNeed,residualGuard,withoutViews,onlyPositive,ai,aj]
  | none =>
    cases need : asBlockNeed b row with
    | some id =>
      rcases id with ⟨i,d⟩
      obtain ⟨rfl,_,free⟩ := need_shape need
      have noA := without_views_narrows (fun _ => a) (fun _ => b) (fun _ i h => sub i h) d free
      have forward := closed_no_positive a d noA
      cases h : a i <;>
        simp [blockRowGuard,asBlockNeed,residualGuard,withoutViews,onlyPositive,h,noA,forward]
    | none =>
      have previous : residualGuard b row = true := by simpa [blockRowGuard,edge,need] using ok
      simp [blockRowGuard,residual_guard_narrows sub row previous]

def extendMask {n : Nat} (a : Fin n → Bool) (i : Fin n) : Fin n → Bool :=
  fun j => (j.val==i.val) || a j

private theorem extend_mask_other {n : Nat} (a : Fin n → Bool) (i j : Fin n) (h : j ≠ i) :
    extendMask a i j = a j := by
  have distinct : j.val ≠ i.val := fun e => h (Fin.ext e)
  simp [extendMask,distinct]

private theorem extends_self {n : Nat} (a : Fin n → Bool) (i : Fin n) : MaskLE a (extendMask a i) :=
  fun j was => by simp [extendMask,was]

private theorem extends_down {n : Nat} {a b : Fin n → Bool} (sub : MaskLE a b) (i : Fin n) :
    MaskLE (extendMask a i) (extendMask b i) := by
  intro j mark
  by_cases same : j=i
  · simp [extendMask,same]
  · have was : a j = true := by simpa only [extend_mask_other _ _ _ same] using mark
    simp [extendMask,sub j was]

private def greedyMask {n : Nat} (legal : (Fin n → Bool) → Bool) :
    (Fin n → Bool) → List (Fin n) → (Fin n → Bool)
  | a,[] => a
  | a,i::rest => greedyMask legal (if legal (extendMask a i) then extendMask a i else a) rest
termination_by structural _ xs => xs

private theorem greedy_valid {n : Nat} (legal : (Fin n → Bool) → Bool)
    (xs : List (Fin n)) (a : Fin n → Bool) (valid : legal a = true) :
    legal (greedyMask legal a xs) = true := by
  induction xs generalizing a with
  | nil => exact valid
  | cons i rest ih =>
    cases read : legal (extendMask a i)
    · simpa [greedyMask,read] using ih a valid
    · simpa [greedyMask,read] using ih (extendMask a i) read

private theorem greedy_grows {n : Nat} (legal : (Fin n → Bool) → Bool) (xs : List (Fin n))
    (a : Fin n → Bool) : MaskLE a (greedyMask legal a xs) := by
  induction xs generalizing a with
  | nil => exact fun _ h => h
  | cons i rest ih =>
    cases read : legal (extendMask a i)
    · simpa [greedyMask,read] using ih a
    · intro j old
      simpa [greedyMask,read] using ih (extendMask a i) j (extends_self a i j old)

private theorem greedy_locally_maximal {n : Nat} (legal : (Fin n → Bool) → Bool)
    (hereditary : ∀ x y, MaskLE x y → legal y = true → legal x = true)
    (xs : List (Fin n)) (a : Fin n → Bool) :
    ∀ i ∈ xs, greedyMask legal a xs i = false → legal (extendMask (greedyMask legal a xs) i) = false := by
  induction xs generalizing a with
  | nil => intro i h; cases h
  | cons v tail ih =>
    intro i mem absent
    cases allowed : legal (extendMask a v) with
    | false =>
      have skipped : greedyMask legal a (v::tail) = greedyMask legal a tail := by simp [greedyMask,allowed]
      rw [skipped] at absent ⊢
      rcases List.mem_cons.mp mem with rfl | later
      · cases next : legal (extendMask (greedyMask legal a tail) i)
        · rfl
        · have proof := hereditary _ _ (extends_down (greedy_grows legal tail a) i) next
          rw [allowed] at proof
          cases proof
      · exact ih a i later absent
    | true =>
      have taken : greedyMask legal a (v::tail) = greedyMask legal (extendMask a v) tail := by simp [greedyMask,allowed]
      rw [taken] at absent ⊢
      rcases List.mem_cons.mp mem with rfl | later
      · have contains := greedy_grows legal tail (extendMask a i) i (by simp [extendMask])
        rw [absent] at contains
        cases contains
      · exact ih (extendMask a v) i later absent

def chooseBlock {n : Nat} (rows : List (Bound (Fin n))) : Fin n → Bool :=
  greedyMask (fun sel => rows.all (blockRowGuard sel)) (fun _ => false) (List.finRange n)

private theorem all_outside_is_valid {n : Nat} (rows : List (Bound (Fin n))) :
    rows.all (blockRowGuard (fun _ => false)) = true := by
  have noForbidden {p : Polarity} (t : Ty (Fin n) p) (forbid : Polarity → Fin n → Bool)
      (empty : ∀ q i, forbid q i = false) : withoutViews forbid t = true := by
    apply Ty.rec (motive_1 := fun _ ty => withoutViews forbid ty = true)
      (motive_2 := fun _ r => withoutRowViews forbid r = true) (t := t)
    all_goals intros; simp_all [withoutViews,withoutRowViews]
  apply List.all_eq_true.mpr
  intro r _
  cases r with
  | accepts p q =>
    have lhs := noForbidden p (onlyPositive (fun _ => false)) (by intro q _; cases q <;> rfl)
    have rhs := noForbidden q (onlyPositive (fun _ => false)) (by intro q _; cases q <;> rfl)
    simp [blockRowGuard,residualGuard,lhs,rhs]
  | subtype p q =>
    have lhs := noForbidden p (onlyPositive (fun _ => false)) (by intro q _; cases q <;> rfl)
    have rhs := noForbidden q (onlyNegative (fun _ => false)) (by intro q _; cases q <;> rfl)
    simp [blockRowGuard,residualGuard,lhs,rhs]

theorem choose_block_valid {n : Nat} (rows : List (Bound (Fin n))) :
    rows.all (blockRowGuard (chooseBlock rows)) = true := by
  unfold chooseBlock
  exact greedy_valid (fun sel => rows.all (blockRowGuard sel)) (List.finRange n) (fun _ => false)
    (all_outside_is_valid rows)

theorem choose_block_inclusion_maximal {n : Nat} (rows : List (Bound (Fin n))) (larger : Fin n → Bool)
    (above : MaskLE (chooseBlock rows) larger) (valid : rows.all (blockRowGuard larger) = true) :
    MaskLE larger (chooseBlock rows) := by
  have hereditary (a b : Fin n → Bool) (sub : MaskLE a b) (yes : rows.all (blockRowGuard b) = true) :
      rows.all (blockRowGuard a) = true := List.all_eq_true.mpr (fun r mem =>
    block_row_guard_narrows sub r (List.all_eq_true.mp yes r mem))
  intro i member
  cases h : chooseBlock rows i
  · have rejected := greedy_locally_maximal _ hereditary (List.finRange n) (fun _ => false) i
      (List.mem_finRange i) h
    have subset : MaskLE (extendMask (chooseBlock rows) i) larger := by
      intro j marked
      by_cases same : j=i
      · simpa [same] using member
      · exact above j (by simpa only [extend_mask_other _ _ _ same] using marked)
    have admissible := hereditary _ _ subset valid
    change rows.all (blockRowGuard (extendMask (chooseBlock rows) i)) = false at rejected
    rw [admissible] at rejected
    cases rejected
  · rfl

#print axioms greedyMask
#print axioms extendMask
#print axioms blockRowGuard
#print axioms chooseBlock
#print axioms choose_block_valid
#print axioms choose_block_inclusion_maximal


private theorem frozen_guard_narrows {n : Nat} {a b : Fin n → Bool} (sub : MaskLE a b)
    (base : Assignment n) (r : Bound (Fin n)) (ok : blockRowGuard b (freezeUpper b base r) = true) :
    blockRowGuard a (freezeUpper a base r) = true := by
  cases r with
  | accepts p d => exact block_row_guard_narrows sub _ ok
  | subtype p q =>
    cases freezeB : withoutViews (fun _ => b) q with
    | true =>
      have freezeA := without_views_narrows (fun _ => a) (fun _ => b) (fun _ i h => sub i h) q freezeB
      have same : freezeUpper a base (.subtype p q) = freezeUpper b base (.subtype p q) := by
        simp [freezeUpper,freezeA,freezeB]
      rw [same]
      exact block_row_guard_narrows sub _ ok
    | false =>
      have old : blockRowGuard b (.subtype p q) = true := by simpa [freezeUpper,freezeB] using ok
      have plain := block_row_guard_narrows sub _ old
      cases freezeA : withoutViews (fun _ => a) q with
      | false => simpa [freezeUpper,freezeA] using plain
      | true =>
        cases read : BoundlessLet.read (q.subst base) with
        | none => simpa [freezeUpper,freezeA,read] using plain
        | some ann =>
          have oldSafe : residualGuard b (.subtype p q) = true := by
            simpa [blockRowGuard,asBlockEdge,asBlockNeed] using old
          have left := without_views_narrows _ _ (positive_subset sub) p
            (Bool.and_eq_true_iff.mp oldSafe).1
          have right := lifted_closed_has_no_views (onlyPositive a) (ann.toTy .demand)
          simp [freezeUpper,freezeA,read,blockRowGuard,residualGuard,left,right]

def frozenLegal (s : Scheme) (base : Assignment s.parameters) (sel : Fin s.parameters → Bool) : Bool :=
  (frozenPacket s sel base).bounds.all (blockRowGuard sel)

theorem frozen_legal_narrows (s : Scheme) (base : Assignment s.parameters)
    {a b : Fin s.parameters → Bool} (sub : MaskLE a b) (ok : frozenLegal s base b = true) :
    frozenLegal s base a = true := by
  apply List.all_eq_true.mpr
  intro row member
  obtain ⟨raw,used,rfl⟩ := List.mem_map.mp member
  exact frozen_guard_narrows sub base raw (List.all_eq_true.mp ok _
    (List.mem_map.mpr ⟨raw,used,rfl⟩))

/-- Greedy order is used only to choose a simultaneous elimination block,
not to enumerate candidate types. Inclusion maximality is relative to
the signed structural guard, not to all possible exact reductions. -/
def chooseFrozenBlock (s : Scheme) (base : Assignment s.parameters) : Fin s.parameters → Bool :=
  greedyMask (frozenLegal s base) (fun _ => false) (List.finRange s.parameters)

theorem choose_frozen_valid (s : Scheme) (base : Assignment s.parameters) :
    frozenLegal s base (chooseFrozenBlock s base) = true := by
  apply greedy_valid
  exact all_outside_is_valid (frozenPacket s (fun _ => false) base).bounds

theorem choose_frozen_inclusion_maximal (s : Scheme) (base : Assignment s.parameters)
    (larger : Fin s.parameters → Bool) (above : MaskLE (chooseFrozenBlock s base) larger)
    (legal : frozenLegal s base larger = true) : MaskLE larger (chooseFrozenBlock s base) := by
  intro i member
  cases h : chooseFrozenBlock s base i
  · have rejected := greedy_locally_maximal (frozenLegal s base)
      (fun _ _ sub ok => frozen_legal_narrows s base sub ok) (List.finRange _) (fun _ => false)
      i (List.mem_finRange i) h
    have subset : MaskLE (extendMask (chooseFrozenBlock s base) i) larger := by
      intro j marked
      by_cases same : j=i
      · simpa [same] using member
      · exact above j (by simpa only [extend_mask_other _ _ _ same] using marked)
    have allowed := frozen_legal_narrows s base subset legal
    change frozenLegal s base (extendMask (chooseFrozenBlock s base) i) = false at rejected
    rw [allowed] at rejected
    cases rejected
  · rfl

theorem automatic_frozen_fibre_exact (s : Scheme) (base : Assignment s.parameters)
    (outside : OutsideCoherent (chooseFrozenBlock s base) base) (answer : Bool)
    (seen : checkBlockFibre s (chooseFrozenBlock s base) base = some answer) :
    answer = true ↔ ∃ a, keepsOutside (chooseFrozenBlock s base) base a ∧ Model (facts s) a :=
  check_block_fibre_exact _ _ _ outside answer seen

#print axioms chooseFrozenBlock
#print axioms choose_frozen_valid
#print axioms choose_frozen_inclusion_maximal
#print axioms automatic_frozen_fibre_exact


/-- Direct acceptance edges with arbitrary closed lower producers and
possibly non-rigid upper unions of atomic producers. -/
structure AtomicNetwork (n : Nat) where
  link : List (Fin n × Fin n)
  lower : Fin n → List MonoTy
  upper : Fin n → List AtomUnionOrder.AtomTree

structure AtomicSolution {n : Nat} (s : AtomicNetwork n) (a : Assignment n) : Prop where
  coherent : Intro.Compatible a
  lower : ∀ i p, p ∈ s.lower i → Accepts CastTable.empty p (a .demand i)
  upper : ∀ i t, t ∈ s.upper i → Subtype (a .producer i) t.ty
  edges : ∀ i j, (i,j) ∈ s.link → Accepts CastTable.empty (a .producer i) (a .demand j)

private def seesHead (p : MonoTy) (h : Head) : Prop :=
  Probe.holdsAt CastTable.empty 0 p (headProbe h)

private def demandHead (d : Demand) (h : Head) : Prop :=
  Probe.holdsAt CastTable.empty 0 d (headProbe h)

private def liveProducer (p : MonoTy) : Bool :=
  match producerHeads p with | some [] => false | _ => true

private theorem live_producer_iff (p : MonoTy) :
    liveProducer p = true ↔ producerHeads p ≠ some [] := by
  cases view : producerHeads p with
  | none => simp [liveProducer,view]
  | some list => cases list <;> simp [liveProducer,view]

private def marker {n : Nat} (i j : Fin n) : List Demand :=
  if i.val = j.val then [.any] else []

private theorem marker_exact {n : Nat} (i j : Fin n) :
    (.any : Demand) ∈ marker i j ↔ i=j := by
  unfold marker
  by_cases equal : i=j
  · subst j
    simp
  · have distinct : i.val ≠ j.val := fun hits => equal (Fin.ext hits)
    simp [distinct,equal]

def networkReach {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) : Bool :=
  (directNeeds edges (fun v => marker v j) i).contains .any

theorem network_reach_exact {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    networkReach edges i j = true ↔ DirectReaches (fun x y => (x,y) ∈ edges) i j := by
  rw [networkReach,List.contains_iff_mem,direct_needs_exact]
  constructor
  · rintro ⟨v,journey,last⟩
    obtain rfl := (marker_exact v j).mp last
    exact journey
  · exact fun journey => ⟨j,journey,(marker_exact j j).mpr rfl⟩

private theorem reach_append {n : Nat} {edge : Fin n → Fin n → Prop} {i j k : Fin n}
    (first : DirectReaches edge i j) (last : DirectReaches edge j k) : DirectReaches edge i k := by
  induction first with
  | reflexive _ => exact last
  | step here _ ih => exact .step here (ih last)

namespace ClosedSignedInterface

/-- A normalized interface with closed syntax at the boundary. The
edges are transport of observations, not arbitrary open subtype or
acceptance rows. Both polarities have their own graph. -/
structure Graph (n : Nat) where
  needs : Fin n → List Demand
  supplies : Fin n → List MonoTy
  valueFlow : List (Fin n × Fin n)
  demandFlow : List (Fin n × Fin n)
  crossFlow : List (Fin n × Fin n)

structure Model {n : Nat} (g : Graph n) (a : Assignment n) : Prop where
  coherent : Intro.Compatible a
  needs : ∀ i d, d ∈ g.needs i → Accepts CastTable.empty (a .producer i) d
  supplies : ∀ i p, p ∈ g.supplies i → Accepts CastTable.empty p (a .demand i)
  valueFlow : ∀ i j, (i,j) ∈ g.valueFlow →
    DemandContainment.Includes (a .producer i) (a .producer j)
  demandFlow : ∀ i j, (i,j) ∈ g.demandFlow →
    DemandContainment.Includes (a .demand i) (a .demand j)
  crossFlow : ∀ i j, (i,j) ∈ g.crossFlow → ObsCoherent (a .demand j) (a .producer i)

private def incoming {n : Nat} (edges : List (Fin n × Fin n)) {α : Type}
    (boundary : Fin n → List α) (i : Fin n) : List α :=
  (List.finRange n).flatMap fun j =>
    if networkReach edges j i then boundary j else []

private def outgoing {n : Nat} (edges : List (Fin n × Fin n)) {α : Type}
    (boundary : Fin n → List α) (i : Fin n) : List α :=
  (List.finRange n).flatMap fun j =>
    if networkReach edges i j then boundary j else []

private theorem incoming_exact {n : Nat} {α : Type} (e : List (Fin n × Fin n))
    (boundary : Fin n → List α) (i : Fin n) (d : α) :
    d ∈ incoming e boundary i ↔
      ∃ j, DirectReaches (fun u v => (u,v) ∈ e) j i ∧ d ∈ boundary j := by
  simp only [incoming,List.mem_flatMap,List.mem_finRange,true_and]
  apply exists_congr
  intro j
  by_cases reaches : networkReach e j i = true
  · simp [reaches,(network_reach_exact e j i).mp reaches]
  · have cannot : ¬ DirectReaches (fun u v => (u,v) ∈ e) j i :=
      fun path => reaches ((network_reach_exact _ _ _).mpr path)
    simp [reaches,cannot]

private theorem outgoing_exact {n : Nat} {α : Type} (e : List (Fin n × Fin n))
    (boundary : Fin n → List α) (i : Fin n) (d : α) :
    d ∈ outgoing e boundary i ↔
      ∃ j, DirectReaches (fun u v => (u,v) ∈ e) i j ∧ d ∈ boundary j := by
  simp only [outgoing,List.mem_flatMap,List.mem_finRange,true_and]
  apply exists_congr
  intro j
  by_cases reaches : networkReach e i j = true
  · simp [reaches,(network_reach_exact e i j).mp reaches]
  · have cannot : ¬ DirectReaches (fun u v => (u,v) ∈ e) i j :=
      fun path => reaches ((network_reach_exact _ _ _).mpr path)
    simp [reaches,cannot]

private def propagatedNeeds {n : Nat} (g : Graph n) (i : Fin n) : Demand :=
  together (incoming g.valueFlow g.needs i)

private def propagatedSupplies {n : Nat} (g : Graph n) (i : Fin n) : MonoTy :=
  joinLower (outgoing g.demandFlow g.supplies i)

/-- Build the least allowed value and greatest allowed requirement at
each slot independently, after propagating the appropriate closed
pressures. No trial assignment is used. -/
def canonical {n : Nat} (g : Graph n) : Assignment n :=
  fun side i => match side with
  | .producer => canonicalLeast (propagatedNeeds g i)
  | .demand => canonicalGreat (propagatedSupplies g i)

private theorem along {n : Nat} {p : Polarity} {e : List (Fin n × Fin n)}
    (v : Fin n → Ty Empty p)
    (flows : ∀ i j, (i,j) ∈ e → DemandContainment.Includes (v i) (v j))
    {i j : Fin n} (walk : DirectReaches (fun x y => (x,y) ∈ e) i j) :
    DemandContainment.Includes (v i) (v j) := by
  induction walk with
  | reflexive _ => exact fun _ _ _ h => h
  | step h _ ih => exact fun c k q seen => ih c k q (flows _ _ h c k q seen)

theorem extremal {n : Nat} (g : Graph n) {a : Assignment n} (existing : Model g a) :
    (∀ i, DemandContainment.Includes (canonical g .producer i) (a .producer i)) ∧
    (∀ i, DemandContainment.Includes (a .demand i) (canonical g .demand i)) := by
  constructor
  · intro i
    apply (canonical_least (propagatedNeeds g i)).2
    apply together_accepts
    intro d present k q h
    obtain ⟨j,path,used⟩ := (incoming_exact _ _ _ _).mp present
    exact along (a .producer) existing.valueFlow path CastTable.empty k q (existing.needs j d used k q h)
  · intro i
    apply (canonical_greatest (propagatedSupplies g i)).2
    apply (join_lower_exact _ _).mpr
    intro p present k q h
    obtain ⟨j,path,used⟩ := (outgoing_exact _ _ _ _).mp present
    exact existing.supplies j p used k q (along (a .demand) existing.demandFlow path CastTable.empty k q h)

private theorem keeps_needs {n : Nat} (g : Graph n) (i : Fin n) :
    ∀ d ∈ incoming g.valueFlow g.needs i, Accepts CastTable.empty (canonical g .producer i) d :=
  fun _ used k q read => (canonical_least (propagatedNeeds g i)).1 k q (together_observes used read)

private theorem keeps_supplies {n : Nat} (g : Graph n) (i : Fin n) :
    ∀ p ∈ outgoing g.demandFlow g.supplies i, Accepts CastTable.empty p (canonical g .demand i) :=
  (join_lower_exact _ _).mp (canonical_greatest (propagatedSupplies g i)).1

private def edges {n : Nat} (g : Graph n) : List (Fin n × Fin n) :=
  (List.finRange n).map (fun i => (i,i)) ++ g.crossFlow

def check {n : Nat} (g : Graph n) : Bool :=
  (edges g).all fun e => ClosedSpine.checkPair
    (canonical g .demand e.2) (canonical g .producer e.1)

theorem check_exact {n : Nat} (g : Graph n) :
    check g = true ↔ ∃ a : Assignment n, Model g a := by
  rw [check,List.all_eq_true]
  constructor
  · intro all
    have crosses (i j : Fin n) (h : (i,j) ∈ edges g) :
        ObsCoherent (canonical g .demand j) (canonical g .producer i) :=
      (ClosedSpine.check_pair_exact _ _).mp (all (i,j) h)
    refine ⟨canonical g,?_⟩
    constructor
    · intro i
      exact crosses i i (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_finRange i,rfl⟩))
    · intro i d used
      exact keeps_needs g i d ((incoming_exact _ _ _ _).mpr ⟨i,.reflexive i,used⟩)
    · intro i p used
      exact keeps_supplies g i p ((outgoing_exact _ _ _ _).mpr ⟨i,.reflexive i,used⟩)
    · intro i j h
      apply (canonical_least (propagatedNeeds g i)).2
      apply together_accepts
      intro d seen
      obtain ⟨v,path,present⟩ := (incoming_exact _ _ _ _).mp seen
      exact keeps_needs g j d ((incoming_exact _ _ _ _).mpr
        ⟨v,reach_append path (.step h (.reflexive j)),present⟩)
    · intro i j h
      apply (canonical_greatest (propagatedSupplies g j)).2
      apply (join_lower_exact _ _).mpr
      intro p seen
      obtain ⟨v,path,present⟩ := (outgoing_exact _ _ _ _).mp seen
      exact keeps_supplies g i p ((outgoing_exact _ _ _ _).mpr ⟨v,.step h path,present⟩)
    · intro i j h
      exact crosses i j (List.mem_append_right _ h)
  · rintro ⟨a,solves⟩ ⟨i,j⟩ edge
    have original : ObsCoherent (a .demand j) (a .producer i) := by
      rcases List.mem_append.mp edge with diag | cross
      · obtain ⟨v,_,equal⟩ := List.mem_map.mp diag
        cases equal
        exact solves.coherent _
      · exact solves.crossFlow i j cross
    have ⟨values,demands⟩ := extremal g solves
    apply (ClosedSpine.check_pair_exact _ _).mpr
    exact fun c k q h => demands j c k q (original c k q (values i c k q h))

#print axioms canonical
#print axioms check
#print axioms extremal
#print axioms check_exact

end ClosedSignedInterface

private def fromLower {n : Nat} (s : AtomicNetwork n) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => networkReach s.link j i && (s.lower j).any liveProducer

private def towardUpper {n : Nat} (s : AtomicNetwork n) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => networkReach s.link i j && !(s.upper j).isEmpty

private theorem from_lower_exact {n : Nat} (s : AtomicNetwork n) (i : Fin n) :
    fromLower s i = true ↔ ∃ j, DirectReaches (fun x y => (x,y) ∈ s.link) j i ∧
      ∃ p ∈ s.lower j, producerHeads p ≠ some [] := by
  simp only [fromLower,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,
    network_reach_exact,live_producer_iff]

private theorem toward_upper_exact {n : Nat} (s : AtomicNetwork n) (i : Fin n) :
    towardUpper s i = true ↔ ∃ j, DirectReaches (fun x y => (x,y) ∈ s.link) i j ∧
      ∃ h, h ∈ s.upper j := by
  simp only [towardUpper,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,network_reach_exact]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  cases s.upper j <;> simp

private theorem lower_flows_forward {n : Nat} (s : AtomicNetwork n) {i j : Fin n}
    (here : (i,j) ∈ s.link) (live : fromLower s i = true) : fromLower s j = true := by
  obtain ⟨source,path,found⟩ := (from_lower_exact s i).mp live
  exact (from_lower_exact s j).mpr ⟨source,reach_append path (.step here (.reflexive j)),found⟩

private theorem upper_flows_backward {n : Nat} (s : AtomicNetwork n) {i j : Fin n}
    (here : (i,j) ∈ s.link) (asked : towardUpper s j = true) : towardUpper s i = true := by
  obtain ⟨target,path,found⟩ := (toward_upper_exact s j).mp asked
  exact (toward_upper_exact s i).mpr ⟨target,.step here path,found⟩

private theorem tree_producer_heads (t : AtomUnionOrder.AtomTree) :
    producerHeads t.ty = some t.heads := by
  induction t with
  | bottom => rfl
  | atom h => cases h <;> rfl
  | fork l r lh rh => simp [AtomUnionOrder.AtomTree.ty,AtomUnionOrder.AtomTree.heads,producerHeads,lh,rh]

private theorem along_demand_head {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ s.link) i j) (h : Head)
    (seen : demandHead (a .demand j) h) : demandHead (a .demand i) h := by
  induction path with
  | reflexive _ => exact seen
  | step link _ later =>
    exact model.coherent _ CastTable.empty 0 _ (model.edges _ _ link 0 _ (later seen))

private theorem live_demand_unique {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i : Fin n} (live : fromLower s i = true)
    {x y : Head} (seenX : demandHead (a .demand i) x) (seenY : demandHead (a .demand i) y) : x=y := by
  by_cases neq : x=y
  · exact neq
  exfalso
  obtain ⟨v,path,p,seed,notBottom⟩ := (from_lower_exact s i).mp live
  have seenL := model.lower v p seed 0 (headProbe x) (along_demand_head model path x seenX)
  have seenR := model.lower v p seed 0 (headProbe y) (along_demand_head model path y seenY)
  exact notBottom (at_least_two_atomic_demands_is_bottom _ _ _ neq seenL seenR)

private theorem asked_demand_nontrivial {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i : Fin n} (active : towardUpper s i = true) :
    ∃ h, demandHead (a .demand i) h := by
  obtain ⟨j,path,tree,upper⟩ := (toward_upper_exact s i).mp active
  let c : CastTable := fun _ _ => True
  have signal : Probe.holdsAt c 0 tree.ty (headProbe .int) :=
    (producer_heads_exact _ _ _ _).mpr ⟨tree.heads,tree_producer_heads tree,fun _ _ => .inr True.intro⟩
  have seen := subtype_keeps_head (model.upper j tree upper) c 0 .int signal
  obtain ⟨h,recorded,_⟩ := (demand_atomic_basis c 0 _ .int).mp (model.coherent j c 0 _ seen)
  exact ⟨h,along_demand_head model path h recorded⟩

private theorem seen_head_meets_upper {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i : Fin n} (live : fromLower s i = true)
    (h : Head) (read : demandHead (a .demand i) h)
    (tree : AtomUnionOrder.AtomTree) (ofSlot : tree ∈ s.upper i) : h ∈ tree.heads := by
  let c : CastTable := fun x y => x ∈ tree.heads ∧ y = different h
  have projected : Probe.holdsAt c 0 tree.ty (headProbe (different h)) :=
    (producer_heads_exact _ _ _ _).mpr ⟨tree.heads,tree_producer_heads tree,fun _ used => .inr ⟨used,rfl⟩⟩
  have observed := subtype_keeps_head (model.upper i tree ofSlot) c 0 _ projected
  obtain ⟨base,needed,casts⟩ :=
    (demand_atomic_basis c 0 (a .demand i) (different h)).mp (model.coherent i c 0 _ observed)
  have same := live_demand_unique model live read needed
  subst base
  exact (casts.resolve_left (different_ne h)).1

#print axioms networkReach
#print axioms network_reach_exact
#print axioms live_demand_unique
#print axioms seen_head_meets_upper


private def participates {n : Nat} (s : AtomicNetwork n) (i : Fin n) : Bool :=
  fromLower s i && towardUpper s i

private def liveLinks {n : Nat} (s : AtomicNetwork n) : List (Fin n × Fin n) :=
  s.link.filter fun (i,j) => participates s i && participates s j

private def componentLinks {n : Nat} (s : AtomicNetwork n) : List (Fin n × Fin n) :=
  liveLinks s ++ (liveLinks s).map Prod.swap

private theorem live_link_iff {n : Nat} {s : AtomicNetwork n} {i j : Fin n} :
    (i,j) ∈ liveLinks s ↔ (i,j) ∈ s.link ∧ participates s i = true ∧ participates s j = true := by
  simp [liveLinks,Bool.and_eq_true]

private theorem undirected_iff {n : Nat} {s : AtomicNetwork n} {i j : Fin n} :
    (i,j) ∈ componentLinks s ↔ (i,j) ∈ liveLinks s ∨ (j,i) ∈ liveLinks s := by
  unfold componentLinks
  rw [List.mem_append]
  apply or_congr_right
  constructor
  · intro found
    obtain ⟨⟨x,y⟩,member,eq⟩ := List.mem_map.mp found
    cases eq
    exact member
  · exact fun got => List.mem_map.mpr ⟨(j,i),got,rfl⟩

private theorem undirected_swap {n : Nat} {s : AtomicNetwork n} {i j : Fin n}
    (here : (i,j) ∈ componentLinks s) : (j,i) ∈ componentLinks s :=
  undirected_iff.mpr (Or.symm (undirected_iff.mp here))

private theorem reverse_component_path {n : Nat} {s : AtomicNetwork n} {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ componentLinks s) i j) :
    DirectReaches (fun x y => (x,y) ∈ componentLinks s) j i := by
  induction path with
  | reflexive _ => exact .reflexive _
  | step h _ pathBack =>
    exact reach_append pathBack (.step (undirected_swap h) (.reflexive _))

private theorem same_component_reach {n : Nat} {s : AtomicNetwork n} {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ componentLinks s) i j) (k : Fin n) :
    networkReach (componentLinks s) i k = networkReach (componentLinks s) j k := by
  have reverse := reverse_component_path path
  have iq : networkReach (componentLinks s) i k = true → networkReach (componentLinks s) j k = true :=
    fun y => (network_reach_exact _ _ _).mpr (reach_append reverse ((network_reach_exact _ _ _).mp y))
  have jq : networkReach (componentLinks s) j k = true → networkReach (componentLinks s) i k = true :=
    fun y => (network_reach_exact _ _ _).mpr (reach_append path ((network_reach_exact _ _ _).mp y))
  cases x : networkReach (componentLinks s) i k <;> cases y : networkReach (componentLinks s) j k <;>
    simp_all

private theorem atomic_head_crosses_component {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ componentLinks s) i j) (h : Head)
    (origin : demandHead (a .demand i) h) : demandHead (a .demand j) h := by
  induction path with
  | reflexive _ => exact origin
  | step joined _ next =>
    apply next
    rcases undirected_iff.mp joined with forward | backward
    · obtain ⟨link,live,both⟩ := live_link_iff.mp forward
      have leftActive := Bool.and_eq_true_iff.mp live
      have rightActive := Bool.and_eq_true_iff.mp both
      obtain ⟨g,asked⟩ := asked_demand_nontrivial model rightActive.2
      have earlier := model.coherent _ CastTable.empty 0 _ (model.edges _ _ link 0 _ asked)
      have same := live_demand_unique model leftActive.1 origin earlier
      exact same.symm ▸ asked
    · obtain ⟨link,_,_⟩ := live_link_iff.mp backward
      exact model.coherent _ CastTable.empty 0 _ (model.edges _ _ link 0 _ origin)

private def mentionedHeads {n : Nat} (s : AtomicNetwork n) : List Head :=
  (List.finRange n).flatMap fun i => (s.upper i).flatMap AtomUnionOrder.AtomTree.heads

private theorem chosen_head_is_written {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i : Fin n} (here : participates s i = true)
    (h : Head) (supported : demandHead (a .demand i) h) : h ∈ mentionedHeads s := by
  obtain ⟨retrieved,reachesNeed⟩ := Bool.and_eq_true_iff.mp here
  obtain ⟨j,path,tree,present⟩ := (toward_upper_exact s i).mp reachesNeed
  have forward : fromLower s j = true := by
    obtain ⟨u,walk,source⟩ := (from_lower_exact s i).mp retrieved
    exact (from_lower_exact s j).mpr ⟨u,reach_append walk path,source⟩
  have asked := (toward_upper_exact s j).mpr ⟨j,.reflexive j,tree,present⟩
  obtain ⟨k,there⟩ := asked_demand_nontrivial model asked
  have same := live_demand_unique model retrieved supported (along_demand_head model path k there)
  subst k
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr
    ⟨tree,present,seen_head_meets_upper model forward h there tree present⟩⟩

private def atVertex {n : Nat} (s : AtomicNetwork n) (i : Fin n) (head : Head) : Bool :=
  (s.lower i).all (fun p => GroundCheck.accepts p (headType .demand head)) &&
    (s.upper i).all (fun t => AtomDomain.includes t.heads head)

private theorem at_vertex_exact {n : Nat} (s : AtomicNetwork n) (i : Fin n) (h : Head) :
    atVertex s i h = true ↔
      (∀ p ∈ s.lower i, Accepts CastTable.empty p (headType .demand h)) ∧
      (∀ t ∈ s.upper i, h ∈ t.heads) := by
  simp only [atVertex,Bool.and_eq_true,List.all_eq_true,GroundCheck.accepts_iff,AtomDomain.includes_iff]

private def componentAllows {n : Nat} (s : AtomicNetwork n) (i : Fin n) (h : Head) : Bool :=
  (List.finRange n).all fun j => !networkReach (componentLinks s) i j || atVertex s j h

private theorem component_allows_exact {n : Nat} (s : AtomicNetwork n) (i : Fin n) (h : Head) :
    componentAllows s i h = true ↔ ∀ j,
      DirectReaches (fun x y => (x,y) ∈ componentLinks s) i j → atVertex s j h = true := by
  simp only [componentAllows,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true]
  constructor
  · intro got j path
    have reached := (network_reach_exact _ _ _).mpr path
    simpa [reached] using got j
  · intro fits j
    cases reached : networkReach (componentLinks s) i j
    · exact .inl rfl
    · exact .inr (fits j ((network_reach_exact _ _ _).mp reached))

private theorem model_head_allowed {n : Nat} {s : AtomicNetwork n} {a : Assignment n}
    (model : AtomicSolution s a) {i : Fin n} (start : participates s i = true)
    (h : Head) (support : demandHead (a .demand i) h) : componentAllows s i h = true := by
  apply (component_allows_exact s i h).mpr
  intro j reach
  have atEnd {v w : Fin n} (path : DirectReaches (fun x y => (x,y) ∈ componentLinks s) v w)
      (initial : participates s v = true) : participates s w = true := by
    induction path with
    | reflexive _ => exact initial
    | step edge _ ih =>
      apply ih
      rcases undirected_iff.mp edge with forward | backward
      · exact (live_link_iff.mp forward).2.2
      · exact (live_link_iff.mp backward).2.1
  have live := (Bool.and_eq_true_iff.mp (atEnd reach start)).1
  have demanded := atomic_head_crosses_component model reach h support
  apply (at_vertex_exact s j h).mpr
  refine ⟨?_,fun t bound => seen_head_meets_upper model live h demanded t bound⟩
  intro p inList
  exact (atomic_acceptance_iff _ 0 _ _).mpr (model.lower j p inList 0 _ demanded)

#print axioms same_component_reach
#print axioms model_head_allowed


private def selectedHead {n : Nat} (s : AtomicNetwork n) (i : Fin n) : Option Head :=
  (mentionedHeads s).find? (componentAllows s i)

private theorem selected_head_agrees {n : Nat} (s : AtomicNetwork n) {i j : Fin n}
    (walk : DirectReaches (fun x y => (x,y) ∈ componentLinks s) i j) :
    selectedHead s i = selectedHead s j := by
  have eq : componentAllows s i = componentAllows s j := by
    funext h
    unfold componentAllows
    have pred : (fun k => !networkReach (componentLinks s) i k || atVertex s k h) =
        (fun k => !networkReach (componentLinks s) j k || atVertex s k h) := by
      funext k
      rw [same_component_reach walk k]
    rw [pred]
  unfold selectedHead
  rw [eq]

private theorem candidate_at_self {n : Nat} (s : AtomicNetwork n) {i : Fin n} {h : Head}
    (read : selectedHead s i = some h) :
    (∀ p ∈ s.lower i, Accepts CastTable.empty p (headType .demand h)) ∧
      (∀ t ∈ s.upper i, h ∈ t.heads) := by
  have test : componentAllows s i h = true := List.find?_some read
  exact (at_vertex_exact s i h).mp ((component_allows_exact s i h).mp test i (.reflexive i))

def checkAtomicNetwork {n : Nat} (s : AtomicNetwork n) : Bool :=
  (List.finRange n).all fun i => !participates s i || (selectedHead s i).isSome

/-- At unforced vertices choose bottom. At live vertices without a
backward-propagated atomic obligation choose Any. Else use exactly the
head chosen for that linked component, in both signed views. -/
def solveAtomicNetwork {n : Nat} (s : AtomicNetwork n) : Assignment n :=
  fun p i => if fromLower s i then
    if towardUpper s i then ((selectedHead s i).map (headType p)).getD .any else .any
  else .never

private theorem positive_has_head {n : Nat} (s : AtomicNetwork n)
    (okay : checkAtomicNetwork s = true) (i : Fin n)
    (live : fromLower s i = true) (asked : towardUpper s i = true) :
    ∃ h, selectedHead s i = some h := by
  have proof := List.all_eq_true.mp okay i (List.mem_finRange i)
  cases slot : selectedHead s i with
  | none => simp [participates,live,asked,slot] at proof
  | some h => exact ⟨h,rfl⟩

private theorem head_polar_exact (h : Head) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (headType .producer h) q ↔ Probe.holdsAt c k (headType .demand h) q := by
  cases h <;> cases k <;> cases q <;> rfl

private theorem solver_shape_atomic {n : Nat} (s : AtomicNetwork n) (i : Fin n)
    (live : fromLower s i = true) (asked : towardUpper s i = true) {h : Head}
    (pick : selectedHead s i = some h) (p : Polarity) :
    solveAtomicNetwork s p i = headType p h := by simp [solveAtomicNetwork,live,asked,pick]

/-- Soundness of the constructive choice, independent of a prior model.
Failure means the head intersection on one forced component is empty. -/
theorem solve_atomic_network_sound {n : Nat} (s : AtomicNetwork n)
    (check : checkAtomicNetwork s = true) : AtomicSolution s (solveAtomicNetwork s) := by
  constructor
  · intro i c k q obs
    cases live : fromLower s i
    · simp only [solveAtomicNetwork,live,Bool.false_eq_true,ite_false] at obs ⊢
      exact FunctionOrder.neverProbe _ _ _
    cases asked : towardUpper s i
    · simp only [solveAtomicNetwork,live,ite_true,asked,Bool.false_eq_true,ite_false] at obs ⊢
      cases k <;> cases q <;> exact obs
    · obtain ⟨h,chosen⟩ := positive_has_head s check i live asked
      rw [solver_shape_atomic s i live asked chosen .producer] at obs
      rw [solver_shape_atomic s i live asked chosen .demand]
      exact (head_polar_exact h c k q).mp obs
  · intro i p member
    cases live : fromLower s i
    · have bottom : producerHeads p = some [] := by
        cases marked : liveProducer p with
        | false =>
          by_cases neq : producerHeads p = some []
          · exact neq
          · rw [(live_producer_iff p).mpr neq] at marked
            cases marked
        | true =>
          have now := (from_lower_exact s i).mpr ⟨i,.reflexive i,p,member,(live_producer_iff p).mp marked⟩
          rw [live] at now
          cases now
      exact empty_head_list_accepts _ bottom _ _
    cases asked : towardUpper s i
    · simpa [solveAtomicNetwork,live,asked] using FunctionOrder.acceptsAny CastTable.empty p
    · obtain ⟨h,chosen⟩ := positive_has_head s check i live asked
      simpa [solver_shape_atomic s i live asked chosen .demand] using (candidate_at_self s chosen).1 p member
  · intro i t upper
    cases live : fromLower s i
    · simpa [solveAtomicNetwork,live] using Order.never_is_bottom t.ty
    · have asked := (toward_upper_exact s i).mpr ⟨i,.reflexive i,t,upper⟩
      obtain ⟨h,chosen⟩ := positive_has_head s check i live asked
      have inHeads := (candidate_at_self s chosen).2 t upper
      rw [solver_shape_atomic s i live asked chosen .producer]
      cases h <;> exact AtomUnionOrder.atom_member_subtype t _ inHeads
  · intro i j link
    cases live : fromLower s i
    · rw [show solveAtomicNetwork s .producer i = .never by simp [solveAtomicNetwork,live]]
      exact Order.never_accepts_all_demands _ _
    · have nextLive := lower_flows_forward s link live
      cases asked : towardUpper s j
      · rw [show solveAtomicNetwork s .demand j = .any by simp [solveAtomicNetwork,nextLive,asked]]
        exact FunctionOrder.acceptsAny _ _
      · have earlierAsked := upper_flows_backward s link asked
        obtain ⟨h,chosen⟩ := positive_has_head s check i live earlierAsked
        have kept : (i,j) ∈ liveLinks s :=
          live_link_iff.mpr ⟨link,Bool.and_eq_true_iff.mpr ⟨live,earlierAsked⟩,
            Bool.and_eq_true_iff.mpr ⟨nextLive,asked⟩⟩
        have joined : (i,j) ∈ componentLinks s := undirected_iff.mpr (.inl kept)
        have later : selectedHead s j = some h :=
          (selected_head_agrees s (.step joined (.reflexive j))).symm.trans chosen
        rw [solver_shape_atomic s i live earlierAsked chosen .producer,
          solver_shape_atomic s j nextLive asked later .demand]
        exact (least_atomic h).1

theorem check_atomic_network_exact {n : Nat} (s : AtomicNetwork n) :
    checkAtomicNetwork s = true ↔ ∃ a : Assignment n, AtomicSolution s a := by
  constructor
  · intro check
    exact ⟨solveAtomicNetwork s,solve_atomic_network_sound s check⟩
  · rintro ⟨a,model⟩
    apply List.all_eq_true.mpr
    intro i _
    cases active : participates s i with
    | false => simp
    | true =>
      obtain ⟨h,seen⟩ := asked_demand_nontrivial model (Bool.and_eq_true_iff.mp active).2
      have written := chosen_head_is_written model active h seen
      have good := model_head_allowed model active h seen
      cases pick : selectedHead s i with
      | none =>
        exact False.elim ((List.find?_eq_none.mp pick h written) good)
      | some _ => simp

#print axioms checkAtomicNetwork
#print axioms solveAtomicNetwork
#print axioms solve_atomic_network_sound
#print axioms check_atomic_network_exact


/-- Embed the direct atom-upper graph back into the common constraint
language. The result body is not replaced by the constructed model. -/
def atomicPacket {n : Nat} (scene : AtomicNetwork n) (body : Ty (Fin n) .producer) : Scheme :=
  ⟨n, (List.finRange n).flatMap (fun i =>
        (scene.lower i).map (fun p => .accepts (MonomorphicCtor.liftClosed p) (.param i)) ++
        (scene.upper i).map (fun t => .subtype (.param i) (MonomorphicCtor.liftClosed t.ty))) ++
      scene.link.map (fun (i,j) => .accepts (.param i) (.param j)),body⟩

theorem atomic_packet_model_exact {n : Nat} (scene : AtomicNetwork n)
    (body : Ty (Fin n) .producer) (a : Assignment n) :
    Model (facts (atomicPacket scene body)) a ↔ AtomicSolution scene a := by
  have read := model_exact (atomicPacket scene body) a
  constructor
  · intro source
    obtain ⟨coherent,rows⟩ := read.mp source
    constructor
    · exact coherent
    · intro i p used
      have fixed := rows (.accepts (MonomorphicCtor.liftClosed p) (.param i)) (by
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_left _
          (List.mem_map.mpr ⟨p,used,rfl⟩)⟩)
      change Accepts CastTable.empty ((MonomorphicCtor.liftClosed p).subst a) (a .demand i) at fixed
      rw [MonomorphicCtor.subst_lift_closed] at fixed
      exact fixed
    · intro i t used
      have fixed := rows (.subtype (.param i) (MonomorphicCtor.liftClosed t.ty)) (by
        apply List.mem_append_left
        exact List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_append_right _
          (List.mem_map.mpr ⟨t,used,rfl⟩)⟩)
      change Subtype (a .producer i) ((MonomorphicCtor.liftClosed t.ty).subst a) at fixed
      rw [MonomorphicCtor.subst_lift_closed] at fixed
      exact fixed
    · intro i j used
      exact rows (.accepts (.param i) (.param j))
        (List.mem_append_right _ (List.mem_map.mpr ⟨(i,j),used,rfl⟩))
  · intro model
    apply read.mpr
    refine ⟨model.coherent,?_⟩
    intro r used
    rcases List.mem_append.mp used with premises | links
    · obtain ⟨i,_,constraints⟩ := List.mem_flatMap.mp premises
      rcases List.mem_append.mp constraints with lowers | uppers
      · obtain ⟨p,member,rfl⟩ := List.mem_map.mp lowers
        change Accepts CastTable.empty ((MonomorphicCtor.liftClosed p).subst a) (a .demand i)
        rw [MonomorphicCtor.subst_lift_closed]
        exact model.lower i p member
      · obtain ⟨t,member,rfl⟩ := List.mem_map.mp uppers
        change Subtype (a .producer i) ((MonomorphicCtor.liftClosed t.ty).subst a)
        rw [MonomorphicCtor.subst_lift_closed]
        exact model.upper i t member
    · obtain ⟨⟨i,j⟩,member,rfl⟩ := List.mem_map.mp links
      exact model.edges i j member

theorem check_atomic_packet_exact {n : Nat} (scene : AtomicNetwork n) (body : Ty (Fin n) .producer) :
    checkAtomicNetwork scene = true ↔ ∃ t, (atomicPacket scene body).Instance t := by
  constructor
  · intro check
    have model := (atomic_packet_model_exact scene body _).mpr (solve_atomic_network_sound scene check)
    exact ⟨_,(instance_exact _ _).mpr ⟨solveAtomicNetwork scene,model,rfl⟩⟩
  · rintro ⟨_,instanceFound⟩
    obtain ⟨a,model,_⟩ := (instance_exact _ _).mp instanceFound
    exact (check_atomic_network_exact scene).mpr ⟨a,(atomic_packet_model_exact scene body a).mp model⟩

/-- Even for the two-head union, no demand provides the claimed least
all-cast cover. The component solver chooses an origin only after
intersecting constraints, not a least demand for each upper in isolation. -/
theorem mixed_atomic_upper_has_no_least_demand :
    ¬ ∃ d : Demand, ObsCoherent d (.union .int .bool) ∧
      ∀ e : Demand, ObsCoherent e (.union .int .bool) → DemandContainment.Includes d e := by
  rintro ⟨d,covers,small⟩
  have obsInt : ObsCoherent .int (.union .int .bool) := by
    intro c k q found
    have left := (DemandContainment.union_probe c k q _ _).mp found |>.1
    cases k <;> cases q <;> exact left
  have obsBool : ObsCoherent .bool (.union .int .bool) := by
    intro c k q found
    have right := (DemandContainment.union_probe c k q _ _).mp found |>.2
    cases k <;> cases q <;> exact right
  have mixedSeen : Probe.holdsAt onlyIntToBool 0 (.union .int .bool : MonoTy) .bool :=
    (DemandContainment.union_probe _ _ _ _ _).mpr
      ⟨Or.inr ⟨rfl,rfl⟩,Or.inl rfl⟩
  obtain ⟨h,inside,_⟩ := (demand_atomic_basis onlyIntToBool 0 d .bool).mp
    (covers onlyIntToBool 0 .bool mixedSeen)
  have asInt := small .int obsInt CastTable.empty 0 _ inside
  have asBool := small .bool obsBool CastTable.empty 0 _ inside
  have x := ((atom_probe_exact CastTable.empty 0 .demand .int h).mp asInt).resolve_right id
  have y := ((atom_probe_exact CastTable.empty 0 .demand .bool h).mp asBool).resolve_right id
  cases x.trans y.symm

#print axioms check_atomic_packet_exact
#print axioms mixed_atomic_upper_has_no_least_demand


/-- A closed structural requirement. Its nested field values and call
arguments/results can be arbitrary finite pure types. -/
inductive ClosedStructure where
  | record (r : RecordTy Empty .demand)
  | function (a : MonoTy) (r : Demand)

def ClosedStructure.ty : ClosedStructure → Demand
  | .record r => .record r
  | .function a r => .arrow a r

private def rootStructureProbe (isFunction : Bool) : Probe :=
  if isFunction then .call .never .trivial else .records

private theorem structure_has_root (s : ClosedStructure) :
    ∃ kind, Probe.holdsAt CastTable.empty 0 s.ty (rootStructureProbe kind) := by
  cases s with
  | record r => exact ⟨false,True.intro⟩
  | function a r =>
    refine ⟨true,?_⟩
    change True ∧ Probe.holdsAt CastTable.empty 0 r .trivial
    exact ⟨True.intro,CastExtension.triv CastTable.empty 0 r⟩

private theorem atom_and_structure_is_bottom (p : MonoTy) (basis : List Head)
    (known : producerHeads p = some basis) (root : Bool)
    (hasShape : Probe.holdsAt CastTable.empty 0 p (rootStructureProbe root)) : basis = [] := by
  cases p with
  | param i => exact nomatch i
  | never => exact (Option.some.inj known).symm
  | union l r =>
    cases lv : producerHeads l <;> cases rv : producerHeads r <;>
      simp [producerHeads,lv,rv] at known
    subst basis
    have both := (DemandContainment.union_probe _ _ _ _ _).mp hasShape
    rw [atom_and_structure_is_bottom l _ lv root both.1,
      atom_and_structure_is_bottom r _ rv root both.2]
    rfl
  | int | bool | unit | nominal =>
    cases root <;> cases hasShape
  | _ => cases known
termination_by sizeOf p

structure MixedDirectNetwork (n : Nat) where
  atoms : AtomicNetwork n
  structural : Fin n → List ClosedStructure

structure MixedDirectSolution {n : Nat} (s : MixedDirectNetwork n) (a : Assignment n) : Prop where
  atomic : AtomicSolution s.atoms a
  hard : ∀ i d, d ∈ s.structural i → Accepts CastTable.empty (a .producer i) d.ty

private def hardStructure {n : Nat} (s : MixedDirectNetwork n) (i : Fin n) : List Demand :=
  (s.structural i).map ClosedStructure.ty

private def towardStructure {n : Nat} (s : MixedDirectNetwork n) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => networkReach s.atoms.link i j && !(s.structural j).isEmpty

private theorem toward_structure_exact {n : Nat} (s : MixedDirectNetwork n) (i : Fin n) :
    towardStructure s i = true ↔ ∃ j, DirectReaches (fun x y => (x,y) ∈ s.atoms.link) i j ∧
      ∃ d, d ∈ s.structural j := by
  simp only [towardStructure,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,network_reach_exact]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  cases s.structural j <;> simp

private def chosenStructuralNeeds {n : Nat} (s : MixedDirectNetwork n) (i : Fin n) : Demand :=
  together (directNeeds s.atoms.link (hardStructure s) i)

private def structuralSolution {n : Nat} (s : MixedDirectNetwork n) : Assignment n :=
  fun p i => match p with
  | .producer => canonicalLeast (chosenStructuralNeeds s i)
  | .demand => mirrorLeast (chosenStructuralNeeds s i)

private theorem structural_solution_sound {n : Nat} (s : MixedDirectNetwork n)
    (checked : directCheck s.atoms.link s.atoms.lower (hardStructure s) = true) :
    Intro.Compatible (structuralSolution s) ∧
      (∀ i p, p ∈ s.atoms.lower i → Accepts CastTable.empty p (structuralSolution s .demand i)) ∧
      (∀ i d, d ∈ s.structural i → Accepts CastTable.empty (structuralSolution s .producer i) d.ty) ∧
      (∀ i j, (i,j) ∈ s.atoms.link → Accepts CastTable.empty
        (structuralSolution s .producer i) (structuralSolution s .demand j)) := by
  refine ⟨?_,?_,?_,?_⟩
  · intro i c k q has
    exact (least_has_exact_mirror (chosenStructuralNeeds s i) c k q).mp has
  · intro i p used
    have needs := List.all_eq_true.mp checked i (List.mem_finRange i)
    exact (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp needs p used)
  · intro i d member
    have here : d.ty ∈ hardStructure s i := List.mem_map.mpr ⟨d,member,rfl⟩
    have reached := (direct_needs_exact s.atoms.link (hardStructure s) i _).mpr ⟨i,.reflexive i,here⟩
    exact fun k q must => (canonical_least (chosenStructuralNeeds s i)).1 k q
      (together_observes reached must)
  · intro i j edge
    have larger : Accepts CastTable.empty (structuralSolution s .producer i) (chosenStructuralNeeds s j) := by
      apply together_accepts
      intro d required k q must
      obtain ⟨v,path,written⟩ := (direct_needs_exact s.atoms.link (hardStructure s) j d).mp required
      have earlier := (direct_needs_exact s.atoms.link (hardStructure s) i d).mpr ⟨v,.step edge path,written⟩
      exact (canonical_least (chosenStructuralNeeds s i)).1 k q (together_observes earlier must)
    exact fun k q seen => (canonical_least (chosenStructuralNeeds s j)).2 _ larger CastTable.empty k q
      ((least_has_exact_mirror _ _ _ _).mpr seen)

private theorem no_structural_requirements {n : Nat} (s : MixedDirectNetwork n) (i : Fin n)
    (notNeeded : towardStructure s i = false) (p : Polarity) :
    structuralSolution s p i = .any := by
  have empty : directNeeds s.atoms.link (hardStructure s) i = [] := by
    cases result : directNeeds s.atoms.link (hardStructure s) i with
    | nil => rfl
    | cons hd tl =>
      have yes : hd ∈ directNeeds s.atoms.link (hardStructure s) i := result ▸ List.mem_cons_self
      obtain ⟨j,path,mem⟩ := (direct_needs_exact _ _ _ _).mp yes
      obtain ⟨d,present,_⟩ := List.mem_map.mp mem
      have contradiction := (toward_structure_exact s i).mpr ⟨j,path,d,present⟩
      rw [notNeeded] at contradiction
      cases contradiction
  cases p <;> simp [structuralSolution,chosenStructuralNeeds,empty,together] <;> rfl

#print axioms structural_solution_sound


private theorem structural_flows_backward {n : Nat} (s : MixedDirectNetwork n) {i j : Fin n}
    (link : (i,j) ∈ s.atoms.link) (needed : towardStructure s j = true) : towardStructure s i = true := by
  obtain ⟨v,path,need⟩ := (toward_structure_exact s j).mp needed
  exact (toward_structure_exact s i).mpr ⟨v,.step link path,need⟩

private def structurallySeparated {n : Nat} (s : MixedDirectNetwork n) : Bool :=
  (List.finRange n).all fun i => !(fromLower s.atoms i && towardUpper s.atoms i && towardStructure s i)

private theorem atomic_live_has_no_structure {n : Nat} (s : MixedDirectNetwork n)
    (separate : structurallySeparated s = true) (i : Fin n)
    (live : fromLower s.atoms i = true) (atoms : towardUpper s.atoms i = true) :
    towardStructure s i = false := by
  have one := List.all_eq_true.mp separate i (List.mem_finRange i)
  cases q : towardStructure s i
  · rfl
  · simp [live,atoms,q] at one

/-- Since the same written lower producers feed both projections, two
positive independent checks already rule out a live mixed root. -/
theorem mixed_checks_force_separation {n : Nat} (s : MixedDirectNetwork n)
    (atomPass : checkAtomicNetwork s.atoms = true)
    (structPass : directCheck s.atoms.link s.atoms.lower (hardStructure s) = true) :
    structurallySeparated s = true := by
  have a := solve_atomic_network_sound s.atoms atomPass
  obtain ⟨consistent,below,structural,links⟩ := structural_solution_sound s structPass
  apply List.all_eq_true.mpr
  intro i _
  cases attended : fromLower s.atoms i <;> cases rootAtom : towardUpper s.atoms i <;>
    cases rootStruct : towardStructure s i <;> simp
  obtain ⟨source,fromSource,p,lowerAt,notBottom⟩ := (from_lower_exact s.atoms i).mp attended
  obtain ⟨atomTarget,atomPath,t,atomicAt⟩ := (toward_upper_exact s.atoms i).mp rootAtom
  have sourceAsked := (toward_upper_exact s.atoms source).mpr
    ⟨atomTarget,reach_append fromSource atomPath,t,atomicAt⟩
  obtain ⟨h,expected⟩ := asked_demand_nontrivial a sourceAsked
  have sourceAtom := a.lower source p lowerAt 0 _ expected
  obtain ⟨basis,read,_⟩ := (producer_heads_exact CastTable.empty 0 p h).mp sourceAtom
  obtain ⟨shapeTarget,shapePath,d,shapeAt⟩ := (toward_structure_exact s i).mp rootStruct
  obtain ⟨kind,need⟩ := structure_has_root d
  have carry {u v : Fin n} (path : DirectReaches (fun x y => (x,y) ∈ s.atoms.link) u v)
      (passed : Probe.holdsAt CastTable.empty 0 (structuralSolution s .producer v) (rootStructureProbe kind)) :
      Probe.holdsAt CastTable.empty 0 (structuralSolution s .producer u) (rootStructureProbe kind) := by
    induction path with
    | reflexive _ => exact passed
    | step edge _ ih =>
      exact links _ _ edge 0 _ (consistent _ CastTable.empty 0 _ (ih passed))
  have onSource := carry (reach_append fromSource shapePath) (structural shapeTarget d shapeAt 0 _ need)
  have actualRoot := below source p lowerAt 0 _ (consistent source CastTable.empty 0 _ onSource)
  have empty := atom_and_structure_is_bottom p basis read kind actualRoot
  exact notBottom (empty ▸ read)

def checkMixedDirect {n : Nat} (s : MixedDirectNetwork n) : Bool :=
  checkAtomicNetwork s.atoms && directCheck s.atoms.link s.atoms.lower (hardStructure s)

def solveMixedDirect {n : Nat} (s : MixedDirectNetwork n) : Assignment n :=
  fun p i => if !fromLower s.atoms i || towardUpper s.atoms i then solveAtomicNetwork s.atoms p i
    else structuralSolution s p i

theorem solve_mixed_direct_sound {n : Nat} (s : MixedDirectNetwork n)
    (checks : checkMixedDirect s = true) : MixedDirectSolution s (solveMixedDirect s) := by
  obtain ⟨atomicOK,structuralOK⟩ := Bool.and_eq_true_iff.mp checks
  have apart := mixed_checks_force_separation s atomicOK structuralOK
  have A := solve_atomic_network_sound s.atoms atomicOK
  obtain ⟨cohere,lowers,hard,edges⟩ := structural_solution_sound s structuralOK
  constructor
  · constructor
    · intro i c k q
      unfold solveMixedDirect
      split
      · exact A.coherent i c k q
      · exact cohere i c k q
    · intro i p included
      unfold solveMixedDirect
      split
      · exact A.lower i p included
      · exact lowers i p included
    · intro i t included
      have appears := (toward_upper_exact s.atoms i).mpr ⟨i,.reflexive i,t,included⟩
      simpa [solveMixedDirect,appears] using A.upper i t included
    · intro i j link
      cases live : fromLower s.atoms i
      · have bottom : solveMixedDirect s .producer i = .never := by
          simp [solveMixedDirect,solveAtomicNetwork,live]
        rw [bottom]
        exact Order.never_accepts_all_demands _ _
      · have liveJ := lower_flows_forward s.atoms link live
        cases right : towardUpper s.atoms j
        · cases left : towardUpper s.atoms i
          · simpa [solveMixedDirect,live,liveJ,left,right] using edges i j link
          · have atI := atomic_live_has_no_structure s apart i live left
            have atJ : towardStructure s j = false := by
              cases test : towardStructure s j
              · rfl
              · have arrived := structural_flows_backward s link test
                rw [atI] at arrived
                cases arrived
            have anyAtJ : solveMixedDirect s .demand j = .any := by
              simp [solveMixedDirect,liveJ,right,no_structural_requirements s j atJ]
            rw [anyAtJ]
            exact FunctionOrder.acceptsAny _ _
        · have left := upper_flows_backward s.atoms link right
          simpa [solveMixedDirect,left,right] using A.edges i j link
  · intro i d occurred
    cases live : fromLower s.atoms i
    · simpa [solveMixedDirect,solveAtomicNetwork,live] using Order.never_accepts_all_demands CastTable.empty d.ty
    · have demanded := (toward_structure_exact s i).mpr ⟨i,.reflexive i,d,occurred⟩
      cases atom : towardUpper s.atoms i
      · simpa [solveMixedDirect,live,atom] using hard i d occurred
      · have refused := atomic_live_has_no_structure s apart i live atom
        rw [demanded] at refused
        cases refused

theorem check_mixed_direct_exact {n : Nat} (s : MixedDirectNetwork n) :
    checkMixedDirect s = true ↔ ∃ a : Assignment n, MixedDirectSolution s a := by
  constructor
  · intro check
    exact ⟨solveMixedDirect s,solve_mixed_direct_sound s check⟩
  · rintro ⟨a,model⟩
    have atom := (check_atomic_network_exact s.atoms).mpr ⟨a,model.atomic⟩
    have hard : ∀ i d, d ∈ hardStructure s i → Accepts CastTable.empty (a .producer i) d := by
      intro i d inList
      obtain ⟨closed,member,rfl⟩ := List.mem_map.mp inList
      exact model.hard i closed member
    have structures := (direct_check_exact s.atoms.link s.atoms.lower (hardStructure s)).mpr
      ⟨a,model.atomic.coherent,model.atomic.lower,hard,model.atomic.edges⟩
    exact Bool.and_eq_true_iff.mpr ⟨atom,structures⟩

#print axioms mixed_checks_force_separation
#print axioms checkMixedDirect
#print axioms solveMixedDirect
#print axioms solve_mixed_direct_sound
#print axioms check_mixed_direct_exact


private abbrev DemandPieces := List AtomUnionOrder.AtomTree × List ClosedStructure

private def appendPieces (x y : DemandPieces) : DemandPieces := (x.1++y.1,x.2++y.2)

private def splitClosedNeed : Demand → DemandPieces
  | .param i => nomatch i
  | .any => ([],[])
  | .never => ([.bottom],[])
  | .int => ([.atom .int],[])
  | .bool => ([.atom .bool],[])
  | .unit => ([.atom .unit],[])
  | .nominal i => ([.atom (.nominal i)],[])
  | .record r => ([],[.record r])
  | .arrow a r => ([],[.function a r])
  | .inter l r => appendPieces (splitClosedNeed l) (splitClosedNeed r)
termination_by d => sizeOf d

private def acceptsPieces (source : MonoTy) (need : DemandPieces) : Prop :=
  (∀ a ∈ need.1, Subtype source a.ty) ∧ (∀ d ∈ need.2, Accepts CastTable.empty source d.ty)

private theorem accepts_append_pieces (source : MonoTy) (x y : DemandPieces) :
    acceptsPieces source (appendPieces x y) ↔ acceptsPieces source x ∧ acceptsPieces source y := by
  simp only [acceptsPieces,appendPieces,List.mem_append,or_imp,forall_and]
  exact ⟨fun ⟨⟨xa,ya⟩,⟨xs,ys⟩⟩ => ⟨⟨xa,xs⟩,⟨ya,ys⟩⟩,
    fun ⟨⟨xa,xs⟩,⟨ya,ys⟩⟩ => ⟨⟨xa,ya⟩,⟨xs,ys⟩⟩⟩

private theorem split_closed_need_exact (source : MonoTy) (d : Demand) :
    Accepts CastTable.empty source d ↔ acceptsPieces source (splitClosedNeed d) := by
  cases d with
  | param i => exact nomatch i
  | any => simp [splitClosedNeed,acceptsPieces,FunctionOrder.acceptsAny]
  | never =>
    simp only [splitClosedNeed,acceptsPieces,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact (subtype_to_rigid_iff source .never).symm
  | int =>
    simp only [splitClosedNeed,acceptsPieces,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact (subtype_to_rigid_iff source .int).symm
  | bool =>
    simp only [splitClosedNeed,acceptsPieces,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact (subtype_to_rigid_iff source .bool).symm
  | unit =>
    simp only [splitClosedNeed,acceptsPieces,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact (subtype_to_rigid_iff source .unit).symm
  | nominal i =>
    simp only [splitClosedNeed,acceptsPieces,List.mem_singleton,forall_eq,List.not_mem_nil,false_implies,
      implies_true,and_true]
    exact (subtype_to_rigid_iff source (.nominal i)).symm
  | record r => simp [splitClosedNeed,acceptsPieces,ClosedStructure.ty]
  | arrow a r => simp [splitClosedNeed,acceptsPieces,ClosedStructure.ty]
  | inter l r =>
    rw [Order.accepts_inter_iff,splitClosedNeed,accepts_append_pieces,split_closed_need_exact source l,
      split_closed_need_exact source r]
termination_by sizeOf d

structure ClosedDirectNetwork (n : Nat) where
  atomPart : AtomicNetwork n
  hard : Fin n → List Demand

structure ClosedDirectSolution {n : Nat} (s : ClosedDirectNetwork n) (a : Assignment n) : Prop where
  atoms : AtomicSolution s.atomPart a
  hard : ∀ i d, d ∈ s.hard i → Accepts CastTable.empty (a .producer i) d

private def expandedDirect {n : Nat} (s : ClosedDirectNetwork n) : MixedDirectNetwork n :=
  ⟨{ s.atomPart with upper := fun i => s.atomPart.upper i ++ (s.hard i).flatMap (fun d => (splitClosedNeed d).1) },
    fun i => (s.hard i).flatMap (fun d => (splitClosedNeed d).2)⟩

private theorem expansion_models {n : Nat} (s : ClosedDirectNetwork n) (a : Assignment n) :
    MixedDirectSolution (expandedDirect s) a ↔ ClosedDirectSolution s a := by
  constructor
  · intro checked
    refine ⟨⟨checked.atomic.coherent,checked.atomic.lower,?_,checked.atomic.edges⟩,?_⟩
    · intro i t originally
      exact checked.atomic.upper i t (List.mem_append_left _ originally)
    · intro i d used
      apply (split_closed_need_exact _ d).mpr
      constructor
      · intro tree supplied
        exact checked.atomic.upper i tree (List.mem_append_right _
          (List.mem_flatMap.mpr ⟨d,used,supplied⟩))
      · intro need supplied
        exact checked.hard i need (List.mem_flatMap.mpr ⟨d,used,supplied⟩)
  · intro model
    refine ⟨⟨model.atoms.coherent,model.atoms.lower,?_,model.atoms.edges⟩,?_⟩
    · intro i tree supplied
      rcases List.mem_append.mp supplied with old | fresh
      · exact model.atoms.upper i tree old
      · obtain ⟨d,used,need⟩ := List.mem_flatMap.mp fresh
        exact ((split_closed_need_exact _ d).mp (model.hard i d used)).1 tree need
    · intro i demand comes
      obtain ⟨d,used,need⟩ := List.mem_flatMap.mp comes
      exact ((split_closed_need_exact _ d).mp (model.hard i d used)).2 demand need

/-- Exact finite solver for direct acceptance, arbitrary closed demands,
arbitrary closed lower producers, and all-cast atomic-union uppers. -/
def checkClosedDirect {n : Nat} (s : ClosedDirectNetwork n) : Bool :=
  checkMixedDirect (expandedDirect s)

def solveClosedDirect {n : Nat} (s : ClosedDirectNetwork n) : Assignment n :=
  solveMixedDirect (expandedDirect s)

theorem solve_closed_direct_sound {n : Nat} (s : ClosedDirectNetwork n)
    (checks : checkClosedDirect s = true) : ClosedDirectSolution s (solveClosedDirect s) :=
  (expansion_models s _).mp (solve_mixed_direct_sound _ checks)

theorem check_closed_direct_exact {n : Nat} (s : ClosedDirectNetwork n) :
    checkClosedDirect s = true ↔ ∃ a : Assignment n, ClosedDirectSolution s a := by
  constructor
  · intro check
    exact ⟨solveClosedDirect s,solve_closed_direct_sound s check⟩
  · rintro ⟨a,model⟩
    exact (check_mixed_direct_exact (expandedDirect s)).mpr ⟨a,(expansion_models s a).mpr model⟩

#print axioms checkClosedDirect
#print axioms solveClosedDirect
#print axioms solve_closed_direct_sound
#print axioms check_closed_direct_exact


/-- Two kinds of arcs, preserved as different semantic obligations.
The hard requirements are arbitrary *closed* demands. -/
structure SubtypeNetwork (n : Nat) where
  accepting : List (Fin n × Fin n)
  subtyping : List (Fin n × Fin n)
  lower : Fin n → List MonoTy
  hard : Fin n → List Demand

structure SubtypeNetworkSolution {n : Nat} (s : SubtypeNetwork n) (a : Assignment n) : Prop where
  coherence : Intro.Compatible a
  lower : ∀ i p, p ∈ s.lower i → Accepts CastTable.empty p (a .demand i)
  hard : ∀ i d, d ∈ s.hard i → Accepts CastTable.empty (a .producer i) d
  accepting : ∀ i j, (i,j) ∈ s.accepting → Accepts CastTable.empty (a .producer i) (a .demand j)
  subtyping : ∀ i j, (i,j) ∈ s.subtyping → Subtype (a .producer i) (a .producer j)

private def bothLinks {n : Nat} (s : SubtypeNetwork n) : List (Fin n × Fin n) :=
  s.accepting ++ s.subtyping

private def subtypeNeeds {n : Nat} (s : SubtypeNetwork n) (i : Fin n) : Demand :=
  together (directNeeds (bothLinks s) s.hard i)

def checkSubtypeNetwork {n : Nat} (s : SubtypeNetwork n) : Bool :=
  directCheck (bothLinks s) s.lower s.hard

def solveSubtypeNetwork {n : Nat} (s : SubtypeNetwork n) : Assignment n :=
  fun p i => match p with
  | .producer => canonicalLeast (subtypeNeeds s i)
  | .demand => mirrorLeast (subtypeNeeds s i)

private theorem subtype_network_accepts_through {n : Nat} (s : SubtypeNetwork n) {i j : Fin n}
    (edge : (i,j) ∈ bothLinks s) :
    Accepts CastTable.empty (solveSubtypeNetwork s .producer i) (solveSubtypeNetwork s .demand j) := by
  have covers : Accepts CastTable.empty (solveSubtypeNetwork s .producer i) (subtypeNeeds s j) := by
    apply together_accepts
    intro d found k q needed
    obtain ⟨target,remaining,actual⟩ := (direct_needs_exact _ _ _ _).mp found
    have read := (direct_needs_exact (bothLinks s) s.hard i d).mpr ⟨target,.step edge remaining,actual⟩
    exact (canonical_least (subtypeNeeds s i)).1 k q (together_observes read needed)
  intro k q needed
  exact (canonical_least (subtypeNeeds s j)).2 _ covers CastTable.empty k q
    ((least_has_exact_mirror _ _ _ _).mpr needed)

private theorem canonical_target_exact (p : MonoTy) (d : Demand) :
    Subtype p (canonicalLeast d) ↔ Accepts CastTable.empty p (mirrorLeast d) := by
  have ready : (BoundlessLet.read (canonicalLeast d)).isSome = true :=
    (canonical_outputs_read (canonicalHeight d+1)).2 d
  cases read : BoundlessLet.read (canonicalLeast d) with
  | none => simp [read] at ready
  | some ann =>
    have producer := BoundlessLet.reads_exact (canonicalLeast d) ann read
    rw [← producer]
    simpa [mirrorLeast,read] using subtype_to_rigid_iff p ann

theorem solve_subtype_network_sound {n : Nat} (s : SubtypeNetwork n)
    (ok : checkSubtypeNetwork s = true) : SubtypeNetworkSolution s (solveSubtypeNetwork s) := by
  constructor
  · intro i c k q need
    exact (least_has_exact_mirror (subtypeNeeds s i) c k q).mp need
  · intro i p fromBelow
    have read := List.all_eq_true.mp ok i (List.mem_finRange i)
    exact (GroundCheck.accepts_iff _ _).mp (List.all_eq_true.mp read p fromBelow)
  · intro i d needed k q seen
    have here := (direct_needs_exact (bothLinks s) s.hard i d).mpr ⟨i,.reflexive i,needed⟩
    exact (canonical_least (subtypeNeeds s i)).1 k q (together_observes here seen)
  · intro i j listed
    exact subtype_network_accepts_through s (List.mem_append_left _ listed)
  · intro i j listed
    exact (canonical_target_exact _ _).mpr
      (subtype_network_accepts_through s (List.mem_append_right _ listed))

/-- Combining the edge lists is valid for propagation of closed needs;
it does *not* assert equality of subtyping and acceptance in the old
assignments. The new assignment is constructed with rigid targets. -/
theorem check_subtype_network_exact {n : Nat} (s : SubtypeNetwork n) :
    checkSubtypeNetwork s = true ↔ ∃ a : Assignment n, SubtypeNetworkSolution s a := by
  constructor
  · intro checked
    exact ⟨_,solve_subtype_network_sound s checked⟩
  · rintro ⟨a,original⟩
    have reachesHard : ∀ {i j : Fin n}, DirectReaches (fun x y => (x,y) ∈ bothLinks s) i j →
        ∀ d ∈ s.hard j, Accepts CastTable.empty (a .producer i) d := by
      intro i j path
      induction path with
      | reflexive i => exact original.hard i
      | step arc _ next =>
        intro d member
        rcases List.mem_append.mp arc with acceptance | subtype
        · intro k q seen
          exact original.accepting _ _ acceptance k q (original.coherence _ CastTable.empty k q (next d member k q seen))
        · exact original.subtyping _ _ subtype CastTable.empty d (next d member)
    apply List.all_eq_true.mpr
    intro i _
    apply List.all_eq_true.mpr
    intro p low
    have accepted : Accepts CastTable.empty (a .producer i) (subtypeNeeds s i) := by
      apply together_accepts
      intro d member
      obtain ⟨j,path,written⟩ := (direct_needs_exact (bothLinks s) s.hard i d).mp member
      exact reachesHard path d written
    apply (GroundCheck.accepts_iff _ _).mpr
    intro k q observation
    exact original.lower i p low k q
      (original.coherence i CastTable.empty k q ((canonical_least (subtypeNeeds s i)).2 _ accepted CastTable.empty k q
        ((least_has_exact_mirror _ _ _ _).mpr observation)))

#print axioms checkSubtypeNetwork
#print axioms solveSubtypeNetwork
#print axioms check_subtype_network_exact


/-- The value-to-value order arcs are not demand-to-value acceptance
arcs. Non-rigid heads may be represented by different signed views. -/
structure AtomLinkSystem (n : Nat) where
  atomic : AtomicNetwork n
  ordered : List (Fin n × Fin n)

structure AtomLinkSolution {n : Nat} (s : AtomLinkSystem n) (a : Assignment n) : Prop where
  old : AtomicSolution s.atomic a
  ordered : ∀ i j, (i,j) ∈ s.ordered → Subtype (a .producer i) (a .producer j)

private def atomFlow {n : Nat} (s : AtomLinkSystem n) : AtomicNetwork n :=
  { s.atomic with link := s.atomic.link ++ s.ordered }

private def signedBasis {n : Nat} (a : Assignment n) (i : Fin n) :=
  (producerHeads (a .producer i)).getD []

private theorem at_target_bottom {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j)
    (terminal : producerHeads (a .producer j) = some []) :
    producerHeads (a .producer i) = some [] := by
  induction path with
  | reflexive _ => exact terminal
  | step arc _ ih =>
    have force := ih terminal
    have sees : ∀ h : Head, seesHead (a .producer _) h := fun h =>
      bottom_profile_observes _ force _ _ _
    rcases List.mem_append.mp arc with acceptance | rank
    · have lift (h : Head) : seesHead (a .producer _) h :=
        m.old.edges _ _ acceptance 0 _ (m.old.coherent _ CastTable.empty 0 _ (sees h))
      exact at_least_two_atomic_demands_is_bottom _ .int .bool (by decide) (lift .int) (lift .bool)
    · exact at_least_two_atomic_demands_is_bottom _ .int .bool (by decide)
        (subtype_keeps_head (m.ordered _ _ rank) CastTable.empty 0 .int (sees .int))
        (subtype_keeps_head (m.ordered _ _ rank) CastTable.empty 0 .bool (sees .bool))

private theorem flow_live_not_bottom {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i : Fin n} (live : fromLower (atomFlow s) i = true) :
    producerHeads (a .producer i) ≠ some [] := by
  intro empty
  obtain ⟨u,path,p,listed,nonBottom⟩ := (from_lower_exact (atomFlow s) i).mp live
  have root := at_target_bottom m path empty
  have atom (h : Head) : seesHead p h := m.old.lower u p listed 0 _
    (m.old.coherent u CastTable.empty 0 _ (bottom_profile_observes _ root _ _ _))
  exact nonBottom (at_least_two_atomic_demands_is_bottom _ .int .bool (by decide) (atom .int) (atom .bool))

private theorem atom_signal_back {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j)
    (signal : ∃ c : CastTable, ∃ h, Probe.holdsAt c 0 (a .producer j) (headProbe h)) :
    ∃ c : CastTable, ∃ h, Probe.holdsAt c 0 (a .producer i) (headProbe h) := by
  induction path with
  | reflexive _ => exact signal
  | step arc _ ih =>
    obtain ⟨c,h,observed⟩ := ih signal
    rcases List.mem_append.mp arc with acceptance | rank
    · obtain ⟨first,has,_⟩ := (demand_atomic_basis c 0 _ h).mp (m.old.coherent _ c 0 _ observed)
      exact ⟨CastTable.empty,first,m.old.edges _ _ acceptance 0 _ has⟩
    · exact ⟨c,h,subtype_keeps_head (m.ordered _ _ rank) c 0 h observed⟩

private theorem flow_bases_exist {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i : Fin n} (enabled : participates (atomFlow s) i = true) :
    producerHeads (a .producer i) = some (signedBasis a i) ∧ signedBasis a i ≠ [] := by
  obtain ⟨live,asked⟩ := Bool.and_eq_true_iff.mp enabled
  obtain ⟨j,path,t,listed⟩ := (toward_upper_exact (atomFlow s) i).mp asked
  let c : CastTable := fun _ _ => True
  have observed : Probe.holdsAt c 0 t.ty (headProbe .int) :=
    (producer_heads_exact _ _ _ _).mpr ⟨t.heads,tree_producer_heads t,fun _ _ => .inr True.intro⟩
  obtain ⟨atThis,h,signal⟩ := atom_signal_back m path
    ⟨c,.int,subtype_keeps_head (m.old.upper j t listed) c 0 .int observed⟩
  obtain ⟨xs,selected,_⟩ := (producer_heads_exact atThis 0 _ h).mp signal
  refine ⟨by simp [signedBasis,selected],?_⟩
  have liveBasis := flow_live_not_bottom m live
  intro no
  simp [signedBasis,selected] at no
  exact liveBasis (no ▸ selected)

private def BasisGives {n : Nat} (a : Assignment n) (i : Fin n) (h : Head) : Prop :=
  h ∈ signedBasis a i ∧ demandHead (a .demand i) h

private theorem selectable_origin {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i : Fin n} (enabled : participates (atomFlow s) i = true) :
    ∃ h, BasisGives a i h := by
  obtain ⟨basis,notEmpty⟩ := flow_bases_exist m enabled
  have member : ∃ target, target ∈ signedBasis a i := by
    cases eq : signedBasis a i with
    | nil => exact False.elim (notEmpty eq)
    | cons h tail => exact ⟨h,List.mem_cons_self⟩
  obtain ⟨target,known⟩ := member
  let c : CastTable := fun origin t => origin ∈ signedBasis a i ∧ t = target
  have observes : Probe.holdsAt c 0 (a .producer i) (headProbe target) :=
    (producer_heads_exact _ _ _ _).mpr ⟨_,basis,fun _ listed => .inr ⟨listed,rfl⟩⟩
  obtain ⟨origin,proved,move⟩ := (demand_atomic_basis c 0 _ target).mp (m.old.coherent i c 0 _ observes)
  exact ⟨origin,move.elim (fun same => same.symm ▸ known) And.left,proved⟩

private theorem subtype_respects_basis {p q : MonoTy} {xs ys : List Head}
    (source : producerHeads p = some xs) (target : producerHeads q = some ys)
    (sub : Subtype p q) : xs ⊆ ys := by
  intro h used
  let c : CastTable := fun x y => x ∈ ys ∧ y = different h
  have sees : Probe.holdsAt c 0 q (headProbe (different h)) :=
    (producer_heads_exact _ _ _ _).mpr ⟨ys,target,fun _ listed => .inr ⟨listed,rfl⟩⟩
  obtain ⟨seen,eq,all⟩ := (producer_heads_exact c 0 p (different h)).mp
    (subtype_keeps_head sub c 0 _ sees)
  rw [source] at eq
  cases eq
  exact ((all h used).resolve_left (different_ne h)).1

private theorem accepting_forces_head {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i j : Fin n} (active : participates (atomFlow s) i = true)
    (edge : (i,j) ∈ s.atomic.link) {h : Head} (need : demandHead (a .demand j) h) :
    ∀ k ∈ signedBasis a i, k = h := by
  obtain ⟨list,read,handles⟩ := (producer_heads_exact CastTable.empty 0 _ h).mp
    (m.old.edges i j edge 0 _ need)
  rw [(flow_bases_exist m active).1] at read
  cases read
  exact fun k seen => (handles k seen).resolve_right id

#print axioms flow_bases_exist
#print axioms selectable_origin
#print axioms subtype_respects_basis


private def liveAtomLinks {n : Nat} (s : AtomLinkSystem n) (i : Fin n) : Bool :=
  participates (atomFlow s) i

private theorem flow_asked_back {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j)
    (there : towardUpper (atomFlow s) j = true) : towardUpper (atomFlow s) i = true := by
  obtain ⟨v,last,obligation⟩ := (toward_upper_exact (atomFlow s) j).mp there
  exact (toward_upper_exact (atomFlow s) i).mpr ⟨v,reach_append path last,obligation⟩

private theorem flow_live_forward {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j)
    (here : fromLower (atomFlow s) i = true) : fromLower (atomFlow s) j = true := by
  obtain ⟨v,earlier,seed⟩ := (from_lower_exact (atomFlow s) i).mp here
  exact (from_lower_exact (atomFlow s) j).mpr ⟨v,reach_append earlier path,seed⟩

private theorem subtype_path_is_subtype {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ s.ordered) i j) :
    Subtype (a .producer i) (a .producer j) := by
  induction path with
  | reflexive _ => exact Order.subtype_refl _
  | step arc _ ih => exact Order.subtype_trans (m.ordered _ _ arc) ih

private theorem ordered_path_is_flow {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ s.ordered) i j) :
    DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j := by
  induction path with
  | reflexive _ => exact .reflexive _
  | step arc _ ih => exact .step (List.mem_append_right _ arc) ih

private def needsSingleton {n : Nat} (s : AtomLinkSystem n) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => networkReach s.ordered i j &&
    s.atomic.link.any (fun (v,k) => (v.val == j.val) && liveAtomLinks s k)

private theorem singleton_exact {n : Nat} (s : AtomLinkSystem n) (i : Fin n) :
    needsSingleton s i = true ↔
      ∃ j, DirectReaches (fun x y => (x,y) ∈ s.ordered) i j ∧
        ∃ k, (j,k) ∈ s.atomic.link ∧ liveAtomLinks s k = true := by
  simp only [needsSingleton,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,network_reach_exact]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨⟨v,k⟩,edge,eq,active⟩
    have same : v=j := Fin.ext (by simpa using eq)
    subst v
    exact ⟨k,edge,active⟩
  · rintro ⟨k,edge,active⟩
    exact ⟨(j,k),edge,by simp,active⟩

private theorem singleton_goes_back {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ s.ordered) i j) (atJ : needsSingleton s j = true) :
    needsSingleton s i = true := by
  obtain ⟨v,rest,edge⟩ := (singleton_exact s j).mp atJ
  exact (singleton_exact s i).mpr ⟨v,reach_append path rest,edge⟩

private theorem forced_basis_is_one {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i : Fin n} (active : liveAtomLinks s i = true)
    (force : needsSingleton s i = true) {h : Head} (mine : BasisGives a i h) :
    ∀ h' ∈ signedBasis a i, h'=h := by
  obtain ⟨j,path,k,edge,right⟩ := (singleton_exact s i).mp force
  have awakeJ := flow_live_forward s (ordered_path_is_flow s path) (Bool.and_eq_true_iff.mp active).1
  have needsJ := upper_flows_backward (atomFlow s) (List.mem_append_left _ edge) (Bool.and_eq_true_iff.mp right).2
  have selectedJ : liveAtomLinks s j = true := Bool.and_eq_true_iff.mpr ⟨awakeJ,needsJ⟩
  obtain ⟨selected,present⟩ := selectable_origin m right
  have succ : signedBasis a i ⊆ signedBasis a j :=
    subtype_respects_basis (flow_bases_exist m active).1 (flow_bases_exist m selectedJ).1
      (subtype_path_is_subtype m path)
  have step := accepting_forces_head m selectedJ edge present.2
  intro sample heard
  exact (step sample (succ heard)).trans (step h (succ mine.1)).symm

private def localEqualLinks {n : Nat} (s : AtomLinkSystem n) : List (Fin n × Fin n) :=
  s.atomic.link.filter (fun (i,j) => liveAtomLinks s i && liveAtomLinks s j) ++
  s.ordered.filter (fun (i,j) => liveAtomLinks s i && liveAtomLinks s j && needsSingleton s j)

private theorem local_equal_exact {n : Nat} (s : AtomLinkSystem n) (i j : Fin n) :
    (i,j) ∈ localEqualLinks s ↔
      liveAtomLinks s i = true ∧ liveAtomLinks s j = true ∧
        ((i,j) ∈ s.atomic.link ∨ (i,j) ∈ s.ordered ∧ needsSingleton s j = true) := by
  simp only [localEqualLinks,List.mem_append,List.mem_filter,Bool.and_eq_true]
  constructor
  · rintro (⟨edge,li,lj⟩ | ⟨edge,⟨li,lj⟩,forced⟩)
    · exact ⟨li,lj,.inl edge⟩
    · exact ⟨li,lj,.inr ⟨edge,forced⟩⟩
  · rintro ⟨li,lj,edge | ⟨edge,forced⟩⟩
    · exact .inl ⟨edge,li,lj⟩
    · exact .inr ⟨edge,⟨li,lj⟩,forced⟩

private def eqOriginLinks {n : Nat} (s : AtomLinkSystem n) : List (Fin n × Fin n) :=
  localEqualLinks s ++ (localEqualLinks s).map Prod.swap

private theorem eq_origin_link_iff {n : Nat} (s : AtomLinkSystem n) (i j : Fin n) :
    (i,j) ∈ eqOriginLinks s ↔ (i,j) ∈ localEqualLinks s ∨ (j,i) ∈ localEqualLinks s := by
  unfold eqOriginLinks
  rw [List.mem_append]
  apply or_congr_right
  constructor
  · intro seen
    obtain ⟨⟨u,v⟩,linked,agree⟩ := List.mem_map.mp seen
    cases agree
    exact linked
  · exact fun seen => List.mem_map.mpr ⟨(j,i),seen,rfl⟩

private theorem origin_equal_on_arc {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) (origin : Fin n → Head)
    (correct : ∀ i, liveAtomLinks s i = true → BasisGives a i (origin i))
    {i j : Fin n} (edge : (i,j) ∈ localEqualLinks s) : origin i = origin j := by
  obtain ⟨left,right,via | ⟨rank,force⟩⟩ := (local_equal_exact s i j).mp edge
  · exact accepting_forces_head m left via (correct j right).2 _ (correct i left).1
  · have fits : origin i ∈ signedBasis a j :=
      subtype_respects_basis (flow_bases_exist m left).1 (flow_bases_exist m right).1
        (m.ordered i j rank) (correct i left).1
    exact forced_basis_is_one m right force (correct j right) _ fits

private theorem origin_equal_on_path {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) (origin : Fin n → Head)
    (correct : ∀ i, liveAtomLinks s i = true → BasisGives a i (origin i)) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) i j) : origin i = origin j := by
  induction path with
  | reflexive _ => rfl
  | step edge _ thenEq =>
    rcases (eq_origin_link_iff s _ _).mp edge with forward | reverse
    · exact (origin_equal_on_arc m origin correct forward).trans thenEq
    · exact (origin_equal_on_arc m origin correct reverse).symm.trans thenEq

#print axioms singleton_exact
#print axioms forced_basis_is_one
#print axioms origin_equal_on_path


private theorem flow_basis_flows_forward {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow s).link) i j)
    (awake : fromLower (atomFlow s) i = true) (asked : towardUpper (atomFlow s) j = true) :
    signedBasis a i ⊆ signedBasis a j := by
  induction path with
  | reflexive _ => exact fun _ h => h
  | step arc rest ih =>
    have nextLive := lower_flows_forward (atomFlow s) arc awake
    have nextAsked := flow_asked_back s rest asked
    have earlier := upper_flows_backward (atomFlow s) arc nextAsked
    have atI : liveAtomLinks s _ = true := Bool.and_eq_true_iff.mpr ⟨awake,earlier⟩
    have atV : liveAtomLinks s _ = true := Bool.and_eq_true_iff.mpr ⟨nextLive,nextAsked⟩
    intro head used
    apply ih nextLive asked
    rcases List.mem_append.mp arc with accepts | rank
    · obtain ⟨given,actual⟩ := selectable_origin m atV
      have eq := accepting_forces_head m atI accepts actual.2 _ used
      exact eq.symm ▸ actual.1
    · exact subtype_respects_basis (flow_bases_exist m atI).1 (flow_bases_exist m atV).1
        (m.ordered _ _ rank) used

private theorem literal_head_is_available {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) {i : Fin n} (active : liveAtomLinks s i = true)
    {h : Head} (own : h ∈ signedBasis a i) : h ∈ mentionedHeads s.atomic := by
  obtain ⟨live,asked⟩ := Bool.and_eq_true_iff.mp active
  obtain ⟨j,path,t,imposed⟩ := (toward_upper_exact (atomFlow s) i).mp asked
  have awakeJ := flow_live_forward s path live
  have askedJ := (toward_upper_exact (atomFlow s) j).mpr ⟨j,.reflexive j,t,imposed⟩
  have activeJ : liveAtomLinks s j = true := Bool.and_eq_true_iff.mpr ⟨awakeJ,askedJ⟩
  have atTarget := flow_basis_flows_forward m path live askedJ own
  have typed := subtype_respects_basis (flow_bases_exist m activeJ).1 (tree_producer_heads t)
    (m.old.upper j t imposed) atTarget
  exact List.mem_flatMap.mpr ⟨j,List.mem_finRange j,List.mem_flatMap.mpr ⟨t,imposed,typed⟩⟩

private def allowedOrigin {n : Nat} (s : AtomLinkSystem n) (i : Fin n) (h : Head) : Bool :=
  (s.atomic.lower i).all (fun p => GroundCheck.accepts p (headType .demand h)) &&
  (List.finRange n).all (fun j => !networkReach s.ordered i j ||
    (s.atomic.upper j).all (fun t => AtomDomain.includes t.heads h))

private theorem allowed_origin_exact {n : Nat} (s : AtomLinkSystem n) (i : Fin n) (h : Head) :
    allowedOrigin s i h = true ↔
    (∀ p ∈ s.atomic.lower i, Accepts CastTable.empty p (headType .demand h)) ∧
    (∀ j, DirectReaches (fun x y => (x,y) ∈ s.ordered) i j → ∀ t ∈ s.atomic.upper j, h ∈ t.heads) := by
  rw [allowedOrigin,Bool.and_eq_true]
  apply and_congr
  · simp only [List.all_eq_true,GroundCheck.accepts_iff]
  · simp only [List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true,AtomDomain.includes_iff]
    constructor
    · intro claims j path
      have yes := (network_reach_exact _ _ _).mpr path
      simpa [yes] using claims j
    · intro conditional j
      cases found : networkReach s.ordered i j
      · exact .inl rfl
      · exact .inr (conditional j ((network_reach_exact _ _ _).mp found))

private def typedComponentAllows {n : Nat} (s : AtomLinkSystem n) (i : Fin n) (h : Head) : Bool :=
  (List.finRange n).all fun j => !networkReach (eqOriginLinks s) i j || allowedOrigin s j h

private theorem typed_component_exact {n : Nat} (s : AtomLinkSystem n) (i : Fin n) (h : Head) :
    typedComponentAllows s i h = true ↔ ∀ j,
      DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) i j → allowedOrigin s j h = true := by
  simp only [typedComponentAllows,List.all_eq_true,List.mem_finRange,true_implies,Bool.or_eq_true]
  constructor
  · intro all j path
    have here := (network_reach_exact _ _ _).mpr path
    simpa [here] using all j
  · intro all j
    cases found : networkReach (eqOriginLinks s) i j
    · exact .inl rfl
    · exact .inr (all j ((network_reach_exact _ _ _).mp found))

private theorem eq_path_keeps_live {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) i j)
    (active : liveAtomLinks s i = true) : liveAtomLinks s j = true := by
  induction path with
  | reflexive _ => exact active
  | step e _ ih =>
    apply ih
    rcases (eq_origin_link_iff s _ _).mp e with left | right
    · exact ((local_equal_exact s _ _).mp left).2.1
    · exact ((local_equal_exact s _ _).mp right).1

private theorem necessary_origins {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) (chosen : Fin n → Head)
    (origin : ∀ i, liveAtomLinks s i = true → BasisGives a i (chosen i))
    {i : Fin n} (active : liveAtomLinks s i = true) :
    typedComponentAllows s i (chosen i) = true := by
  apply (typed_component_exact s i (chosen i)).mpr
  intro j path
  have next := eq_path_keeps_live s path active
  rw [origin_equal_on_path m chosen origin path]
  have givens := origin j next
  apply (allowed_origin_exact s j _).mpr
  constructor
  · exact fun p member => (atomic_acceptance_iff _ 0 _ _).mpr (m.old.lower j p member 0 _ givens.2)
  · intro v subtypePath target needed
    have toV := ordered_path_is_flow s subtypePath
    have liveV := flow_live_forward s toV (Bool.and_eq_true_iff.mp next).1
    have asksV := (toward_upper_exact (atomFlow s) v).mpr ⟨v,.reflexive v,target,needed⟩
    have marked : liveAtomLinks s v = true := Bool.and_eq_true_iff.mpr ⟨liveV,asksV⟩
    have came := subtype_respects_basis (flow_bases_exist m next).1 (flow_bases_exist m marked).1
      (subtype_path_is_subtype m subtypePath) givens.1
    exact subtype_respects_basis (flow_bases_exist m marked).1 (tree_producer_heads target)
      (m.old.upper v target needed) came

private def pickedTypedHead {n : Nat} (s : AtomLinkSystem n) (i : Fin n) : Option Head :=
  (mentionedHeads s.atomic).find? (typedComponentAllows s i)

def checkAtomLinkSystem {n : Nat} (s : AtomLinkSystem n) : Bool :=
  (List.finRange n).all fun i => !liveAtomLinks s i || (pickedTypedHead s i).isSome

theorem models_pass_typed_head_check {n : Nat} {s : AtomLinkSystem n} {a : Assignment n}
    (m : AtomLinkSolution s a) : checkAtomLinkSystem s = true := by
  let choose (i : Fin n) : Head :=
    if active : liveAtomLinks s i = true then Classical.choose (selectable_origin m active) else .int
  have okay (i : Fin n) (h : liveAtomLinks s i = true) : BasisGives a i (choose i) := by
    simpa [choose,h] using Classical.choose_spec (selectable_origin m h)
  apply List.all_eq_true.mpr
  intro i _
  cases active : liveAtomLinks s i
  · simp
  · have someInPalette := literal_head_is_available m active (okay i active).1
    have wanted := necessary_origins m choose okay active
    cases found : pickedTypedHead s i with
    | none => exact False.elim ((List.find?_eq_none.mp found _ someInPalette) wanted)
    | some _ => simp

#print axioms checkAtomLinkSystem
#print axioms models_pass_typed_head_check


private theorem reverse_origin_path {n : Nat} {s : AtomLinkSystem n} {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) i j) :
    DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) j i := by
  induction path with
  | reflexive _ => exact .reflexive _
  | step edge _ ih =>
    have backwards : (_,_) ∈ eqOriginLinks s := (eq_origin_link_iff s _ _).mpr
      (Or.symm ((eq_origin_link_iff s _ _).mp edge))
    exact reach_append ih (.step backwards (.reflexive _))

private theorem picks_agree_on_eq {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ eqOriginLinks s) i j) :
    pickedTypedHead s i = pickedTypedHead s j := by
  have back := reverse_origin_path path
  have depends : typedComponentAllows s i = typedComponentAllows s j := by
    funext h
    unfold typedComponentAllows
    have equal : (fun k => !networkReach (eqOriginLinks s) i k || allowedOrigin s k h) =
        (fun k => !networkReach (eqOriginLinks s) j k || allowedOrigin s k h) := by
      funext k
      have left : networkReach (eqOriginLinks s) i k = true →
          networkReach (eqOriginLinks s) j k = true :=
        fun v => (network_reach_exact _ _ _).mpr (reach_append back ((network_reach_exact _ _ _).mp v))
      have right : networkReach (eqOriginLinks s) j k = true →
          networkReach (eqOriginLinks s) i k = true :=
        fun v => (network_reach_exact _ _ _).mpr (reach_append path ((network_reach_exact _ _ _).mp v))
      cases ai : networkReach (eqOriginLinks s) i k <;>
        cases bi : networkReach (eqOriginLinks s) j k <;> simp_all
    rw [equal]
  unfold pickedTypedHead
  rw [depends]

private theorem pick_on_forced_subpath {n : Nat} (s : AtomLinkSystem n) {i j : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ s.ordered) i j)
    (markI : liveAtomLinks s i = true) (markJ : liveAtomLinks s j = true)
    (singletonJ : needsSingleton s j = true) : pickedTypedHead s i = pickedTypedHead s j := by
  induction path with
  | reflexive _ => rfl
  | step edge rest ih =>
    have forward : (_,_) ∈ (atomFlow s).link := List.mem_append_right _ edge
    have currentLive := lower_flows_forward (atomFlow s) forward (Bool.and_eq_true_iff.mp markI).1
    have currentAsked := flow_asked_back s (ordered_path_is_flow s rest) (Bool.and_eq_true_iff.mp markJ).2
    have both : liveAtomLinks s _ = true := Bool.and_eq_true_iff.mpr ⟨currentLive,currentAsked⟩
    have forced := singleton_goes_back s rest singletonJ
    have localArc := (local_equal_exact s _ _).mpr ⟨markI,both,.inr ⟨edge,forced⟩⟩
    exact (picks_agree_on_eq s (.step ((eq_origin_link_iff s _ _).mpr (.inl localArc)) (.reflexive _))).trans (ih both markJ singletonJ)

private def pooledHeads {n : Nat} (s : AtomLinkSystem n) (i : Fin n) : List Head :=
  (List.finRange n).filterMap fun j =>
    if liveAtomLinks s j && networkReach s.ordered j i then pickedTypedHead s j else none

private theorem pooled_head_exact {n : Nat} (s : AtomLinkSystem n) (i : Fin n) (h : Head) :
    h ∈ pooledHeads s i ↔ ∃ j, liveAtomLinks s j = true ∧
      DirectReaches (fun x y => (x,y) ∈ s.ordered) j i ∧ pickedTypedHead s j = some h := by
  constructor
  · intro known
    obtain ⟨j,_,read⟩ := List.mem_filterMap.mp known
    by_cases chosen : (liveAtomLinks s j && networkReach s.ordered j i) = true
    · have r := Bool.and_eq_true_iff.mp chosen
      exact ⟨j,r.1,(network_reach_exact _ _ _).mp r.2,by simpa [chosen] using read⟩
    · simp [chosen] at read
  · rintro ⟨j,live,path,read⟩
    have chosen := Bool.and_eq_true_iff.mpr ⟨live,(network_reach_exact _ _ _).mpr path⟩
    exact List.mem_filterMap.mpr ⟨j,List.mem_finRange j,by simp [chosen,read]⟩

private def headForest : List Head → AtomUnionOrder.AtomTree
  | [] => .bottom
  | h::rest => .fork (.atom h) (headForest rest)

private theorem head_forest_exact (list : List Head) : (headForest list).heads = list := by
  induction list with
  | nil => rfl
  | cons h rest ih => simp [headForest,AtomUnionOrder.AtomTree.heads,ih]

private theorem whole_forest_subtype (left right : AtomUnionOrder.AtomTree)
    (each : left.heads ⊆ right.heads) : Subtype left.ty right.ty := by
  induction left with
  | bottom => exact Order.never_is_bottom _
  | atom h => exact AtomUnionOrder.atom_member_subtype right h (each List.mem_cons_self)
  | fork l r lh rh =>
    apply (Order.union_is_join _ _ _).mpr
    exact ⟨lh (fun h used => each (List.mem_append_left _ used)),rh (fun h used => each (List.mem_append_right _ used))⟩

private theorem forest_coherent_on_member (t : AtomUnionOrder.AtomTree) (h : Head)
    (kept : h ∈ t.heads) : ObsCoherent (headType .demand h) t.ty := by
  induction t with
  | bottom => cases kept
  | atom g =>
    have same : h=g := List.mem_singleton.mp kept
    subst g
    intro c k q seen
    cases h <;> exact (head_polar_exact _ c k q).mp seen
  | fork l r lh rh =>
    intro c k q seen
    have b := (DemandContainment.union_probe c k q l.ty r.ty).mp seen
    rcases List.mem_append.mp kept with used | used
    · exact lh used c k q b.1
    · exact rh used c k q b.2

private theorem typed_head_exists {n : Nat} (s : AtomLinkSystem n) (ok : checkAtomLinkSystem s = true)
    (i : Fin n) (used : liveAtomLinks s i = true) :
    ∃ h, pickedTypedHead s i = some h := by
  have report := List.all_eq_true.mp ok i (List.mem_finRange i)
  cases pick : pickedTypedHead s i
  · simp [used,pick] at report
  · exact ⟨_,rfl⟩

private theorem typed_head_passes {n : Nat} (s : AtomLinkSystem n) {i : Fin n} {h : Head}
    (chosen : pickedTypedHead s i = some h) :
    (∀ p ∈ s.atomic.lower i, Accepts CastTable.empty p (headType .demand h)) ∧
    (∀ j, DirectReaches (fun x y => (x,y) ∈ s.ordered) i j → ∀ t ∈ s.atomic.upper j, h ∈ t.heads) :=
  (allowed_origin_exact s i h).mp ((typed_component_exact s i h).mp (List.find?_some chosen) i (.reflexive i))

def solveAtomLinkSystem {n : Nat} (s : AtomLinkSystem n) : Assignment n :=
  fun p i => if fromLower (atomFlow s) i then
    if towardUpper (atomFlow s) i then
      match p with
      | .producer => (headForest (pooledHeads s i)).ty
      | .demand => ((pickedTypedHead s i).map (headType .demand)).getD .any
    else .any
  else .never

private theorem typed_live_producer {n : Nat} (s : AtomLinkSystem n) (i : Fin n)
    (live : liveAtomLinks s i = true) :
    solveAtomLinkSystem s .producer i = (headForest (pooledHeads s i)).ty := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp live
  simp [solveAtomLinkSystem,l,u]

private theorem typed_live_demand {n : Nat} (s : AtomLinkSystem n) (i : Fin n)
    (live : liveAtomLinks s i = true) {h : Head} (haveHead : pickedTypedHead s i = some h) :
    solveAtomLinkSystem s .demand i = headType .demand h := by
  obtain ⟨l,u⟩ := Bool.and_eq_true_iff.mp live
  simp [solveAtomLinkSystem,l,u,haveHead]

private theorem every_allowed_upper {n : Nat} (s : AtomLinkSystem n) (i : Fin n)
    (t : AtomUnionOrder.AtomTree) (member : t ∈ s.atomic.upper i) :
    pooledHeads s i ⊆ t.heads := by
  intro h got
  obtain ⟨j,_,path,pick⟩ := (pooled_head_exact s i h).mp got
  exact (typed_head_passes s pick).2 i path t member

private theorem whole_pool_accepts_head {n : Nat} (s : AtomLinkSystem n) (i : Fin n)
    (mark : liveAtomLinks s i = true) (forced : needsSingleton s i = true) {h : Head}
    (pick : pickedTypedHead s i = some h) :
    Accepts CastTable.empty ((headForest (pooledHeads s i)).ty) (headType .demand h) := by
  apply (atomic_acceptance_iff _ 0 _ _).mpr
  apply (producer_heads_exact _ _ _ _).mpr
  refine ⟨pooledHeads s i,by rw [tree_producer_heads,head_forest_exact],?_⟩
  intro k member
  obtain ⟨j,live,path,recorded⟩ := (pooled_head_exact s i k).mp member
  have alignment := pick_on_forced_subpath s path live mark forced
  rw [pick,recorded] at alignment
  exact .inl (Option.some.inj alignment)

theorem solve_atomic_links_sound {n : Nat} (s : AtomLinkSystem n)
    (ok : checkAtomLinkSystem s = true) : AtomLinkSolution s (solveAtomLinkSystem s) := by
  constructor
  · constructor
    · intro i c k q seen
      cases alive : fromLower (atomFlow s) i
      · simp only [solveAtomLinkSystem,alive,Bool.false_eq_true,ite_false]
        exact FunctionOrder.neverProbe _ _ _
      · cases asked : towardUpper (atomFlow s) i
        · simp only [solveAtomLinkSystem,alive,asked,ite_true,Bool.false_eq_true,ite_false] at seen ⊢
          cases k <;> cases q <;> exact seen
        · have marked : liveAtomLinks s i = true := Bool.and_eq_true_iff.mpr ⟨alive,asked⟩
          obtain ⟨h,pick⟩ := typed_head_exists s ok i marked
          have own := (pooled_head_exact s i h).mpr ⟨i,marked,.reflexive i,pick⟩
          rw [typed_live_producer s i marked] at seen
          rw [typed_live_demand s i marked pick]
          exact forest_coherent_on_member _ h (by simpa [head_forest_exact] using own) _ _ _ seen
    · intro i p included
      cases alive : fromLower (atomFlow s) i
      · have bottom : producerHeads p = some [] := by
          by_cases test : producerHeads p = some []
          · exact test
          · have contrary := (from_lower_exact (atomFlow s) i).mpr ⟨i,.reflexive i,p,included,test⟩
            rw [alive] at contrary
            cases contrary
        exact empty_head_list_accepts _ bottom _ _
      · cases asked : towardUpper (atomFlow s) i
        · simpa [solveAtomLinkSystem,alive,asked] using FunctionOrder.acceptsAny CastTable.empty p
        · have mark : liveAtomLinks s i = true := Bool.and_eq_true_iff.mpr ⟨alive,asked⟩
          obtain ⟨h,pick⟩ := typed_head_exists s ok i mark
          rw [typed_live_demand s i mark pick]
          exact (typed_head_passes s pick).1 p included
    · intro i t included
      cases alive : fromLower (atomFlow s) i
      · simpa [solveAtomLinkSystem,alive] using Order.never_is_bottom t.ty
      · have asked := (toward_upper_exact (atomFlow s) i).mpr ⟨i,.reflexive i,t,included⟩
        rw [typed_live_producer s i (Bool.and_eq_true_iff.mpr ⟨alive,asked⟩)]
        apply whole_forest_subtype
        rw [head_forest_exact]
        exact every_allowed_upper s i t included
    · intro i j edge
      cases alive : fromLower (atomFlow s) i
      · rw [show solveAtomLinkSystem s .producer i = .never by simp [solveAtomLinkSystem,alive]]
        exact Order.never_accepts_all_demands _ _
      · have arc : (i,j) ∈ (atomFlow s).link := List.mem_append_left _ edge
        have liveJ := lower_flows_forward (atomFlow s) arc alive
        cases asked : towardUpper (atomFlow s) j
        · rw [show solveAtomLinkSystem s .demand j = .any by simp [solveAtomLinkSystem,liveJ,asked]]
          exact FunctionOrder.acceptsAny _ _
        · have markJ : liveAtomLinks s j = true := Bool.and_eq_true_iff.mpr ⟨liveJ,asked⟩
          have markI : liveAtomLinks s i = true :=
            Bool.and_eq_true_iff.mpr ⟨alive,upper_flows_backward (atomFlow s) arc asked⟩
          obtain ⟨h,pick⟩ := typed_head_exists s ok j markJ
          have equal : (i,j) ∈ eqOriginLinks s :=
            (eq_origin_link_iff s _ _).mpr (.inl ((local_equal_exact s _ _).mpr ⟨markI,markJ,.inl edge⟩))
          have pickI := (picks_agree_on_eq s (.step equal (.reflexive j))).trans pick
          have single := (singleton_exact s i).mpr ⟨i,.reflexive i,j,edge,markJ⟩
          rw [typed_live_producer s i markI,typed_live_demand s j markJ pick]
          exact whole_pool_accepts_head s i markI single pickI
  · intro i j edge
    cases alive : fromLower (atomFlow s) i
    · rw [show solveAtomLinkSystem s .producer i = .never by simp [solveAtomLinkSystem,alive]]
      exact Order.never_is_bottom _
    · have arc : (i,j) ∈ (atomFlow s).link := List.mem_append_right _ edge
      have liveJ := lower_flows_forward (atomFlow s) arc alive
      cases asked : towardUpper (atomFlow s) j
      · rw [show solveAtomLinkSystem s .producer j = .any by simp [solveAtomLinkSystem,liveJ,asked]]
        exact FunctionOrder.subtype_of_probes (any_included _)
      · have needI := upper_flows_backward (atomFlow s) arc asked
        rw [typed_live_producer s i (Bool.and_eq_true_iff.mpr ⟨alive,needI⟩),
          typed_live_producer s j (Bool.and_eq_true_iff.mpr ⟨liveJ,asked⟩)]
        apply whole_forest_subtype
        rw [head_forest_exact,head_forest_exact]
        intro h located
        obtain ⟨k,there,path,pick⟩ := (pooled_head_exact s i h).mp located
        exact (pooled_head_exact s j h).mpr ⟨k,there,reach_append path (.step edge (.reflexive j)),pick⟩

theorem check_atom_link_system_exact {n : Nat} (s : AtomLinkSystem n) :
    checkAtomLinkSystem s = true ↔ ∃ a : Assignment n, AtomLinkSolution s a := by
  exact ⟨fun ok => ⟨solveAtomLinkSystem s,solve_atomic_links_sound s ok⟩,fun ⟨_,m⟩ => models_pass_typed_head_check m⟩

#print axioms solveAtomLinkSystem
#print axioms solve_atomic_links_sound
#print axioms check_atom_link_system_exact


structure TypedClosedNetwork (n : Nat) where
  links : AtomLinkSystem n
  hard : Fin n → List Demand

structure TypedClosedSolution {n : Nat} (s : TypedClosedNetwork n) (a : Assignment n) : Prop where
  links : AtomLinkSolution s.links a
  hard : ∀ i d, d ∈ s.hard i → Accepts CastTable.empty (a .producer i) d

private def enhancedAtoms {n : Nat} (s : TypedClosedNetwork n) : AtomLinkSystem n :=
  ⟨⟨s.links.atomic.link,s.links.atomic.lower,
    fun i => s.links.atomic.upper i ++ (s.hard i).flatMap (fun d => (splitClosedNeed d).1)⟩,
    s.links.ordered⟩

private def hasStructural {n : Nat} (s : TypedClosedNetwork n) (i : Fin n) : List ClosedStructure :=
  (s.hard i).flatMap fun d => (splitClosedNeed d).2

private def enhancedShapes {n : Nat} (s : TypedClosedNetwork n) : SubtypeNetwork n :=
  ⟨s.links.atomic.link,s.links.ordered,s.links.atomic.lower,fun i => (hasStructural s i).map ClosedStructure.ty⟩

private def structuralTip {n : Nat} (s : TypedClosedNetwork n) (i : Fin n) : Bool :=
  (List.finRange n).any fun j => networkReach (atomFlow (enhancedAtoms s)).link i j &&
    !(hasStructural s j).isEmpty

private theorem structural_tip_exact {n : Nat} (s : TypedClosedNetwork n) (i : Fin n) :
    structuralTip s i = true ↔ ∃ j,
      DirectReaches (fun x y => (x,y) ∈ (atomFlow (enhancedAtoms s)).link) i j ∧
      ∃ d, d ∈ hasStructural s j := by
  simp only [structuralTip,List.any_eq_true,List.mem_finRange,true_and,Bool.and_eq_true,network_reach_exact]
  apply exists_congr
  intro j
  apply and_congr_right
  intro _
  cases hasStructural s j <;> simp

private theorem structures_carry_back {n : Nat} {s : TypedClosedNetwork n} {a : Assignment n}
    (m : SubtypeNetworkSolution (enhancedShapes s) a) {i j : Fin n} (d : ClosedStructure)
    (written : d ∈ hasStructural s j)
    (path : DirectReaches (fun x y => (x,y) ∈ (atomFlow (enhancedAtoms s)).link) i j) :
    Accepts CastTable.empty (a .producer i) d.ty := by
  induction path with
  | reflexive _ =>
    exact m.hard _ _ (List.mem_map.mpr ⟨d,written,rfl⟩)
  | step arc _ ih =>
    rcases List.mem_append.mp arc with test | rank
    · intro k q need
      exact m.accepting _ _ test k q (m.coherence _ CastTable.empty k q (ih written k q need))
    · exact m.subtyping _ _ rank CastTable.empty d.ty (ih written)

private theorem shapes_without_reachable_hard {n : Nat} (s : TypedClosedNetwork n) (i : Fin n)
    (none : structuralTip s i = false) (p : Polarity) :
    solveSubtypeNetwork (enhancedShapes s) p i = .any := by
  have emptyList : directNeeds (bothLinks (enhancedShapes s)) (enhancedShapes s).hard i = [] := by
    cases read : directNeeds (bothLinks (enhancedShapes s)) (enhancedShapes s).hard i with
    | nil => rfl
    | cons hd tail =>
      have here : hd ∈ directNeeds (bothLinks (enhancedShapes s)) (enhancedShapes s).hard i :=
        read ▸ List.mem_cons_self
      obtain ⟨j,path,seen⟩ := (direct_needs_exact _ _ _ _).mp here
      obtain ⟨d,marked,_⟩ := List.mem_map.mp seen
      have present := (structural_tip_exact s i).mpr ⟨j,path,d,marked⟩
      rw [none] at present
      cases present
  cases p <;> simp [solveSubtypeNetwork,subtypeNeeds,emptyList,together] <;> rfl

private theorem typed_checks_separate {n : Nat} (s : TypedClosedNetwork n)
    (atomOK : checkAtomLinkSystem (enhancedAtoms s) = true)
    (shapeOK : checkSubtypeNetwork (enhancedShapes s) = true) {i : Fin n}
    (awake : fromLower (atomFlow (enhancedAtoms s)) i = true)
    (asked : towardUpper (atomFlow (enhancedAtoms s)) i = true) : structuralTip s i = false := by
  cases found : structuralTip s i
  · rfl
  have atomic := solve_atomic_links_sound (enhancedAtoms s) atomOK
  have shaped := solve_subtype_network_sound (enhancedShapes s) shapeOK
  obtain ⟨seed,walk,lower,written,nonbottom⟩ := (from_lower_exact (atomFlow (enhancedAtoms s)) i).mp awake
  have seedLive := (from_lower_exact (atomFlow (enhancedAtoms s)) seed).mpr
    ⟨seed,.reflexive seed,lower,written,nonbottom⟩
  have seedAsked := flow_asked_back (enhancedAtoms s) walk asked
  obtain ⟨h,requested⟩ := selectable_origin atomic (Bool.and_eq_true_iff.mpr ⟨seedLive,seedAsked⟩)
  have seenAtomic := atomic.old.lower seed lower written 0 _ requested.2
  obtain ⟨basis,read,_⟩ := (producer_heads_exact CastTable.empty 0 lower h).mp seenAtomic
  obtain ⟨tip,toTip,d,needed⟩ := (structural_tip_exact s i).mp found
  obtain ⟨kind,claim⟩ := structure_has_root d
  have atSeed := structures_carry_back shaped d needed (reach_append walk toTip) 0 _ claim
  have seenStructure := shaped.lower seed lower written 0 _ (shaped.coherence seed CastTable.empty 0 _ atSeed)
  have contradicted := atom_and_structure_is_bottom lower basis read kind seenStructure
  exact False.elim (nonbottom (contradicted ▸ read))

/-- The exact finite decision for directed acceptance/order graphs
with arbitrary closed lower producers/requirements and atomic union
upper producers. Neither part uses a solver guess from the other. -/
def checkTypedClosed {n : Nat} (s : TypedClosedNetwork n) : Bool :=
  checkAtomLinkSystem (enhancedAtoms s) && checkSubtypeNetwork (enhancedShapes s)

def solveTypedClosed {n : Nat} (s : TypedClosedNetwork n) : Assignment n :=
  fun p i =>
    if !fromLower (atomFlow (enhancedAtoms s)) i || towardUpper (atomFlow (enhancedAtoms s)) i then
      solveAtomLinkSystem (enhancedAtoms s) p i
    else solveSubtypeNetwork (enhancedShapes s) p i

private theorem typed_closed_preserves_arc {n : Nat} (s : TypedClosedNetwork n)
    (A : checkAtomLinkSystem (enhancedAtoms s) = true) (B : checkSubtypeNetwork (enhancedShapes s) = true)
    (i j : Fin n) (linked : (i,j) ∈ (atomFlow (enhancedAtoms s)).link)
    (p : Polarity) (rel : MonoTy → Ty Empty p → Prop)
    (fromBottom : ∀ d, rel .never d) (towardTop : ∀ u, rel u .any)
    (first : rel (solveAtomLinkSystem (enhancedAtoms s) .producer i) (solveAtomLinkSystem (enhancedAtoms s) p j))
    (second : rel (solveSubtypeNetwork (enhancedShapes s) .producer i) (solveSubtypeNetwork (enhancedShapes s) p j)) :
    rel (solveTypedClosed s .producer i) (solveTypedClosed s p j) := by
  cases awake : fromLower (atomFlow (enhancedAtoms s)) i
  · have low : solveTypedClosed s .producer i = .never := by
      simp [solveTypedClosed,solveAtomLinkSystem,awake]
    rw [low]
    exact fromBottom _
  · have next := lower_flows_forward (atomFlow (enhancedAtoms s)) linked awake
    cases askedJ : towardUpper (atomFlow (enhancedAtoms s)) j
    · cases askedI : towardUpper (atomFlow (enhancedAtoms s)) i
      · simpa [solveTypedClosed,awake,next,askedI,askedJ] using second
      · have noLeft := typed_checks_separate s A B awake askedI
        have noRight : structuralTip s j = false := by
          cases status : structuralTip s j
          · rfl
          · obtain ⟨t,path,existsLeaf⟩ := (structural_tip_exact s j).mp status
            have prev := (structural_tip_exact s i).mpr ⟨t,.step linked path,existsLeaf⟩
            rw [noLeft] at prev
            cases prev
        rw [show solveTypedClosed s p j = .any by
          simp [solveTypedClosed,next,askedJ,shapes_without_reachable_hard s j noRight]]
        exact towardTop _
    · have askedI := upper_flows_backward (atomFlow (enhancedAtoms s)) linked askedJ
      simpa [solveTypedClosed,askedI,askedJ] using first

theorem solve_typed_closed_sound {n : Nat} (s : TypedClosedNetwork n)
    (ok : checkTypedClosed s = true) : TypedClosedSolution s (solveTypedClosed s) := by
  obtain ⟨yesA,yesB⟩ := Bool.and_eq_true_iff.mp ok
  have m := solve_atomic_links_sound (enhancedAtoms s) yesA
  have structural := solve_subtype_network_sound (enhancedShapes s) yesB
  let solved := solveTypedClosed s
  have coherent : Intro.Compatible solved := by
    intro i c k q
    unfold solved solveTypedClosed
    split
    · exact m.old.coherent i c k q
    · exact structural.coherence i c k q
  have lower : ∀ i p, p ∈ s.links.atomic.lower i → Accepts CastTable.empty p (solved .demand i) := by
    intro i p read
    unfold solved solveTypedClosed
    split
    · exact m.old.lower i p read
    · exact structural.lower i p read
  have upper : ∀ i t, t ∈ (enhancedAtoms s).atomic.upper i → Subtype (solved .producer i) t.ty := by
    intro i t read
    have asked := (toward_upper_exact (atomFlow (enhancedAtoms s)) i).mpr ⟨i,.reflexive i,t,read⟩
    simpa [solved,solveTypedClosed,asked] using m.old.upper i t read
  have shape : ∀ i d, d ∈ hasStructural s i → Accepts CastTable.empty (solved .producer i) d.ty := by
    intro i d read
    cases awake : fromLower (atomFlow (enhancedAtoms s)) i
    · simpa [solved,solveTypedClosed,solveAtomLinkSystem,awake] using Order.never_accepts_all_demands CastTable.empty d.ty
    · have existsShape := (structural_tip_exact s i).mpr ⟨i,.reflexive i,d,read⟩
      cases asked : towardUpper (atomFlow (enhancedAtoms s)) i
      · have ok := structural.hard i d.ty (List.mem_map.mpr ⟨d,read,rfl⟩)
        simpa [solved,solveTypedClosed,awake,asked] using ok
      · have impossible := typed_checks_separate s yesA yesB awake asked
        rw [impossible] at existsShape
        cases existsShape
  refine ⟨⟨⟨coherent,lower,?_,?_⟩,?_⟩,?_⟩
  · exact fun i t read => upper i t (List.mem_append_left _ read)
  · intro i j edge
    exact typed_closed_preserves_arc s yesA yesB i j (List.mem_append_left _ edge) .demand
      (Accepts CastTable.empty) (Order.never_accepts_all_demands _) (FunctionOrder.acceptsAny _)
      (m.old.edges i j edge) (structural.accepting i j edge)
  · intro i j edge
    exact typed_closed_preserves_arc s yesA yesB i j (List.mem_append_right _ edge) .producer
      Subtype Order.never_is_bottom (fun p => FunctionOrder.subtype_of_probes (any_included p))
      (m.ordered i j edge) (structural.subtyping i j edge)
  · intro i d included
    apply (split_closed_need_exact _ _).mpr
    refine ⟨?_,?_⟩
    · exact fun t used => upper i t (List.mem_append_right _ (List.mem_flatMap.mpr ⟨d,included,used⟩))
    · exact fun t used => shape i t (List.mem_flatMap.mpr ⟨d,included,used⟩)

theorem check_typed_closed_exact {n : Nat} (s : TypedClosedNetwork n) :
    checkTypedClosed s = true ↔ ∃ a : Assignment n, TypedClosedSolution s a := by
  constructor
  · exact fun h => ⟨_,solve_typed_closed_sound s h⟩
  · rintro ⟨a,model⟩
    have atomic : AtomLinkSolution (enhancedAtoms s) a := by
      refine ⟨⟨model.links.old.coherent,model.links.old.lower,?_,model.links.old.edges⟩,model.links.ordered⟩
      intro i t used
      rcases List.mem_append.mp used with annotated | fromHard
      · exact model.links.old.upper i t annotated
      · obtain ⟨d,issued,localNeed⟩ := List.mem_flatMap.mp fromHard
        exact ((split_closed_need_exact _ _).mp (model.hard i d issued)).1 t localNeed
    have shapes : SubtypeNetworkSolution (enhancedShapes s) a := by
      refine ⟨model.links.old.coherent,model.links.old.lower,?_,model.links.old.edges,model.links.ordered⟩
      intro i need used
      obtain ⟨shape,fromSet,rfl⟩ := List.mem_map.mp used
      obtain ⟨d,issued,found⟩ := List.mem_flatMap.mp fromSet
      exact ((split_closed_need_exact _ _).mp (model.hard i d issued)).2 shape found
    exact Bool.and_eq_true_iff.mpr ⟨(check_atom_link_system_exact _).mpr ⟨a,atomic⟩,
      (check_subtype_network_exact _).mpr ⟨a,shapes⟩⟩

#print axioms checkTypedClosed
#print axioms solveTypedClosed
#print axioms typed_checks_separate
#print axioms check_typed_closed_exact


/-- Encode all original rows without replacing the emitted result body.
The solver returns feasibility for this presentation, not a restricted
candidate scheme. -/
def typedClosedPacket {n : Nat} (s : TypedClosedNetwork n) (body : Ty (Fin n) .producer) : Scheme :=
  ⟨n,((atomicPacket s.links.atomic body).bounds ++
    (s.links.ordered.map (fun (i,j) => .subtype (.param i) (.param j)))) ++
    (List.finRange n).flatMap (fun i => (s.hard i).map
      (fun d => .accepts (.param i) (MonomorphicCtor.liftClosed d))),body⟩

theorem typed_closed_packet_models {n : Nat} (s : TypedClosedNetwork n)
    (body : Ty (Fin n) .producer) (a : Assignment n) :
    Model (facts (typedClosedPacket s body)) a ↔ TypedClosedSolution s a := by
  constructor
  · intro given
    obtain ⟨coherent,rows⟩ := (model_exact (typedClosedPacket s body) a).mp given
    have atom := (atomic_packet_model_exact s.links.atomic body a).mp
      ((model_exact (atomicPacket s.links.atomic body) a).mpr
      ⟨coherent,fun r used => rows r (List.mem_append_left _ (List.mem_append_left _ used))⟩)
    refine ⟨⟨atom,?_⟩,?_⟩
    · intro i j edge
      exact rows (.subtype (.param i) (.param j)) (List.mem_append_left _ (List.mem_append_right _
        (List.mem_map.mpr ⟨(i,j),edge,rfl⟩)))
    · intro i d found
      have content := rows (.accepts (.param i) (MonomorphicCtor.liftClosed d))
        (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨d,found,rfl⟩⟩))
      change Accepts CastTable.empty (a .producer i) ((MonomorphicCtor.liftClosed d).subst a) at content
      rw [MonomorphicCtor.subst_lift_closed] at content
      exact content
  · intro answer
    have core := ((model_exact (atomicPacket s.links.atomic body) a).mp
      ((atomic_packet_model_exact s.links.atomic body a).mpr answer.links.old)).2
    apply (model_exact (typedClosedPacket s body) a).mpr
    refine ⟨answer.links.old.coherent,?_⟩
    intro r used
    rcases List.mem_append.mp used with previous | new
    · rcases List.mem_append.mp previous with old | rank
      · exact core r old
      · obtain ⟨⟨i,j⟩,edge,rfl⟩ := List.mem_map.mp rank
        exact answer.links.ordered i j edge
    · obtain ⟨i,_,family⟩ := List.mem_flatMap.mp new
      obtain ⟨d,required,rfl⟩ := List.mem_map.mp family
      change Accepts CastTable.empty (a .producer i) ((MonomorphicCtor.liftClosed d).subst a)
      rw [MonomorphicCtor.subst_lift_closed]
      exact answer.hard i d required

theorem check_typed_closed_packet_exact {n : Nat} (s : TypedClosedNetwork n) (body : Ty (Fin n) .producer) :
    checkTypedClosed s = true ↔ ∃ t, (typedClosedPacket s body).Instance t := by
  constructor
  · intro okay
    have model := (typed_closed_packet_models s body _).mpr (solve_typed_closed_sound s okay)
    exact ⟨_,(instance_exact _ _).mpr ⟨solveTypedClosed s,model,rfl⟩⟩
  · rintro ⟨_,certificate⟩
    obtain ⟨a,checked,_⟩ := (instance_exact _ _).mp certificate
    exact (check_typed_closed_exact s).mpr ⟨a,(typed_closed_packet_models s body a).mp checked⟩

#print axioms typed_closed_packet_models
#print axioms check_typed_closed_packet_exact


/-- Allowing the producer to vary does not supply a least coherent
pair for an atomic-union upper. This rules out extending the earlier
two-sided shrink reconstruction just by choosing a cleverer producer. -/
theorem mixed_upper_has_no_demand_minimum_even_with_free_producer :
    ¬ ∃ (p : MonoTy) (d : Demand),
      Subtype p (.union .int .bool) ∧ ObsCoherent d p ∧
      ∀ (q : MonoTy) (e : Demand), Subtype q (.union .int .bool) →
        ObsCoherent e q → DemandContainment.Includes d e := by
  rintro ⟨p,d,typed,coherent,small⟩
  let upper : AtomUnionOrder.AtomTree := .fork (.atom .int) (.atom .bool)
  have intAllowed : Subtype (.int : MonoTy) (.union .int .bool) :=
    AtomUnionOrder.atom_member_subtype upper .int (by decide)
  have boolAllowed : Subtype (.bool : MonoTy) (.union .int .bool) :=
    AtomUnionOrder.atom_member_subtype upper .bool (by decide)
  have castWitness : Probe.holdsAt onlyIntToBool 0 (.union .int .bool : MonoTy) .bool :=
    (DemandContainment.union_probe _ _ _ _ _).mpr ⟨Or.inr ⟨rfl,rfl⟩,Or.inl rfl⟩
  have covers := subtype_keeps_head typed onlyIntToBool 0 .bool castWitness
  obtain ⟨h,reported,_⟩ := (demand_atomic_basis onlyIntToBool 0 d .bool).mp
    (coherent onlyIntToBool 0 .bool covers)
  have one := small .int .int intAllowed
    (fun c k q showInt => (head_polar_exact .int c k q).mp showInt) CastTable.empty 0 _ reported
  have two := small .bool .bool boolAllowed
    (fun c k q showBool => (head_polar_exact .bool c k q).mp showBool) CastTable.empty 0 _ reported
  have x := ((atom_probe_exact CastTable.empty 0 .demand .int h).mp one).resolve_right id
  have y := ((atom_probe_exact CastTable.empty 0 .demand .bool h).mp two).resolve_right id
  cases x.trans y.symm

#print axioms mixed_upper_has_no_demand_minimum_even_with_free_producer


/-- A read of a raw constraint row into the shared directed graph. Each
finite payload is exact after substitution, not a guessed witness. -/
private inductive ReadClosedRow (n : Nat) where
  | incoming (i : Fin n) (p : MonoTy)
  | required (i : Fin n) (d : Demand)
  | atomUpper (i : Fin n) (tree : AtomUnionOrder.AtomTree)
  | acceptsEdge (i j : Fin n)
  | orderEdge (i j : Fin n)
  | closedCheck (answer : Bool)

private def ReadClosedRow.holds {n : Nat} (a : Assignment n) : ReadClosedRow n → Prop
  | .incoming i p => Accepts CastTable.empty p (a .demand i)
  | .required i d => Accepts CastTable.empty (a .producer i) d
  | .atomUpper i t => Subtype (a .producer i) t.ty
  | .acceptsEdge i j => Accepts CastTable.empty (a .producer i) (a .demand j)
  | .orderEdge i j => Subtype (a .producer i) (a .producer j)
  | .closedCheck answer => answer = true

private def slotName {n : Nat} {p : Polarity} : Ty (Fin n) p → Option (Fin n)
  | .param i => some i
  | _ => none

private theorem slot_name_exact {n : Nat} {p : Polarity} {t : Ty (Fin n) p} {i : Fin n}
    (read : slotName t = some i) : t = .param i := by
  cases t <;> cases read <;> rfl

private def closedUpper {n : Nat} (i : Fin n) (target : MonoTy) : Option (ReadClosedRow n) :=
  match AtomUnionOrder.read target with
  | some tree => some (.atomUpper i tree)
  | none => (BoundlessLet.read target).map (fun ann => .required i (ann.toTy .demand))

private theorem read_closed_upper_exact {n : Nat} (a : Assignment n) (i : Fin n)
    (target : MonoTy) (row : ReadClosedRow n) (seen : closedUpper i target = some row) :
    row.holds a ↔ Subtype (a .producer i) target := by
  cases read : AtomUnionOrder.read target with
  | some tree =>
    have h : ReadClosedRow.atomUpper i tree = row := by simpa [closedUpper,read] using seen
    subst row
    rw [AtomUnionOrder.read_exact target tree read]
    rfl
  | none =>
    cases recognized : BoundlessLet.read target with
    | none => simp [closedUpper,read,recognized] at seen
    | some ann =>
      have h : ReadClosedRow.required i (ann.toTy .demand) = row := by
        simpa [closedUpper,read,recognized] using seen
      subst row
      rw [← BoundlessLet.reads_exact target ann recognized]
      exact (subtype_to_rigid_iff _ _).symm

private def readClosedRow {n : Nat} : Bound (Fin n) → Option (ReadClosedRow n)
  | .accepts p d =>
    match slotName p,slotName d with
    | some i,some j => some (.acceptsEdge i j)
    | some i,none => (CloseWrittenType.close d).map (ReadClosedRow.required i)
    | none,some i => (CloseWrittenType.close p).map (ReadClosedRow.incoming i)
    | none,none => do
      let sourceClosed ← CloseWrittenType.close p
      let targetClosed ← CloseWrittenType.close d
      some (.closedCheck (GroundCheck.accepts sourceClosed targetClosed))
  | .subtype p q =>
    match slotName p,slotName q with
    | some i,some j => some (.orderEdge i j)
    | some i,none => (CloseWrittenType.close q).bind (closedUpper i)
    | none,_ => do
      let sourceClosed ← CloseWrittenType.close p
      let targetClosed ← CloseWrittenType.close q
      some (.closedCheck (checkFast sourceClosed targetClosed))

private theorem read_closed_row_exact {n : Nat} (a : Assignment n) (original : Bound (Fin n))
    (row : ReadClosedRow n) (read : readClosedRow original = some row) :
    row.holds a ↔ Apply.Holds a original := by
  cases original with
  | accepts p d =>
    cases left : slotName p <;> cases right : slotName d
    · cases cP : CloseWrittenType.close p <;> cases cD : CloseWrittenType.close d <;>
        simp [readClosedRow,left,right,cP,cD] at read
      subst row
      change GroundCheck.accepts _ _ = true ↔ Accepts CastTable.empty (p.subst a) (d.subst a)
      rw [CloseWrittenType.closed_subst _ _ cP a,CloseWrittenType.closed_subst _ _ cD a]
      exact GroundCheck.accepts_iff _ _
    · rename_i i
      cases got : CloseWrittenType.close p <;> simp [readClosedRow,left,right,got] at read
      subst row
      rw [slot_name_exact right]
      change Accepts CastTable.empty _ (a .demand i) ↔ Accepts CastTable.empty (p.subst a) (a .demand i)
      rw [CloseWrittenType.closed_subst _ _ got a]
    · rename_i i
      cases got : CloseWrittenType.close d <;> simp [readClosedRow,left,right,got] at read
      subst row
      rw [slot_name_exact left]
      change Accepts CastTable.empty (a .producer i) _ ↔ Accepts CastTable.empty (a .producer i) (d.subst a)
      rw [CloseWrittenType.closed_subst _ _ got a]
    · simp [readClosedRow,left,right] at read
      subst row
      rw [slot_name_exact left,slot_name_exact right]
      rfl
  | subtype p q =>
    cases left : slotName p
    · cases cp : CloseWrittenType.close p <;> cases cq : CloseWrittenType.close q <;>
        simp [readClosedRow,left,cp,cq] at read
      rename_i sourceClosed targetClosed
      subst row
      change checkFast sourceClosed targetClosed = true ↔ Subtype (p.subst a) (q.subst a)
      rw [CloseWrittenType.closed_subst _ _ cp a,CloseWrittenType.closed_subst _ _ cq a]
      exact check_fast_exact _ _
    · rename_i i
      cases right : slotName q
      · cases found : CloseWrittenType.close q <;> simp [readClosedRow,left,right,found] at read
        rw [slot_name_exact left]
        change row.holds a ↔ Subtype (a .producer i) (q.subst a)
        rw [CloseWrittenType.closed_subst _ _ found a]
        exact read_closed_upper_exact _ _ _ _ read
      · simp [readClosedRow,left,right] at read
        subst row
        rw [slot_name_exact left,slot_name_exact right]
        rfl

#print axioms readClosedRow
#print axioms read_closed_row_exact


private def readAll {n : Nat} : List (Bound (Fin n)) → Option (List (ReadClosedRow n))
  | [] => some []
  | r::rest => do
    let here ← readClosedRow r
    let other ← readAll rest
    some (here::other)

private theorem read_all_iff {n : Nat} (a : Assignment n) (rows : List (Bound (Fin n)))
    (codes : List (ReadClosedRow n)) (read : readAll rows = some codes) :
    (∀ c ∈ codes, c.holds a) ↔ ∀ r ∈ rows, Apply.Holds a r := by
  induction rows generalizing codes with
  | nil =>
    have empty : [] = codes := Option.some.inj read
    subst codes
    simp
  | cons r tail ih =>
    cases one : readClosedRow r <;> cases rest : readAll tail <;> simp [readAll,one,rest] at read
    subst codes
    simp only [List.mem_cons,or_imp,forall_and,forall_eq]
    exact and_congr (read_closed_row_exact a _ _ one) (ih _ rest)

private def column {α : Type} {n : Nat} (codes : List (ReadClosedRow n))
    (view : ReadClosedRow n → Option (Fin n × α)) (j : Fin n) : List α :=
  codes.filterMap fun r => (view r).bind fun (i,x) => if i.val=j.val then some x else none

private theorem column_iff {α : Type} {n : Nat} (codes : List (ReadClosedRow n))
    (view : ReadClosedRow n → Option (Fin n × α)) (j : Fin n) (x : α) :
    x ∈ column codes view j ↔ ∃ r ∈ codes, view r = some (j,x) := by
  constructor
  · intro seen
    obtain ⟨r,inRows,compiled⟩ := List.mem_filterMap.mp seen
    cases found : view r with
    | none => simp [found] at compiled
    | some output =>
      rcases output with ⟨i,v⟩
      by_cases matched : i.val=j.val
      · have index : i=j := Fin.ext matched
        subst i
        have eq : v=x := by simpa [found] using compiled
        subst v
        exact ⟨r,inRows,found⟩
      · simp [found,matched] at compiled
  · rintro ⟨r,used,which⟩
    exact List.mem_filterMap.mpr ⟨r,used,by simp [which]⟩

private def fromIncoming {n : Nat} : ReadClosedRow n → Option (Fin n × MonoTy)
  | .incoming i p => some (i,p)
  | _ => none

private def fromRequired {n : Nat} : ReadClosedRow n → Option (Fin n × Demand)
  | .required i d => some (i,d)
  | _ => none

private def fromAtomicUpper {n : Nat} : ReadClosedRow n → Option (Fin n × AtomUnionOrder.AtomTree)
  | .atomUpper i t => some (i,t)
  | _ => none

private def fromAcceptEdge {n : Nat} : ReadClosedRow n → Option (Fin n × Fin n)
  | .acceptsEdge i j => some (i,j)
  | _ => none

private def fromOrderEdge {n : Nat} : ReadClosedRow n → Option (Fin n × Fin n)
  | .orderEdge i j => some (i,j)
  | _ => none

private def fromCode {n : Nat} (rows : List (ReadClosedRow n)) : TypedClosedNetwork n :=
  ⟨⟨⟨rows.filterMap fromAcceptEdge,column rows fromIncoming,column rows fromAtomicUpper⟩,
    rows.filterMap fromOrderEdge⟩,column rows fromRequired⟩

private def checksOkay {n : Nat} (rows : List (ReadClosedRow n)) : Bool :=
  rows.all fun r => match r with | .closedCheck b => b | _ => true

private theorem decoded_constraints_exact {n : Nat} (rows : List (ReadClosedRow n)) (a : Assignment n) :
    (Intro.Compatible a ∧ ∀ r ∈ rows, r.holds a) ↔ checksOkay rows = true ∧ TypedClosedSolution (fromCode rows) a := by
  constructor
  · rintro ⟨coh,takes⟩
    have constants : checksOkay rows = true := by
      apply List.all_eq_true.mpr
      intro r present
      cases r <;> first | rfl | exact takes _ present
    refine ⟨constants,⟨⟨⟨coh,?_,?_,?_⟩,?_⟩,?_⟩⟩
    · intro i p used
      obtain ⟨r,row,read⟩ := (column_iff _ _ _ _).mp used
      cases r <;> simp [fromIncoming] at read
      obtain ⟨rfl,rfl⟩ := read
      exact takes _ row
    · intro i t used
      obtain ⟨r,row,read⟩ := (column_iff _ _ _ _).mp used
      cases r <;> simp [fromAtomicUpper] at read
      obtain ⟨rfl,rfl⟩ := read
      exact takes _ row
    · intro i j used
      obtain ⟨r,row,read⟩ := List.mem_filterMap.mp used
      cases r <;> simp [fromAcceptEdge] at read
      obtain ⟨rfl,rfl⟩ := read
      exact takes _ row
    · intro i j used
      obtain ⟨r,row,read⟩ := List.mem_filterMap.mp used
      cases r <;> simp [fromOrderEdge] at read
      obtain ⟨rfl,rfl⟩ := read
      exact takes _ row
    · intro i d used
      obtain ⟨r,row,read⟩ := (column_iff _ _ _ _).mp used
      cases r <;> simp [fromRequired] at read
      obtain ⟨rfl,rfl⟩ := read
      exact takes _ row
  · rintro ⟨okay,solved⟩
    refine ⟨solved.links.old.coherent,?_⟩
    intro r used
    cases r with
    | incoming i p => exact solved.links.old.lower i p ((column_iff _ _ _ _).mpr ⟨_,used,rfl⟩)
    | required i d => exact solved.hard i d ((column_iff _ _ _ _).mpr ⟨_,used,rfl⟩)
    | atomUpper i t => exact solved.links.old.upper i t ((column_iff _ _ _ _).mpr ⟨_,used,rfl⟩)
    | acceptsEdge i j => exact solved.links.old.edges i j (List.mem_filterMap.mpr ⟨_,used,rfl⟩)
    | orderEdge i j => exact solved.links.ordered i j (List.mem_filterMap.mpr ⟨_,used,rfl⟩)
    | closedCheck b => exact List.all_eq_true.mp okay _ used

/-- Same finite solver on a raw Scheme rather than manually specified graph
data. A result is returned only when all original row meanings are read. -/
def checkWrittenClosedGraph (s : Scheme) : Option Bool :=
  (readAll s.bounds).map (fun rows => checksOkay rows && checkTypedClosed (fromCode rows))

theorem check_written_closed_graph_exact (s : Scheme) (answer : Bool)
    (computed : checkWrittenClosedGraph s = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  cases parsing : readAll s.bounds with
  | none => simp [checkWrittenClosedGraph,parsing] at computed
  | some rows =>
    have eq : (checksOkay rows && checkTypedClosed (fromCode rows)) = answer := by
      simpa [checkWrittenClosedGraph,parsing] using computed
    subst answer
    constructor
    · intro outcome
      obtain ⟨valid,passed⟩ := Bool.and_eq_true_iff.mp outcome
      obtain ⟨a,model⟩ := (check_typed_closed_exact _).mp passed
      have checked := (decoded_constraints_exact rows a).mpr ⟨valid,model⟩
      have full := (model_exact s a).mpr ⟨checked.1,(read_all_iff a _ _ parsing).mp checked.2⟩
      exact ⟨s.body.subst a,(instance_exact _ _).mpr ⟨a,full,rfl⟩⟩
    · rintro ⟨t,existing⟩
      obtain ⟨a,holds,_⟩ := (instance_exact _ _).mp existing
      obtain ⟨coh,checks⟩ := (model_exact s a).mp holds
      obtain ⟨closed,solves⟩ := (decoded_constraints_exact rows a).mp
        ⟨coh,(read_all_iff a _ _ parsing).mpr checks⟩
      exact Bool.and_eq_true_iff.mpr ⟨closed,(check_typed_closed_exact _).mpr ⟨a,solves⟩⟩

#print axioms checkWrittenClosedGraph
#print axioms check_written_closed_graph_exact


private def freezeOpenViews {n : Nat} (sel : Fin n → Bool) (base : Assignment n) :
    (p : Polarity) → Fin n → Ty (Fin n) p :=
  fun p i => if sel i then .param i else MonomorphicCtor.liftClosed (base p i)

private def mergeOutside {n : Nat} (sel : Fin n → Bool) (base inner : Assignment n) : Assignment n :=
  fun p i => if sel i then inner p i else base p i

private theorem substitute_frozen_exact {n : Nat} (sel : Fin n → Bool) (base inner : Assignment n)
    {p : Polarity} (t : Ty (Fin n) p) :
    (t.subst (freezeOpenViews sel base)).subst inner = t.subst (mergeOutside sel base inner) := by
  rw [Intro.subst_comp]
  apply congrArg (fun assign => t.subst assign)
  funext p i
  cases h : sel i <;> simp [freezeOpenViews,mergeOutside,h,Ty.subst,MonomorphicCtor.subst_lift_closed]

private def freezeWholeRow {n : Nat} (sel : Fin n → Bool) (base : Assignment n) :
    Bound (Fin n) → Bound (Fin n)
  | .accepts p d => .accepts (p.subst (freezeOpenViews sel base)) (d.subst (freezeOpenViews sel base))
  | .subtype p q => .subtype (p.subst (freezeOpenViews sel base)) (q.subst (freezeOpenViews sel base))

private theorem freeze_whole_row_exact {n : Nat} (sel : Fin n → Bool) (base inner : Assignment n)
    (row : Bound (Fin n)) :
    Apply.Holds inner (freezeWholeRow sel base row) ↔ Apply.Holds (mergeOutside sel base inner) row := by
  cases row <;> simp [freezeWholeRow,Apply.Holds,substitute_frozen_exact]

/-- Fix exterior views by substitution, without changing the remaining
order/acceptance relations or taking a minimum for a non-rigid upper. -/
abbrev externallyFixed (s : Scheme) (sel : Fin s.parameters → Bool) (base : Assignment s.parameters) :
    Scheme :=
  ⟨s.parameters,s.bounds.map (freezeWholeRow sel base),s.body.subst (freezeOpenViews sel base)⟩

theorem externally_fixed_instance_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters) (outside : OutsideCoherent sel base) (t : MonoTy) :
    (externallyFixed s sel base).Instance t ↔ ∃ a : Assignment s.parameters,
      keepsOutside sel base a ∧ Model (facts s) a ∧ s.body.subst a = t := by
  constructor
  · intro solved
    obtain ⟨a,checked,result⟩ := (instance_exact _ _).mp solved
    obtain ⟨cohere,all⟩ := (model_exact (externallyFixed s sel base) a).mp checked
    let restored := mergeOutside sel base a
    refine ⟨restored,?_,(model_exact s restored).mpr ⟨?_,?_⟩,?_⟩
    · intro p i notChosen
      simp [restored,mergeOutside,notChosen]
    · intro i c k q shown
      cases h : sel i
      · simpa [restored,mergeOutside,h] using (outside i h c k q (by simpa [restored,mergeOutside,h] using shown))
      · simpa [restored,mergeOutside,h] using (cohere i c k q (by simpa [restored,mergeOutside,h] using shown))
    · intro r used
      exact (freeze_whole_row_exact sel base a r).mp
        (all _ (List.mem_map.mpr ⟨r,used,rfl⟩))
    · exact (substitute_frozen_exact sel base a s.body).symm.trans result
  · rintro ⟨a,kept,valid,body⟩
    have same : mergeOutside sel base a = a := by
      funext p i
      cases h : sel i
      · simpa [mergeOutside,h] using (kept p i h).symm
      · simp [mergeOutside,h]
    obtain ⟨cohere,all⟩ := (model_exact s a).mp valid
    apply (instance_exact _ _).mpr
    refine ⟨a,(model_exact (externallyFixed s sel base) a).mpr ⟨cohere,?_⟩,?_⟩
    · intro compiled found
      obtain ⟨r,used,rfl⟩ := List.mem_map.mp found
      exact (freeze_whole_row_exact sel base a r).mpr (same.symm ▸ all r used)
    · exact (substitute_frozen_exact sel base a s.body).trans (same.symm ▸ body)

def checkWrittenFibre (s : Scheme) (sel : Fin s.parameters → Bool) (base : Assignment s.parameters) : Option Bool :=
  checkWrittenClosedGraph (externallyFixed s sel base)

theorem check_written_fibre_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters) (outside : OutsideCoherent sel base)
    (answer : Bool) (found : checkWrittenFibre s sel base = some answer) :
    answer = true ↔ ∃ a : Assignment s.parameters, keepsOutside sel base a ∧ Model (facts s) a := by
  rw [check_written_closed_graph_exact (externallyFixed s sel base) answer found]
  constructor
  · rintro ⟨t,solved⟩
    obtain ⟨a,kept,model,_⟩ := (externally_fixed_instance_exact s sel base outside t).mp solved
    exact ⟨a,kept,model⟩
  · rintro ⟨a,kept,model⟩
    exact ⟨_,(externally_fixed_instance_exact s sel base outside (s.body.subst a)).mpr ⟨a,kept,model,rfl⟩⟩

#print axioms externally_fixed_instance_exact
#print axioms checkWrittenFibre
#print axioms check_written_fibre_exact

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

/-- Observable *output* movement. A call is always tested on bottom; no
assumption is made about the variables in its contravariant input. -/
inductive OutputStep where
  | field (label : Nat)
  | result
  deriving DecidableEq

abbrev OutputPath := List OutputStep

def outputProbe : OutputPath → Probe → Probe
  | [],q => q
  | .field l :: tail,q => .field l (outputProbe tail q)
  | .result :: tail,q => .call .never (outputProbe tail q)

private def prependStep {n : Nat} (s : OutputStep) :
    List (OutputPath × Fin n) → List (OutputPath × Fin n) :=
  List.map fun (path,j) => (s :: path,j)

/- Read all written output paths to a variable, splitting demand
intersections and respecting first-visible record fields. The producer
union case is not split: it would lose the other branch's obligation. -/
mutual
  def outputLinks {n : Nat} {p : Polarity} :
      Ty (Fin n) p → List (OutputPath × Fin n)
    | .param j => [([],j)]
    | .inter x y => outputLinks x ++ outputLinks y
    | .arrow _ o => prependStep .result (outputLinks o)
    | .record fields => outputRowLinks [] fields
    | _ => []

  private def outputRowLinks {n : Nat} {p : Polarity} (seen : List Nat) :
      RecordTy (Fin n) p → List (OutputPath × Fin n)
    | .nil => []
    | .cons label value rest =>
      if label ∈ seen then outputRowLinks seen rest
      else prependStep (.field label) (outputLinks value) ++ outputRowLinks (label::seen) rest
end

private theorem prepend_step_read {n : Nat} {s : OutputStep}
    {links : List (OutputPath × Fin n)} {path : OutputPath} {j : Fin n}
    (found : (path,j) ∈ prependStep s links) :
    ∃ tail, (tail,j) ∈ links ∧ path = s::tail := by
  obtain ⟨⟨tail,i⟩,used,eq⟩ := List.mem_map.mp found
  simp only [Prod.mk.injEq] at eq
  obtain ⟨rfl,rfl⟩ := eq
  exact ⟨tail,used,rfl⟩

private def OutputTypeSound {n : Nat} (a : Assignment n) (p : Polarity) (t : Ty (Fin n) p) :=
  ∀ (path : OutputPath) (j : Fin n), (path,j) ∈ outputLinks t →
    ∀ (k : Nat) (q : Probe), Probe.holdsAt CastTable.empty k (a p j) q →
      Probe.holdsAt CastTable.empty k (t.subst a) (outputProbe path q)

private def OutputRowSound {n : Nat} (a : Assignment n) (p : Polarity) (fields : RecordTy (Fin n) p) :=
  ∀ (seen : List Nat) (path : OutputPath) (j : Fin n), (path,j) ∈ outputRowLinks seen fields →
    ∀ (k : Nat) (q : Probe), Probe.holdsAt CastTable.empty k (a p j) q →
      ∃ label tail value, path = .field label :: tail ∧ label ∉ seen ∧
        CastExtension.fieldAt (fields.subst a) label = some value ∧
        Probe.holdsAt CastTable.empty k value (outputProbe tail q)

theorem output_links_sound {n : Nat} (a : Assignment n) {p : Polarity}
    (t : Ty (Fin n) p) {path : OutputPath} {j : Fin n}
    (read : (path,j) ∈ outputLinks t) (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k (a p j) q →
      Probe.holdsAt CastTable.empty k (t.subst a) (outputProbe path q) := by
  have all : OutputTypeSound a p t := by
    apply Ty.rec (motive_1 := OutputTypeSound a) (motive_2 := OutputRowSound a) (t := t)
    case param =>
      intro p i path j read k q obs
      simp only [outputLinks,List.mem_singleton,Prod.mk.injEq] at read
      obtain ⟨rfl,rfl⟩ := read
      exact obs
    case inter =>
      intro l r ihL ihR path j read k q ready
      rcases List.mem_append.mp read with seen | seen
      · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inl (ihL _ _ seen k q ready))
      · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inr (ihR _ _ seen k q ready))
    case arrow =>
      intro p arg out _ ih path j read k q ready
      obtain ⟨tail,used,rfl⟩ := prepend_step_read read
      have h := ih _ _ used k q ready
      cases k with
      | zero => exact ⟨True.intro,h⟩
      | succ k => exact ⟨fun probe _ => FunctionOrder.neverProbe _ _ probe,h⟩
    case record =>
      intro p fields ih path j read k q ready
      obtain ⟨label,tail,value,rfl,_,loc,accepted⟩ := ih [] path j read k q ready
      exact (CastExtension.holds_field _ _ _ _ _).mpr ⟨value,loc,accepted⟩
    case nil =>
      intro p seen path j read
      cases read
    case cons =>
      intro p l t rest ihT ihR seen path j read k q ready
      by_cases used : l ∈ seen
      · have nxt : (path,j) ∈ outputRowLinks seen rest := by
          simpa [outputRowLinks,used] using read
        obtain ⟨label,tail,value,rfl,notSeen,loc,pass⟩ := ihR seen path j nxt k q ready
        have apart : l ≠ label := fun eq => notSeen (eq ▸ used)
        exact ⟨label,tail,value,rfl,notSeen,by simpa [RecordTy.subst,CastExtension.fieldAt,apart] using loc,pass⟩
      · have options : (path,j) ∈ prependStep (.field l) (outputLinks t) ∨
              (path,j) ∈ outputRowLinks (l::seen) rest := by
          simpa [outputRowLinks,used] using read
        rcases options with front | back
        · obtain ⟨tail,found,rfl⟩ := prepend_step_read front
          exact ⟨l,tail,t.subst a,rfl,used,by simp [RecordTy.subst,CastExtension.fieldAt],
            ihT _ _ found k q ready⟩
        · obtain ⟨label,tail,value,rfl,notSeen,loc,pass⟩ := ihR (l::seen) path j back k q ready
          have apart : l ≠ label := fun eq => notSeen (by simp [eq])
          exact ⟨label,tail,value,rfl,fun h => notSeen (List.mem_cons_of_mem _ h),
            by simpa [RecordTy.subst,CastExtension.fieldAt,apart] using loc,pass⟩
    all_goals simp [OutputTypeSound,outputLinks]
  exact all path j read k q

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

def projectOutput (p : MonoTy) : OutputStep → Option MonoTy
  | .field label => producerField p label
  | .result => (callProfile p).map CallProfile.output

def walkOutput (p : MonoTy) : OutputPath → Option MonoTy
  | [] => some p
  | x::rest => (projectOutput p x).bind fun child => walkOutput child rest

private theorem output_probe_append (l r : OutputPath) (q : Probe) :
    outputProbe (l ++ r) q = outputProbe l (outputProbe r q) := by
  induction l with
  | nil => rfl
  | cons x l ih => cases x <;> simp [outputProbe,ih]

private theorem output_step_exact (c : CastTable) (k : Nat) (p : MonoTy)
    (s : OutputStep) (q : Probe) :
    Probe.holdsAt c k p (outputProbe [s] q) ↔
      ∃ child, projectOutput p s = some child ∧ Probe.holdsAt c k child q := by
  cases s with
  | field label =>
    rw [outputProbe,outputProbe,producer_field_exact]
    cases h : producerField p label with
    | none => change False ↔ _; simp [projectOutput,h]
    | some child => change Probe.holdsAt c k child q ↔ _; simp [projectOutput,h]
  | result =>
    rw [outputProbe,outputProbe,call_profile_exact]
    constructor
    · rintro ⟨profile,whereRead,_,result⟩
      exact ⟨_,by simp [projectOutput,whereRead],result⟩
    · rintro ⟨child,read,result⟩
      cases found : callProfile p with
      | none => simp [projectOutput,found] at read
      | some profile =>
        have equal : profile.output = child := by simpa [projectOutput,found] using read
        subst child
        refine ⟨profile,rfl,?_,result⟩
        cases k with
        | zero => exact True.intro
        | succ k => exact fun test _ => FunctionOrder.neverProbe _ _ test

theorem walk_output_exact (c : CastTable) (k : Nat) (p : MonoTy)
    (path : OutputPath) (q : Probe) :
    Probe.holdsAt c k p (outputProbe path q) ↔
      ∃ child, walkOutput p path = some child ∧ Probe.holdsAt c k child q := by
  induction path generalizing p with
  | nil => simp [outputProbe,walkOutput]
  | cons s tail ih =>
    change Probe.holdsAt c k p (outputProbe ([s] ++ tail) q) ↔ _
    rw [output_probe_append,output_step_exact]
    cases read : projectOutput p s with
    | none => simp [walkOutput,read]
    | some child => simpa [walkOutput,read] using (ih child)

def outputTester : OutputPath → Demand
  | [] => .any
  | .field label::rest => .record (.cons label (outputTester rest) .nil)
  | .result::rest => .arrow .never (outputTester rest)

/-- Each output path is in fact expressible by a whole closed demand
at the empty table. This justifies transporting paths along full
subtype rows, which do not in general transport individual probes. -/
theorem output_tester_exact (p : MonoTy) (path : OutputPath) :
    Accepts CastTable.empty p (outputTester path) ↔ (walkOutput p path).isSome = true := by
  induction path generalizing p with
  | nil => exact ⟨fun _ => rfl,fun _ => FunctionOrder.acceptsAny _ _⟩
  | cons s rest ih =>
    cases s with
    | field label =>
      rw [outputTester,producer_field_acceptance]
      cases read : producerField p label with
      | none => change False ↔ _; simp [read,walkOutput,projectOutput]
      | some child =>
        change Accepts CastTable.empty child (outputTester rest) ↔ _
        simpa [read,walkOutput,projectOutput] using ih child
    | result =>
      refine (call_profile_accepts_empty p .never (outputTester rest)).trans ?_
      cases read : callProfile p with
      | none => simp [read,walkOutput,projectOutput]
      | some profile =>
        simpa [read,walkOutput,projectOutput,Order.never_accepts_all_demands] using ih profile.output

theorem path_probe_iff_tester (p : MonoTy) (path : OutputPath) :
    Probe.holdsAt CastTable.empty 0 p (outputProbe path .trivial) ↔
      Accepts CastTable.empty p (outputTester path) := by
  rw [walk_output_exact,output_tester_exact]
  cases h : walkOutput p path with
  | none => simp
  | some child => simp [CastExtension.triv]

private theorem step_out_progress (p : MonoTy) (s : OutputStep) (q : MonoTy)
    (read : projectOutput p s = some q) :
    observerHeight q < observerHeight p ∨ producerHeads p = some [] ∧ observerHeight q = 0 := by
  cases s with
  | field l => exact field_height_progress p l q read
  | result =>
    cases found : callProfile p with
    | none => simp [projectOutput,found] at read
    | some shape =>
      have eq : shape.output = q := by simpa [projectOutput,found] using read
      subst q
      exact call_height_progress p shape found

private theorem walk_out_height_le (p : MonoTy) (path : OutputPath) (q : MonoTy)
    (read : walkOutput p path = some q) :
    observerHeight q ≤ observerHeight p := by
  induction path generalizing p with
  | nil =>
    have same : p = q := Option.some.inj read
    subst q
    exact Nat.le_refl _
  | cons s rest ih =>
    cases step : projectOutput p s with
    | none => simp [walkOutput,step] at read
    | some child =>
      have sub := ih child (by simpa [walkOutput,step] using read)
      rcases step_out_progress p s child step with lower | ⟨_,zero⟩
      · exact Nat.le_trans sub (Nat.le_of_lt lower)
      · exact Nat.le_trans sub (by simp [zero])

theorem walk_out_descends (p : MonoTy) (path : OutputPath) (q : MonoTy)
    (nonempty : path ≠ []) (live : producerHeads p ≠ some [])
    (read : walkOutput p path = some q) :
    observerHeight q < observerHeight p := by
  cases path with
  | nil => exact False.elim (nonempty rfl)
  | cons s tail =>
    cases step : projectOutput p s with
    | none => simp [walkOutput,step] at read
    | some child =>
      have sub := walk_out_height_le child tail q (by simpa [walkOutput,step] using read)
      apply Nat.lt_of_le_of_lt sub
      exact (step_out_progress p s child step).resolve_right fun h => live h.1

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

structure OutputClause (n : Nat) where
  source : Ty (Fin n) .producer
  path : OutputPath
  next : Fin n

private def readOutput {n : Nat} {p : Polarity} (src : Ty (Fin n) .producer)
    (target : Ty (Fin n) p) : List (OutputClause n) :=
  (outputLinks target).map fun (path,j) => ⟨src,path,j⟩

def outputClauses {n : Nat} : Fact n → List (OutputClause n)
  | .accepts p d => readOutput p d
  | .below p q | .emptyBelow p q => readOutput p q
  | _ => []

private def Visible (p : MonoTy) (path : OutputPath) : Prop :=
  Probe.holdsAt CastTable.empty 0 p (outputProbe path .trivial)

private theorem empty_moves_paths {p q : MonoTy}
    (sub : ∀ d, Accepts CastTable.empty q d → Accepts CastTable.empty p d)
    {path : OutputPath} (has : Visible q path) :
    Visible p path :=
  (path_probe_iff_tester _ _).mpr (sub _ ((path_probe_iff_tester _ _).mp has))

private theorem read_output_used {n : Nat} {p : Polarity} {src : Ty (Fin n) .producer}
    {target : Ty (Fin n) p} {cl : OutputClause n} (read : cl ∈ readOutput src target) :
    cl.source = src ∧ (cl.path,cl.next) ∈ outputLinks target := by
  obtain ⟨⟨path,j⟩,found,rfl⟩ := List.mem_map.mp read
  exact ⟨rfl,found⟩

/-- A path carries every further output path back along its constraint.
An order edge is used only through its exact, expressible closed test. -/
theorem output_clause_sound {n : Nat} (a : Assignment n) (coherent : Intro.Compatible a)
    {f : Fact n} (valid : f.holds a) {cl : OutputClause n}
    (read : cl ∈ outputClauses f) (trail : OutputPath)
    (vis : Visible (a .producer cl.next) trail) :
    Visible (cl.source.subst a) (cl.path ++ trail) := by
  cases f with
  | accepts p d =>
    obtain ⟨same,link⟩ := read_output_used read
    have next := output_links_sound a d link 0 (outputProbe trail .trivial)
      (coherent _ CastTable.empty 0 _ vis)
    unfold Visible
    rw [same,output_probe_append]
    exact valid 0 _ next
  | below p q =>
    obtain ⟨same,link⟩ := read_output_used read
    rw [same]
    apply empty_moves_paths (valid CastTable.empty)
    unfold Visible
    rw [output_probe_append]
    exact output_links_sound a q link 0 _ vis
  | emptyBelow p q =>
    obtain ⟨same,link⟩ := read_output_used read
    rw [same]
    apply empty_moves_paths valid
    unfold Visible
    rw [output_probe_append]
    exact output_links_sound a q link 0 _ vis
  | _ => cases read

structure OutputArc (n : Nat) where
  origin : Fin n
  path : OutputPath
  next : Fin n
  deriving DecidableEq

private def clauseArc {n : Nat} (cl : OutputClause n) : Option (OutputArc n) :=
  match cl.source with
  | .param i => some ⟨i,cl.path,cl.next⟩
  | _ => none

def outputArcs {n : Nat} (rows : List (Fact n)) : List (OutputArc n) :=
  (rows.flatMap outputClauses).filterMap clauseArc

private theorem output_arcs_hold {n : Nat} {rows : List (Fact n)} (a : Assignment n)
    (coherent : Intro.Compatible a) (model : Model rows a)
    {arc : OutputArc n} (used : arc ∈ outputArcs rows) (trail : OutputPath)
    (observes : Visible (a .producer arc.next) trail) :
    Visible (a .producer arc.origin) (arc.path ++ trail) := by
  obtain ⟨cl,whereUsed,read⟩ := List.mem_filterMap.mp used
  obtain ⟨f,hasF,inClause⟩ := List.mem_flatMap.mp whereUsed
  have whole := output_clause_sound a coherent (model f hasF) inClause trail
  cases cl with
  | mk lhs path next =>
    cases lhs <;> simp [clauseArc] at read
    cases read
    exact whole observes

private def nilArcs {n : Nat} (arcs : List (OutputArc n)) : List (Fin n × Fin n) :=
  arcs.filterMap fun a => if a.path.isEmpty then some (a.origin,a.next) else none

private theorem nil_arcs_exact {n : Nat} (arcs : List (OutputArc n)) (i j : Fin n) :
    (i,j) ∈ nilArcs arcs ↔ ⟨i,[],j⟩ ∈ arcs := by
  constructor
  · intro yes
    obtain ⟨⟨l,p,r⟩,used,read⟩ := List.mem_filterMap.mp yes
    cases p with
    | nil =>
      have same : l=i ∧ r=j := by simpa using read
      obtain ⟨rfl,rfl⟩ := same
      exact used
    | cons h t => simp at read
  · intro yes
    exact List.mem_filterMap.mpr ⟨⟨i,[],j⟩,yes,rfl⟩

/-- Positive arcs out of a vertex after its finite zero-path closure.
Compute the set of slot indices once per vertex, not once per outgoing row. -/
private def advancing {n : Nat} (arcs : List (OutputArc n)) (i : Fin n) : List (OutputArc n) :=
  let forward := (List.finRange n).filter (networkReach (nilArcs arcs) i)
  arcs.filter fun a => !a.path.isEmpty && (forward.any fun i => i.val == a.origin.val)

private theorem advancing_exact {n : Nat} (arcs : List (OutputArc n))
    (i : Fin n) (a : OutputArc n) :
    a ∈ advancing arcs i ↔ a ∈ arcs ∧ a.path ≠ [] ∧
      DirectReaches (fun x y => ⟨x,[],y⟩ ∈ arcs) i a.origin := by
  have eqPred : (fun x y => (x,y) ∈ nilArcs arcs) =
      (fun x y => (⟨x,[],y⟩ : OutputArc n) ∈ arcs) := by
    funext x y
    exact propext (nil_arcs_exact arcs x y)
  simp [advancing,Bool.and_eq_true,List.mem_filter,network_reach_exact,eqPred]
  intro _ _
  exact ⟨fun ⟨j,seen,eq⟩ => (Fin.ext eq : j = a.origin) ▸ seen, fun sees => ⟨a.origin,sees,rfl⟩⟩

inductive OutputTrace {n : Nat} (arcs : List (OutputArc n)) : Fin n → OutputPath → Prop
  | stop (i : Fin n) : OutputTrace arcs i []
  | go {i : Fin n} {a : OutputArc n} {rest : OutputPath} :
      a ∈ advancing arcs i → OutputTrace arcs a.next rest →
      OutputTrace arcs i (a.path ++ rest)

private theorem nil_chain_moves {n : Nat} {rows : List (Fact n)} (a : Assignment n)
    (coherent : Intro.Compatible a) (model : Model rows a) {i j : Fin n}
    (along : DirectReaches (fun x y => ⟨x,[],y⟩ ∈ outputArcs rows) i j)
    (trail : OutputPath) (last : Visible (a .producer j) trail) :
    Visible (a .producer i) trail := by
  induction along with
  | reflexive _ => exact last
  | step edge _ ih => exact output_arcs_hold a coherent model edge trail (ih last)

theorem output_trace_obligatory {n : Nat} {rows : List (Fact n)} (a : Assignment n)
    (coherent : Intro.Compatible a) (model : Model rows a)
    {i : Fin n} {path : OutputPath} (trace : OutputTrace (outputArcs rows) i path) :
    Visible (a .producer i) path := by
  induction trace with
  | stop i => exact CastExtension.triv _ _ _
  | go lead _ ih =>
    have arc := (advancing_exact _ _ _).mp lead
    exact nil_chain_moves a coherent model arc.2.2 _
      (output_arcs_hold a coherent model arc.1 _ ih)

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private theorem walk_output_append (p : MonoTy) (l r : OutputPath) :
    walkOutput p (l ++ r) = (walkOutput p l).bind (fun child => walkOutput child r) := by
  induction l generalizing p with
  | nil => rfl
  | cons step rest ih =>
    cases h : projectOutput p step <;> simp [walkOutput,h,ih]

private theorem visible_walk_iff (p : MonoTy) (path : OutputPath) :
    Visible p path ↔ (walkOutput p path).isSome = true := by
  unfold Visible
  rw [walk_output_exact]
  cases h : walkOutput p path <;> simp [CastExtension.triv]

private def checkOutputAt {n : Nat} (nextEdges : Fin n → List (OutputArc n)) :
    Nat → Fin n → MonoTy → Bool
  | 0,_,_ => false
  | fuel+1,i,p =>
    if producerHeads p = some [] then true
    else (nextEdges i).all fun arc =>
      match walkOutput p arc.path with
      | none => false
      | some q => checkOutputAt nextEdges fuel arc.next q

private theorem check_output_at_exact {n : Nat} (arcs : List (OutputArc n))
    (fuel : Nat) (i : Fin n) (p : MonoTy) (size : observerHeight p < fuel) :
    checkOutputAt (advancing arcs) fuel i p = true ↔
      ∀ path, OutputTrace arcs i path → Visible p path := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    by_cases bottom : producerHeads p = some []
    · simp only [checkOutputAt,bottom,↓reduceIte,true_iff]
      exact fun _ _ => bottom_profile_observes _ bottom _ _ _
    · simp only [checkOutputAt,bottom,↓reduceIte,List.all_eq_true]
      constructor
      · intro edges path trace
        cases trace with
        | stop _ => exact CastExtension.triv _ _ _
        | @go idx arc trail active rest =>
          have edge := (advancing_exact _ _ _).mp active
          have localCheck := edges _ active
          cases projected : walkOutput p arc.path with
          | none => simp [projected] at localCheck
          | some child =>
            have lt := walk_out_descends p _ child edge.2.1 bottom projected
            have yes := (ih _ _ (Nat.lt_of_lt_of_le lt (Nat.le_of_lt_succ size))).mp
              (by simpa [projected] using localCheck) _ rest
            apply (visible_walk_iff _ _).mpr
            rw [walk_output_append,projected]
            exact (visible_walk_iff _ _).mp yes
      · intro runs arc active
        have first := runs _ (.go active (.stop arc.next))
        have pathWorks : (walkOutput p arc.path).isSome = true := by
          simpa using (visible_walk_iff _ _).mp first
        cases projected : walkOutput p arc.path with
        | none => simp [projected] at pathWorks
        | some child =>
          have strict := walk_out_descends p _ child ((advancing_exact _ _ _).mp active).2.1 bottom projected
          change checkOutputAt (advancing arcs) fuel arc.next child = true
          apply (ih _ _ (Nat.lt_of_lt_of_le strict (Nat.le_of_lt_succ size))).mpr
          intro path trail
          have all := (visible_walk_iff _ _).mp (runs _ (.go active trail))
          apply (visible_walk_iff _ _).mpr
          simpa [walk_output_append,projected] using all

/-- Decide *all* observable paths implied by this graph against a single
closed source. The bound is the exact structural descent rank of the
source, not a guessed number of graph iterations. Bottom is a sink in
which every output path, including arbitrarily long ones, succeeds. -/
def checkOutput {n : Nat} (arcs : List (OutputArc n)) (i : Fin n) (p : MonoTy) : Bool :=
  checkOutputAt (advancing arcs) (observerHeight p + 1) i p

theorem check_output_exact {n : Nat} (arcs : List (OutputArc n)) (i : Fin n) (p : MonoTy) :
    checkOutput arcs i p = true ↔ ∀ path, OutputTrace arcs i path → Visible p path :=
  check_output_at_exact arcs _ i p (Nat.lt_succ_self _)

private def capChecks {n : Nat} (arcs : List (OutputArc n)) (cl : OutputClause n) : Bool :=
  match CloseWrittenType.close cl.source with
  | none => true
  | some source =>
    match walkOutput source cl.path with
    | none => false
    | some child => checkOutput arcs cl.next child

private theorem cap_checks_sound {n : Nat} {rows : List (Fact n)}
    (a : Assignment n) (coherent : Intro.Compatible a) (model : Model rows a)
    {f : Fact n} (found : f ∈ rows) {cl : OutputClause n} (used : cl ∈ outputClauses f) :
    capChecks (outputArcs rows) cl = true := by
  unfold capChecks
  cases frozen : CloseWrittenType.close cl.source with
  | none => rfl
  | some source =>
    have all (path : OutputPath) (trace : OutputTrace (outputArcs rows) cl.next path) :
        Visible source (cl.path ++ path) := by
      rw [← CloseWrittenType.closed_subst _ _ frozen a]
      exact output_clause_sound a coherent (model f found) used path
        (output_trace_obligatory a coherent model trace)
    have pathKnown : (walkOutput source cl.path).isSome = true := by
      simpa using (visible_walk_iff _ _).mp (all [] (.stop cl.next))
    cases walk : walkOutput source cl.path with
    | none => simp [walk] at pathKnown
    | some child =>
      simp only [walk]
      apply (check_output_exact _ _ _).mpr
      intro path trace
      apply (visible_walk_iff _ _).mpr
      simpa [walk_output_append,walk] using (visible_walk_iff _ _).mp (all path trace)

/-- Finite cap criterion over original or propagated signed rows.
Passing certifies only the output-path projection, not a model. -/
def outputChecks {n : Nat} (rows : List (Fact n)) : Bool :=
  (rows.flatMap outputClauses).all (capChecks (outputArcs rows))

theorem output_checks_necessary {n : Nat} {rows : List (Fact n)} (a : Assignment n)
    (coherent : Intro.Compatible a) (model : Model rows a) :
    outputChecks rows = true := by
  apply List.all_eq_true.mpr
  intro cl inTable
  obtain ⟨f,there,used⟩ := List.mem_flatMap.mp inTable
  exact cap_checks_sound a coherent model there used

def detectsOutputConflict (s : Scheme) : Bool := !(outputChecks (facts s))

theorem detects_output_conflict_sound (s : Scheme)
    (hit : detectsOutputConflict s = true) (t : MonoTy) : ¬ s.Instance t := by
  intro present
  obtain ⟨a,model,_⟩ := (instance_exact _ _).mp present
  have required := output_checks_necessary a ((model_exact _ _).mp model).1 model
  simp [detectsOutputConflict,required] at hit

def detectsSaturatedOutputConflict (s : Scheme) : Bool := !(outputChecks (saturate s))

theorem detects_saturated_output_conflict_sound (s : Scheme)
    (hit : detectsSaturatedOutputConflict s = true) (t : MonoTy) : ¬ s.Instance t := by
  intro present
  obtain ⟨a,model,_⟩ := (saturate_instance_exact _ _).mp present
  have required := output_checks_necessary a
    ((model_exact _ _).mp ((saturate_model_exact _ _).mp model)).1 model
  simp [detectsSaturatedOutputConflict,required] at hit

#print axioms checkOutput
#print axioms check_output_exact
#print axioms detectsOutputConflict
#print axioms detects_output_conflict_sound
#print axioms detects_saturated_output_conflict_sound

end Yulang.Goal.ConstraintLanguage

namespace Yulang.Goal.ConstraintLanguage

/-- Relational path readback, before the zero-edge closure. -/
inductive OutputWalk {n : Nat} (arcs : List (OutputArc n)) :
    Fin n → OutputPath → Fin n → Prop
  | done (i : Fin n) : OutputWalk arcs i [] i
  | step {a : OutputArc n} {path : OutputPath} {j : Fin n} :
    a ∈ arcs → OutputWalk arcs a.next path j →
    OutputWalk arcs a.origin (a.path ++ path) j

private theorem output_walk_cat {n : Nat} {arcs : List (OutputArc n)}
    {i j k : Fin n} {front back : OutputPath}
    (left : OutputWalk arcs i front j) (right : OutputWalk arcs j back k) :
    OutputWalk arcs i (front ++ back) k := by
  induction left with
  | done _ => exact right
  | step here _ ih =>
    simpa [List.append_assoc] using OutputWalk.step here (ih right)

private theorem output_nil_walk {n : Nat} {arcs : List (OutputArc n)} {i j : Fin n}
    (closure : DirectReaches (fun a b => ⟨a,[],b⟩ ∈ arcs) i j) :
    OutputWalk arcs i [] j := by
  induction closure with
  | reflexive _ => exact .done _
  | step seen _ ih => exact .step seen ih

private theorem output_reach_append {n : Nat} {edge : Fin n → Fin n → Prop} {i j k : Fin n}
    (l : DirectReaches edge i j) (r : DirectReaches edge j k) : DirectReaches edge i k := by
  induction l with
  | reflexive _ => exact r
  | step e _ ih => exact .step e (ih r)

private theorem zero_front_trace {n : Nat} {arcs : List (OutputArc n)} {i j : Fin n}
    {path : OutputPath} (front : DirectReaches (fun a b => ⟨a,[],b⟩ ∈ arcs) i j)
    (rest : OutputTrace arcs j path) : OutputTrace arcs i path := by
  cases rest with
  | stop _ => exact .stop i
  | go advance tail =>
    have ⟨edge,nonempty,reach⟩ := (advancing_exact _ _ _).mp advance
    exact .go ((advancing_exact _ _ _).mpr ⟨edge,nonempty,output_reach_append front reach⟩) tail

theorem output_trace_exact {n : Nat} (arcs : List (OutputArc n)) (i : Fin n)
    (path : OutputPath) :
    OutputTrace arcs i path ↔ ∃ j, OutputWalk arcs i path j := by
  constructor
  · intro h
    induction h with
    | stop i => exact ⟨i,.done _⟩
    | go visible _ ih =>
      obtain ⟨edge,_,reach⟩ := (advancing_exact _ _ _).mp visible
      obtain ⟨j,tail⟩ := ih
      exact ⟨j,by simpa only [List.nil_append] using output_walk_cat (output_nil_walk reach) (OutputWalk.step edge tail)⟩
  · rintro ⟨j,walk⟩
    induction walk with
    | done _ => exact .stop _
    | @step a tail dest here _ ih =>
      cases a with
      | mk origin path next =>
        cases path with
        | nil => exact zero_front_trace (.step here (.reflexive next)) ih
        | cons x xs =>
          exact .go ((advancing_exact arcs origin ⟨origin,x::xs,next⟩).mpr
            ⟨here,by simp,.reflexive origin⟩) ih

theorem check_output_walks_exact {n : Nat} (arcs : List (OutputArc n))
    (i : Fin n) (p : MonoTy) :
    checkOutput arcs i p = true ↔
      ∀ (path : OutputPath) (j : Fin n), OutputWalk arcs i path j → (walkOutput p path).isSome = true := by
  rw [check_output_exact]
  constructor
  · intro h path j transit
    exact (visible_walk_iff _ _).mp (h path ((output_trace_exact _ _ _).mpr ⟨j,transit⟩))
  · intro h path trace
    obtain ⟨j,walk⟩ := (output_trace_exact _ _ _).mp trace
    exact (visible_walk_iff _ _).mpr (h path j walk)

#print axioms output_trace_exact
#print axioms check_output_walks_exact

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private theorem walk_output_bottom (p : MonoTy) (path : OutputPath) (q : MonoTy)
    (bottom : producerHeads p = some []) (walk : walkOutput p path = some q) :
    producerHeads q = some [] := by
  have lifts (test : Probe) : Probe.holdsAt CastTable.empty 0 q test := by
    obtain ⟨same,known,works⟩ := (walk_output_exact CastTable.empty 0 p path test).mp
      (bottom_profile_observes _ bottom _ _ _)
    rw [walk] at known
    cases known
    exact works
  exact at_least_two_atomic_demands_is_bottom q .int .bool (by decide) (lifts .int) (lifts .bool)

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private def ZeroReach {n : Nat} (arcs : List (OutputArc n)) :=
  DirectReaches (fun (i j : Fin n) => (⟨i,[],j⟩ : OutputArc n) ∈ arcs)

private def reachableZero {n : Nat} (arcs : List (OutputArc n)) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter (networkReach (nilArcs arcs) i)

private theorem reachable_zero_exact {n : Nat} (arcs : List (OutputArc n)) (i j : Fin n) :
    j ∈ reachableZero arcs i ↔ ZeroReach arcs i j := by
  have eqPred : (fun x y => (x,y) ∈ nilArcs arcs) =
      (fun x y => (⟨x,[],y⟩ : OutputArc n) ∈ arcs) := by
    funext x y
    exact propext (nil_arcs_exact arcs x y)
  simp [reachableZero,ZeroReach,network_reach_exact,eqPred]

private theorem output_walk_first {n : Nat} {arcs : List (OutputArc n)}
    {i j : Fin n} {path : OutputPath} (trip : OutputWalk arcs i path j) :
    (path = [] ∧ ZeroReach arcs i j) ∨
      ∃ edge rest, edge ∈ advancing arcs i ∧ OutputWalk arcs edge.next rest j ∧ path = edge.path ++ rest := by
  induction trip with
  | done i => exact .inl ⟨rfl,.reflexive i⟩
  | @step a tail j used _ ih =>
    cases a with
    | mk origin edgePath target =>
      cases edgePath with
      | nil =>
        rcases ih with ⟨empty,steps⟩ | ⟨e,rest,advanced,goes,eq⟩
        · exact .inl ⟨empty,.step used steps⟩
        · obtain ⟨inGraph,nonempty,later⟩ := (advancing_exact _ _ _).mp advanced
          exact .inr ⟨e,rest,(advancing_exact _ _ _).mpr ⟨inGraph,nonempty,.step used later⟩,goes,eq⟩
      | cons first rest =>
        exact .inr ⟨⟨origin,first::rest,target⟩,tail,
          (advancing_exact _ _ _).mpr ⟨used,by simp,.reflexive _⟩,‹OutputWalk arcs target tail j›,rfl⟩

/-- Retain each non-bottom closed source fragment that can actually reach
a slot. The two finite tables contain respectively zero-hop reachability
and advancing edges. No new closed type is guessed. -/
private def inventoryAt {n : Nat} (zero : Fin n → List (Fin n))
    (adv : Fin n → List (OutputArc n)) : Nat → Fin n → MonoTy → List (Fin n × MonoTy)
  | 0,_,_ => []
  | fuel+1,i,p =>
    if producerHeads p = some [] then []
    else (zero i).map (fun j => (j,p)) ++ (adv i).flatMap fun a =>
      match walkOutput p a.path with
      | none => []
      | some child => inventoryAt zero adv fuel a.next child

private theorem inventory_at_exact {n : Nat} (arcs : List (OutputArc n)) (fuel : Nat)
    (i j : Fin n) (p q : MonoTy) (rank : observerHeight p < fuel) :
    (j,q) ∈ inventoryAt (reachableZero arcs) (advancing arcs) fuel i p ↔
      producerHeads q ≠ some [] ∧ ∃ path, OutputWalk arcs i path j ∧ walkOutput p path = some q := by
  induction fuel generalizing i p with
  | zero => omega
  | succ fuel ih =>
    by_cases bottom : producerHeads p = some []
    · simp only [inventoryAt,bottom,↓reduceIte,List.not_mem_nil,false_iff]
      rintro ⟨live,path,_,walk⟩
      exact live (walk_output_bottom p path q bottom walk)
    · simp only [inventoryAt,bottom,↓reduceIte,List.mem_append,List.mem_map,List.mem_flatMap]
      constructor
      · rintro (⟨k,zero,eq⟩ | ⟨arc,reaches,childIn⟩)
        · cases eq
          exact ⟨bottom,[],output_nil_walk ((reachable_zero_exact _ _ _).mp zero),rfl⟩
        · cases step : walkOutput p arc.path with
          | none => simp [step] at childIn
          | some child =>
            have edge := (advancing_exact _ _ _).mp reaches
            have smaller := walk_out_descends p _ child edge.2.1 bottom step
            have after := (ih arc.next child (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ rank))).mp
              (by simpa [step] using childIn)
            obtain ⟨live,tail,walk,located⟩ := after
            refine ⟨live,arc.path ++ tail,?_,?_⟩
            · simpa only [List.nil_append] using output_walk_cat (output_nil_walk edge.2.2)
                (OutputWalk.step edge.1 walk)
            · simpa [walk_output_append,step] using located
      · rintro ⟨live,path,walk,located⟩
        rcases output_walk_first walk with ⟨rfl,zero⟩ | ⟨arc,trail,reaches,tail,rfl⟩
        · have eq : p=q := Option.some.inj located
          subst p
          exact .inl ⟨j,(reachable_zero_exact _ _ _).mpr zero,rfl⟩
        · apply Or.inr
          refine ⟨arc,reaches,?_⟩
          cases step : walkOutput p arc.path with
          | none => simp [walk_output_append,step] at located
          | some child =>
            have edge := (advancing_exact _ _ _).mp reaches
            have smaller := walk_out_descends p _ child edge.2.1 bottom step
            have next : walkOutput child trail = some q := by simpa [walk_output_append,step] using located
            exact (ih arc.next child (Nat.lt_of_lt_of_le smaller (Nat.le_of_lt_succ rank))).mpr
              ⟨live,trail,tail,next⟩

def capInventory {n : Nat} (arcs : List (OutputArc n)) (seeds : List (Fin n × MonoTy)) :
    List (Fin n × MonoTy) :=
  seeds.flatMap fun (i,p) =>
    inventoryAt (reachableZero arcs) (advancing arcs) (observerHeight p + 1) i p

theorem cap_inventory_exact {n : Nat} (arcs : List (OutputArc n)) (seeds : List (Fin n × MonoTy))
    (j : Fin n) (q : MonoTy) :
    (j,q) ∈ capInventory arcs seeds ↔ producerHeads q ≠ some [] ∧
      ∃ i p path, (i,p) ∈ seeds ∧ OutputWalk arcs i path j ∧ walkOutput p path = some q := by
  rw [capInventory,List.mem_flatMap]
  constructor
  · rintro ⟨⟨i,p⟩,used,arrived⟩
    obtain ⟨live,path,walk,located⟩ :=
      (inventory_at_exact arcs _ i j p q (Nat.lt_succ_self _)).mp arrived
    exact ⟨live,i,p,path,used,walk,located⟩
  · rintro ⟨live,i,p,path,used,walk,located⟩
    exact ⟨(i,p),used,(inventory_at_exact arcs _ i j p q (Nat.lt_succ_self _)).mpr
      ⟨live,path,walk,located⟩⟩

theorem cap_inventory_closed {n : Nat} (arcs : List (OutputArc n)) (seeds : List (Fin n × MonoTy))
    {arc : OutputArc n} (used : arc ∈ arcs) {p q : MonoTy}
    (cap : (arc.origin,p) ∈ capInventory arcs seeds)
    (read : walkOutput p arc.path = some q) (live : producerHeads q ≠ some []) :
    (arc.next,q) ∈ capInventory arcs seeds := by
  obtain ⟨_,start,original,before,seed,head,arrived⟩ := (cap_inventory_exact _ _ _ _).mp cap
  refine (cap_inventory_exact _ _ _ _).mpr ⟨live,start,original,before ++ arc.path,seed,?_,?_⟩
  · exact output_walk_cat head (by simpa only [List.append_nil] using OutputWalk.step used (.done arc.next))
  · simpa [walk_output_append,arrived] using read

#print axioms capInventory
#print axioms cap_inventory_exact
#print axioms cap_inventory_closed

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private def EmptyIncludes {p : Polarity} (x y : Ty Empty p) : Prop :=
  ∀ k q, Probe.holdsAt CastTable.empty k x q → Probe.holdsAt CastTable.empty k y q

private def OrderedEmpty {n : Nat} (a b : Assignment n) {p : Polarity} (t : Ty (Fin n) p) : Prop :=
  match p with
  | .producer => EmptyIncludes (t.subst a) (t.subst b)
  | .demand => EmptyIncludes (t.subst b) (t.subst a)

private theorem empty_arrow_variance {p : Polarity}
    {x y : Ty Empty p.flip} {u v : Ty Empty p}
    (domain : EmptyIncludes y x) (result : EmptyIncludes u v) :
    EmptyIncludes (.arrow x u) (.arrow y v) := by
  intro k q h
  cases q <;> try (cases k <;> exact h)
  case call arg obs =>
    cases k with
    | zero => exact ⟨h.1,result 0 obs h.2⟩
    | succ k => exact ⟨fun test ready => h.1 test (domain k test ready),result (k+1) obs h.2⟩

private theorem empty_cons_variance {p : Polarity} (l : Nat) {u v : Ty Empty p}
    {xs ys : RecordTy Empty p} (here : EmptyIncludes u v)
    (tail : EmptyIncludes (.record xs) (.record ys)) :
    EmptyIncludes (.record (.cons l u xs)) (.record (.cons l v ys)) := by
  intro k q shown
  cases q with
  | field tag obs =>
    obtain ⟨x,located,got⟩ := (CastExtension.holds_field _ _ _ _ _).mp shown
    by_cases same : l=tag
    · have eq : u=x := by simpa [CastExtension.fieldAt,same] using located
      subst x
      exact (CastExtension.holds_field _ _ _ _ _).mpr
        ⟨v,by simp [CastExtension.fieldAt,same],here _ _ got⟩
    · have read : CastExtension.fieldAt xs tag = some x := by simpa [CastExtension.fieldAt,same] using located
      obtain ⟨y,known,pass⟩ := (CastExtension.holds_field _ _ _ _ _).mp
        (tail _ _ ((CastExtension.holds_field _ _ _ _ _).mpr ⟨x,read,got⟩))
      exact (CastExtension.holds_field _ _ _ _ _).mpr
        ⟨y,by simp [CastExtension.fieldAt,same,known],pass⟩
  | _ => cases k <;> exact shown

private theorem signed_substitution_empty {n : Nat} (a b : Assignment n)
    (positive : ∀ i, EmptyIncludes (a .producer i) (b .producer i))
    (negative : ∀ i, EmptyIncludes (b .demand i) (a .demand i))
    {p : Polarity} (t : Ty (Fin n) p) : OrderedEmpty a b t := by
  apply Ty.rec
    (motive_1 := fun _ ty => OrderedEmpty a b ty)
    (motive_2 := fun _ fs => OrderedEmpty a b (.record fs)) (t := t)
  case param => intro p i; cases p; exact positive i; exact negative i
  case int | bool | unit | never | any =>
    intro p; cases p <;> exact fun _ _ seen => seen
  case nominal =>
    intro p family; cases p <;> exact fun _ _ seen => seen
  case arrow =>
    intro p d r domain result
    cases p <;> exact empty_arrow_variance domain result
  case union =>
    intro x y lx ry k q seen
    obtain ⟨sx,sy⟩ := (DemandContainment.union_probe _ _ _ _ _).mp seen
    exact (DemandContainment.union_probe _ _ _ _ _).mpr ⟨lx k q sx,ry k q sy⟩
  case inter =>
    intro x y lx ry k q seen
    rcases (Order.demand_inter_probes _ _ _ _ _).mp seen with sx | sy
    · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inl (lx k q sx))
    · exact (Order.demand_inter_probes _ _ _ _ _).mpr (.inr (ry k q sy))
  case record => intro _ _ ih; exact ih
  case nil => intro p; cases p <;> exact fun _ _ seen => seen
  case cons =>
    intro p label x tail ihx iht
    cases p <;> exact empty_cons_variance label ihx iht

private theorem covariant_producer_empty {n : Nat} (a b : Assignment n) (t : Ty (Fin n) .producer)
    (safe : withoutViews (onlyNegative (fun _ => true)) t = true)
    (maximum : ∀ i, EmptyIncludes (a .producer i) (b .producer i)) :
    EmptyIncludes (t.subst a) (t.subst b) := by
  have blend : t.subst (blendViews b a) = t.subst b := by
    apply subst_agrees_away _ _ _ _ _ safe
    intro p i pass
    cases p with
    | producer => rfl
    | demand => cases pass
  rw [← blend]
  exact signed_substitution_empty a (blendViews b a) maximum (fun _ _ _ h => h) t

private theorem covariant_demand_empty {n : Nat} (a b : Assignment n) (t : Ty (Fin n) .demand)
    (safe : withoutViews (onlyPositive (fun _ => true)) t = true)
    (maximum : ∀ i, EmptyIncludes (a .demand i) (b .demand i)) :
    EmptyIncludes (t.subst a) (t.subst b) := by
  have blend : t.subst (blendViews b a) = t.subst a := by
    apply subst_agrees_away _ _ _ _ _ safe
    intro p i pass
    cases p with
    | producer => cases pass
    | demand => rfl
  rw [← blend]
  exact signed_substitution_empty b (blendViews b a) (fun _ _ _ h => h) maximum t

private def PairedAssign {n : Nat} (a : Assignment n) : Prop :=
  ∀ i c k q, Probe.holdsAt c k (a .producer i) q ↔ Probe.holdsAt c k (a .demand i) q

mutual
private theorem paired_annotation {n : Nat} (a : Assignment n) (pair : PairedAssign a)
    (ann : AnnotationTy (Fin n)) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k ((ann.toTy .producer).subst a) q ↔
      Probe.holdsAt c k ((ann.toTy .demand).subst a) q := by
  cases ann with
  | param i => exact pair i c k q
  | arrow d r =>
    cases q <;> try (cases k <;> rfl)
    case call arg obs =>
      cases k with
      | zero => exact and_congr Iff.rfl (paired_annotation a pair r c 0 obs)
      | succ k =>
        apply and_congr _ (paired_annotation a pair r c (k+1) obs)
        constructor
        · intro lhs test needed
          exact lhs test ((paired_annotation a pair d _ k test).mp needed)
        · intro rhs test needed
          exact rhs test ((paired_annotation a pair d _ k test).mpr needed)
  | record fs =>
    cases q <;> try (cases k <;> rfl)
    case field l obs => exact paired_annotation_fields a pair fs c k l obs
  | _ => cases k <;> cases q <;> rfl
termination_by sizeOf ann

private theorem paired_annotation_fields {n : Nat} (a : Assignment n) (pair : PairedAssign a)
    (fs : List (Nat × AnnotationTy (Fin n))) (c : CastTable) (k l : Nat) (q : Probe) :
    Probe.holdsAt c k (((AnnotationTy.record fs).toTy .producer).subst a) (.field l q) ↔
      Probe.holdsAt c k (((AnnotationTy.record fs).toTy .demand).subst a) (.field l q) := by
  cases fs with
  | nil => cases k <;> rfl
  | cons first rest =>
    obtain ⟨key,value⟩ := first
    cases k with
    | zero =>
      change (if key=l then Probe.holdsAt c 0 ((value.toTy .producer).subst a) q
        else Probe.holdsAt c 0 (((AnnotationTy.record rest).toTy .producer).subst a) (.field l q)) ↔
        (if key=l then Probe.holdsAt c 0 ((value.toTy .demand).subst a) q
        else Probe.holdsAt c 0 (((AnnotationTy.record rest).toTy .demand).subst a) (.field l q))
      by_cases same : key=l
      · simpa [same] using paired_annotation a pair value c 0 q
      · simpa [same] using paired_annotation_fields a pair rest c 0 l q
    | succ k =>
      change (if key=l then Probe.holdsAt c (k+1) ((value.toTy .producer).subst a) q
        else Probe.holdsAt c (k+1) (((AnnotationTy.record rest).toTy .producer).subst a) (.field l q)) ↔
        (if key=l then Probe.holdsAt c (k+1) ((value.toTy .demand).subst a) q
        else Probe.holdsAt c (k+1) (((AnnotationTy.record rest).toTy .demand).subst a) (.field l q))
      by_cases same : key=l
      · simpa [same] using paired_annotation a pair value c (k+1) q
      · simpa [same] using paired_annotation_fields a pair rest c (k+1) l q
termination_by sizeOf fs
end

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

/- A cap can be a synthesized union after projecting several producer
branches. Its individual branches still come from the original closed
input. This is the finite support needed for a worklist that also
introduces input derivatives. -/
mutual
  def writtenOutputs : {p : Polarity} → Ty Empty p → List MonoTy
    | .producer,.union l r => writtenOutputs l ++ writtenOutputs r
    | .producer,t@(.arrow _ out) => t :: writtenOutputs out
    | .producer,t@(.record row) => t :: writtenOutputFields row
    | .producer,t => [t]
    | .demand,_ => []
  termination_by structural _ t => t

  private def writtenOutputFields : {p : Polarity} → RecordTy Empty p → List MonoTy
    | .producer,.cons _ t rest => writtenOutputs t ++ writtenOutputFields rest
    | _,_ => []
  termination_by structural _ row => row
end

private theorem written_field_outputs (row : RecordTy Empty .producer) (label : Nat)
    (payload : MonoTy) (found : CastExtension.fieldAt row label = some payload) :
    writtenOutputs payload ⊆ writtenOutputFields row := by
  revert payload found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => match p with
      | .demand => True
      | .producer => ∀ (value : MonoTy), CastExtension.fieldAt fs label = some value →
          writtenOutputs value ⊆ writtenOutputFields fs) (t := row)
  all_goals try (intros; exact True.intro)
  case nil =>
    intro p; cases p
    · intro payload found; simp [CastExtension.fieldAt] at found
    · trivial
  case cons =>
    intro p key value rest _ ih
    cases p with
    | demand => trivial
    | producer =>
      intro payload found piece member
      by_cases same : key=label
      · have eq : value=payload := by simpa [CastExtension.fieldAt,same] using found
        subst payload
        exact List.mem_append_left _ member
      · have after : CastExtension.fieldAt rest label = some payload := by
          simpa [CastExtension.fieldAt,same] using found
        exact List.mem_append_right _ (ih payload after member)

private theorem field_output_support (p child : MonoTy) (label : Nat)
    (found : producerField p label = some child) :
    writtenOutputs child ⊆ writtenOutputs p := by
  cases p with
  | param i => exact nomatch i
  | never =>
    cases found
    exact fun _ h => h
  | record row =>
    exact fun _ h => List.mem_cons_of_mem _ (written_field_outputs row label child found h)
  | union l r =>
    cases left : producerField l label <;> cases right : producerField r label <;>
      simp [producerField,andProducer,left,right] at found
    subst child
    intro piece has
    rcases List.mem_append.mp has with x | y
    · exact List.mem_append_left _ (field_output_support l _ _ left x)
    · exact List.mem_append_right _ (field_output_support r _ _ right y)
  | _ => simp [producerField] at found
termination_by sizeOf p

private theorem call_output_support (p : MonoTy) (shape : CallProfile)
    (found : callProfile p = some shape) :
    writtenOutputs shape.output ⊆ writtenOutputs p := by
  cases p with
  | param i => exact nomatch i
  | never =>
    cases found
    exact fun _ h => h
  | arrow dom out =>
    cases found
    exact fun _ h => List.mem_cons_of_mem _ h
  | union l r =>
    cases left : callProfile l <;> cases right : callProfile r <;> simp [callProfile,left,right] at found
    cases found
    intro piece has
    rcases List.mem_append.mp has with a | b
    · exact List.mem_append_left _ (call_output_support l _ left a)
    · exact List.mem_append_right _ (call_output_support r _ right b)
  | _ => simp [callProfile] at found
termination_by sizeOf p

private theorem step_output_support (p q : MonoTy) (s : OutputStep)
    (known : projectOutput p s = some q) :
    writtenOutputs q ⊆ writtenOutputs p := by
  cases s with
  | field l => exact field_output_support p q l known
  | result =>
    cases h : callProfile p with
    | none => simp [projectOutput,h] at known
    | some shape =>
      have eq : shape.output=q := by simpa [projectOutput,h] using known
      subst q
      exact call_output_support p shape h

theorem walk_output_support (p q : MonoTy) (path : OutputPath)
    (known : walkOutput p path = some q) :
    writtenOutputs q ⊆ writtenOutputs p := by
  induction path generalizing p with
  | nil =>
    have eq : p=q := Option.some.inj known
    subst q
    exact fun _ member => member
  | cons step rest ih =>
    cases found : projectOutput p step with
    | none => simp [walkOutput,found] at known
    | some child =>
      have after : walkOutput child rest = some q := by simpa [walkOutput,found] using known
      exact fun _ member => step_output_support p child step found (ih child after member)

theorem cap_inventory_written_support {n : Nat} (arcs : List (OutputArc n)) (seeds : List (Fin n × MonoTy))
    (i : Fin n) (child : MonoTy) (arrived : (i,child) ∈ capInventory arcs seeds) :
    ∃ j root, (j,root) ∈ seeds ∧ writtenOutputs child ⊆ writtenOutputs root := by
  obtain ⟨_,j,p,path,root,_,known⟩ := (cap_inventory_exact _ _ _ _).mp arrived
  exact ⟨j,p,root,walk_output_support p child path known⟩

#print axioms walk_output_support
#print axioms cap_inventory_written_support

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private def outputLeavesAux : {p : Polarity} → Ty Empty p → List MonoTy
  | .producer,.union l r => outputLeavesAux l ++ outputLeavesAux r
  | .producer,t => [t]
  | .demand,_ => []
termination_by structural _ t => t

abbrev outputLeaves (p : MonoTy) : List MonoTy := outputLeavesAux p

theorem output_leaves_observations (p : MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k p q ↔ ∀ branch ∈ outputLeaves p, Probe.holdsAt c k branch q := by
  cases p with
  | union l r =>
    rw [DemandContainment.union_probe,output_leaves_observations l,output_leaves_observations r]
    simp only [outputLeaves,outputLeavesAux,List.forall_mem_append]
  | _ => simp [outputLeaves,outputLeavesAux]
termination_by sizeOf p

theorem output_leaves_written (p : MonoTy) : outputLeaves p ⊆ writtenOutputs p := by
  cases p with
  | union l r =>
    intro q isLeaf
    rcases List.mem_append.mp isLeaf with left | right
    · exact List.mem_append_left _ (output_leaves_written l left)
    · exact List.mem_append_right _ (output_leaves_written r right)
  | param i => exact nomatch i
  | _ =>
    intro q isLeaf
    simp [outputLeaves,outputLeavesAux] at isLeaf
    subst q
    simp [writtenOutputs]
termination_by sizeOf p

private theorem join_lower_observations (ls : List MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (joinLower ls) q ↔ ∀ p ∈ ls, Probe.holdsAt c k p q := by
  induction ls with
  | nil => exact ⟨fun _ _ absent => False.elim (List.not_mem_nil absent),
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | cons head rest ih =>
    rw [joinLower,DemandContainment.union_probe,ih]
    simp only [List.forall_mem_cons]

/-- Represent the leaf set in the order of one fixed finite pool. Projection
can synthesize unions, but their canonical representatives are determined
by subsets of the written pool, not by fresh finite types of arbitrary size. -/
def outputCapFromPool (pool : List MonoTy) (p : MonoTy) : MonoTy :=
  joinLower (pool.filter fun t => (outputLeaves p).contains t)

theorem output_cap_pool_exact (pool : List MonoTy) (p : MonoTy)
    (support : outputLeaves p ⊆ pool) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (outputCapFromPool pool p) q ↔ Probe.holdsAt c k p q := by
  rw [outputCapFromPool,join_lower_observations,output_leaves_observations]
  constructor
  · intro all branch seen
    exact all branch (List.mem_filter.mpr ⟨support seen,List.contains_iff_mem.mpr seen⟩)
  · intro all branch seen
    exact all branch (List.contains_iff_mem.mp (List.mem_filter.mp seen).2)

theorem inventory_cap_common_pool {n : Nat} (arcs : List (OutputArc n)) (seeds : List (Fin n × MonoTy))
    (i : Fin n) (child : MonoTy) (arrived : (i,child) ∈ capInventory arcs seeds) :
    ∀ c k q, Probe.holdsAt c k (outputCapFromPool (seeds.flatMap (fun p => writtenOutputs p.2)) child) q ↔
      Probe.holdsAt c k child q := by
  obtain ⟨j,root,used,sub⟩ := cap_inventory_written_support arcs seeds i child arrived
  exact output_cap_pool_exact _ child
    (fun leaf belongs => List.mem_flatMap.mpr ⟨(j,root),used,sub (output_leaves_written child belongs)⟩)

#print axioms outputCapFromPool
#print axioms output_cap_pool_exact
#print axioms inventory_cap_common_pool

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

open ProjectionGraph.SignedPaths (ClosedCallDomain)

/-- A call input can be a paired form or an arbitrary written producer.
Only a paired form is read at an all-cast subtype formal. A slot's
two views are not assumed equal in an original model; each port
gets its own observational mirror when we reconstruct an assignment. -/
inductive OutputFormal (n : Nat) where
  | bottom
  | fixed (type : ClosedCallDomain)
  | slot (index : Fin n)
  /-- An arbitrary written producer input.  It is read only in a call
  argument, never as a demand-side subtype formal. -/
  | mixedInput (term : Ty (Fin n) .producer)
  | template (term : AnnotationTy (Fin n))
      (positive : withoutViews (onlyNegative (fun _ => true)) (term.toTy .producer) = true)
      (negative : withoutViews (onlyPositive (fun _ => true)) (term.toTy .demand) = true)

inductive GuardedStep (n : Nat) where
  | field (label : Nat)
  | call (formal : OutputFormal n)

private def GuardedStep.erase {n : Nat} : GuardedStep n → OutputStep
  | .field l => .field l
  | .call _ => .result

def OutputFormal.value {n : Nat} (a : Assignment n) (p : Polarity) :
    OutputFormal n → Ty Empty p
  | .bottom => .never
  | .fixed t => t.ty p
  | .slot i => a p i
  | .template term _ _ => (term.toTy p).subst a
  | .mixedInput term => match p with
    | .producer => term.subst a
    | .demand => .any

private def OutputFormal.written {n : Nat} (p : Polarity) :
    OutputFormal n → Ty (Fin n) p
  | .bottom => .never
  | .fixed t => MonomorphicCtor.liftClosed (t.ty p)
  | .slot i => .param i
  | .template term _ _ => term.toTy p
  | .mixedInput term => match p with
    | .producer => term
    | .demand => .any

@[simp] private theorem formal_subst {n : Nat} (a : Assignment n) (p : Polarity) (arg : OutputFormal n) :
    (arg.written p).subst a = arg.value a p := by
  cases p <;> cases arg <;> simp [OutputFormal.written,OutputFormal.value,Ty.subst,MonomorphicCtor.subst_lift_closed]

private def writeGuarded {n : Nat} (p : Polarity) :
    List (GuardedStep n) → Ty (Fin n) p → Ty (Fin n) p
  | [],value => value
  | .field l::rest,value => .record (.cons l (writeGuarded p rest value) .nil)
  | .call arg::rest,value => .arrow (arg.written p.flip) (writeGuarded p rest value)

private def buildGuarded {n : Nat} (a : Assignment n) (p : Polarity) :
    List (GuardedStep n) → Ty Empty p → Ty Empty p
  | [],value => value
  | .field l::rest,value => .record (.cons l (buildGuarded a p rest value) .nil)
  | .call arg::rest,value => .arrow (arg.value a p.flip) (buildGuarded a p rest value)

@[simp] private theorem subst_guarded {n : Nat} (a : Assignment n) (p : Polarity)
    (path : List (GuardedStep n)) (t : Ty (Fin n) p) :
    (writeGuarded p path t).subst a = buildGuarded a p path (t.subst a) := by
  induction path with
  | nil => rfl
  | cons s rest ih => cases s <;> simp [writeGuarded,buildGuarded,Ty.subst,RecordTy.subst,ih]

structure GuardedOutputArc (n : Nat) where
  origin : Fin n
  steps : List (GuardedStep n)
  next : Fin n

def GuardedOutputArc.erase {n : Nat} (arc : GuardedOutputArc n) : OutputArc n :=
  ⟨arc.origin,arc.steps.map GuardedStep.erase,arc.next⟩

private def readGuards {n : Nat} (p : MonoTy) :
    List (GuardedStep n) → Option (List (OutputFormal n × Demand) × MonoTy)
  | [] => some ([],p)
  | .field key::rest => do
    let payload ← producerField p key
    readGuards payload rest
  | .call formal::rest => do
    let view ← callProfile p
    let (checks,result) ← readGuards view.output rest
    some ((formal,view.formal)::checks,result)

private theorem read_guards_projects {n : Nat} (p : MonoTy) (path : List (GuardedStep n)) :
    (readGuards p path).map Prod.snd = walkOutput p (path.map GuardedStep.erase) := by
  induction path generalizing p with
  | nil => rfl
  | cons step rest ih =>
    cases step with
    | field label =>
      cases read : producerField p label <;>
        simp [readGuards,GuardedStep.erase,walkOutput,projectOutput,read,ih]
    | call arg =>
      cases read : callProfile p with
      | none => simp [readGuards,GuardedStep.erase,walkOutput,projectOutput,read]
      | some view =>
        cases result : readGuards view.output rest with
        | none => simpa [readGuards,GuardedStep.erase,walkOutput,projectOutput,read,result] using ih view.output
        | some out =>
          obtain ⟨checks,child⟩ := out
          simpa [readGuards,GuardedStep.erase,walkOutput,projectOutput,read,result] using ih view.output

private def GuardChecks {n : Nat} (a : Assignment n) (checks : List (OutputFormal n × Demand)) : Prop :=
  ∀ f d, (f,d) ∈ checks → Accepts CastTable.empty (f.value a .producer) d


private theorem authored_outputs_are_subterms (p : MonoTy) :
    writtenOutputs p ⊆ OpenOutputTrace.sourceSubterms p := by
  apply Ty.rec
    (motive_1 := fun q t => match q with
      | .producer => writtenOutputs t ⊆ OpenOutputTrace.sourceSubterms t
      | .demand => True)
    (motive_2 := fun q fs => match q with
      | .producer => writtenOutputFields fs ⊆ OpenOutputTrace.fieldSubterms fs
      | .demand => True) (t := p)
  case param => intro p name; exact nomatch name
  case arrow =>
    intro p d r _ ih
    cases p
    · intro z seen
      rcases List.mem_cons.mp seen with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ih rest))
    · trivial
  case union =>
    intro l r ihL ihR z seen
    rcases List.mem_append.mp seen with left | right
    · exact List.mem_cons_of_mem _ (List.mem_append_left _ (ihL left))
    · exact List.mem_cons_of_mem _ (List.mem_append_right _ (ihR right))
  case record =>
    intro p fs ih
    cases p
    · intro z seen
      rcases List.mem_cons.mp seen with rfl | rest
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih rest)
    · trivial
  case inter => intros; trivial
  case nil => intro p; cases p <;> simp [writtenOutputFields,OpenOutputTrace.fieldSubterms]
  case cons =>
    intro p name t rest ihT ihR
    cases p
    · intro z seen
      rcases List.mem_append.mp seen with left | right
      · exact List.mem_append_left _ (ihT left)
      · exact List.mem_append_right _ (ihR right)
    · trivial
  case int | bool | unit | any | never =>
    intro p
    cases p
    · exact fun _ h => h
    · trivial
  case nominal =>
    intro p family
    cases p
    · exact fun _ h => h
    · trivial

/-- A closed-cap catalogue is downward closed for *both* polarities of
written subterms, including positive inputs under a negative arrow. -/
private def CapPoolClosed (pool : List MonoTy) : Prop :=
  ∀ q ∈ pool, OpenOutputTrace.sourceSubterms q ⊆ pool

private theorem all_output_parts_in_pool (pool : List MonoTy) (closed : CapPoolClosed pool)
    (p : MonoTy) (leaves : outputLeaves p ⊆ pool) :
    writtenOutputs p ⊆ pool := by
  cases p with
  | param i => exact nomatch i
  | union l r =>
    intro q reached
    rcases List.mem_append.mp reached with left | right
    · exact all_output_parts_in_pool pool closed l
        (fun _ seen => leaves (List.mem_append_left _ seen)) left
    · exact all_output_parts_in_pool pool closed r
        (fun _ seen => leaves (List.mem_append_right _ seen)) right
  | _ =>
    apply List.Subset.trans (authored_outputs_are_subterms _)
    apply closed
    apply leaves
    simp [outputLeaves,outputLeavesAux]
termination_by sizeOf p

private theorem projected_leaves_in_pool (pool : List MonoTy) (closed : CapPoolClosed pool)
    (p q : MonoTy) (path : OutputPath) (read : walkOutput p path = some q)
    (leaves : outputLeaves p ⊆ pool) : outputLeaves q ⊆ pool :=
  fun _ used => all_output_parts_in_pool pool closed p leaves
    (walk_output_support p q path read (output_leaves_written q used))

private theorem closed_call_formal_in_pool (pool : List MonoTy) (closed : CapPoolClosed pool)
    (p : MonoTy) (shape : CallProfile) (read : callProfile p = some shape)
    (leaves : outputLeaves p ⊆ pool) : OpenOutputTrace.sourceSubterms shape.formal ⊆ pool := by
  cases p with
  | param i => exact nomatch i
  | never =>
    cases read
    simp [OpenOutputTrace.sourceSubterms]
  | arrow formal result =>
    cases read
    have root : (.arrow formal result : MonoTy) ∈ pool := leaves List.mem_cons_self
    exact fun _ seen => closed _ root (List.mem_cons_of_mem _ (List.mem_append_left _ seen))
  | union l r =>
    cases hl : callProfile l <;> cases hr : callProfile r <;>
      simp [callProfile,hl,hr] at read
    cases read
    intro q found
    rcases List.mem_append.mp found with left | right
    · exact closed_call_formal_in_pool pool closed l _ hl
        (fun _ seen => leaves (List.mem_append_left _ seen)) left
    · exact closed_call_formal_in_pool pool closed r _ hr
        (fun _ seen => leaves (List.mem_append_right _ seen)) right
  | _ => simp [callProfile] at read
termination_by sizeOf p

private theorem guards_lie_in_pool {n : Nat} (pool : List MonoTy) (closed : CapPoolClosed pool)
    (steps : List (GuardedStep n)) (p child : MonoTy) (checks : List (OutputFormal n × Demand))
    (read : readGuards p steps = some (checks,child)) (leaves : outputLeaves p ⊆ pool) :
    outputLeaves child ⊆ pool ∧
      ∀ (check : OutputFormal n × Demand), check ∈ checks → OpenOutputTrace.sourceSubterms check.2 ⊆ pool := by
  induction steps generalizing p child checks with
  | nil =>
    have eq : (([] : List (OutputFormal n × Demand)),p) = (checks,child) := Option.some.inj read
    cases eq
    exact ⟨leaves,fun _ none => False.elim (List.not_mem_nil none)⟩
  | cons step rest ih =>
    cases step with
    | field label =>
      cases next : producerField p label with
      | none => simp [readGuards,next] at read
      | some q =>
        have sub : outputLeaves q ⊆ pool :=
          projected_leaves_in_pool pool closed p q [.field label] (by simpa [walkOutput,projectOutput] using next) leaves
        exact ih q child checks (by simpa [readGuards,next] using read) sub
    | call formal =>
      cases found : callProfile p with
      | none => simp [readGuards,found] at read
      | some view =>
        have sub : outputLeaves view.output ⊆ pool :=
          projected_leaves_in_pool pool closed p view.output [.result] (by simp [walkOutput,projectOutput,found]) leaves
        cases tail : readGuards view.output rest with
        | none => simp [readGuards,found,tail] at read
        | some result =>
          obtain ⟨guards,q⟩ := result
          have eq : ((formal,view.formal)::guards,q) = (checks,child) := by
            simpa [readGuards,found,tail] using read
          obtain ⟨outputs,residual⟩ := ih view.output q guards tail sub
          cases eq
          refine ⟨outputs,?_⟩
          intro here used
          rcases List.mem_cons.mp used with rfl | inRest
          · exact closed_call_formal_in_pool pool closed p view found leaves
          · exact residual _ inRest

theorem compiled_input_lower_belongs_to_written_pool {n : Nat} (pool : List MonoTy) (closed : CapPoolClosed pool)
    (steps : List (GuardedStep n)) (p child : MonoTy) (checks : List (OutputFormal n × Demand))
    (read : readGuards p steps = some (checks,child)) (leaves : outputLeaves p ⊆ pool)
    (f : OutputFormal n) (d : Demand) (written : (f,d) ∈ checks)
    (i : Fin n) (q : MonoTy)
    (lower : OpenOutputTrace.ArgCheck.lower i q ∈ (OpenOutputTrace.generalCompile (f.written .producer) d).getD []) :
    q ∈ pool := by
  exact (guards_lie_in_pool pool closed steps p child checks read leaves).2 (f,d) written
    (OpenOutputTrace.general_compile_finite (f.written .producer) d i q lower)



private def GuardUpper {n : Nat} (a : Assignment n) (checks : List (OutputFormal n × Demand)) : Prop :=
  ∀ f d, (f,d) ∈ checks → ∀ z,
    Accepts CastTable.empty z (f.value a .demand) → Accepts CastTable.empty z d

private theorem guarded_below_projects {n : Nat} (a : Assignment n) (p target : MonoTy)
    (path : List (GuardedStep n))
    (below : Subtype p (buildGuarded a .producer path target)) :
    ∃ checks child, readGuards p path = some (checks,child) ∧ GuardUpper a checks ∧ Subtype child target := by
  induction path generalizing p with
  | nil => exact ⟨[],p,rfl,fun _ _ mem => False.elim (List.not_mem_nil mem),below⟩
  | cons step rest ih =>
    cases step with
    | field l =>
      let value := buildGuarded a .producer rest target
      have fieldHelper (c : CastTable) (d : Demand) (read : Accepts c value d) :
          Accepts c (.record (.cons l value .nil)) (.record (.cons l d .nil)) :=
        (producer_field_acceptance _ _ _ _).mpr (by simpa [producerField,CastExtension.fieldAt,fitsProjected] using read)
      have known := (producer_field_acceptance CastTable.empty p l .any).mp
        (below CastTable.empty _ (fieldHelper CastTable.empty _ (FunctionOrder.acceptsAny _ _)))
      cases field : producerField p l with
      | none => simp [field,fitsProjected] at known
      | some payload =>
        have order : Subtype payload value := by
          intro c d h
          have accepts := (producer_field_acceptance c p l d).mp (below c _ (fieldHelper _ _ h))
          simpa [field,fitsProjected] using accepts
        simpa [readGuards,field] using ih payload order
    | call formal =>
      let value := buildGuarded a .producer rest target
      let input := formal.value a .demand
      have test (z : MonoTy) (h : Accepts CastTable.empty z input) :
          Accepts CastTable.empty p (.arrow z .any) :=
        below _ _ (FunctionOrder.arrow_accepts_intro _ _ value _ _ h (FunctionOrder.acceptsAny _ _))
      obtain ⟨view,profile,_,_⟩ := (call_profile_accepts_empty _ _ _).mp
        (test .never (Order.never_accepts_all_demands _ _))
      have domain (z : MonoTy) (fit : Accepts CastTable.empty z input) : Accepts CastTable.empty z view.formal := by
        obtain ⟨actual,atSource,good,_⟩ := (call_profile_accepts_empty _ _ _).mp (test z fit)
        rw [profile] at atSource
        cases atSource
        exact good
      have order : Subtype view.output value := by
        intro c d seen k test wanted
        have request : Accepts c (.arrow input value) (.arrow .never d) :=
          FunctionOrder.arrow_accepts_intro _ _ _ _ _ (Order.never_accepts_all_demands _ _) seen
        have need : Probe.holdsAt CastTable.empty k (.arrow .never d : Demand) (.call .never test) := by
          cases k with
          | zero => exact ⟨True.intro,wanted⟩
          | succ k => exact ⟨fun q _ => FunctionOrder.neverProbe _ _ q,wanted⟩
        obtain ⟨actual,found,_,output⟩ := (call_profile_exact _ _ _ _ _).mp (below c _ request k _ need)
        rw [profile] at found
        cases found
        exact output
      obtain ⟨checks,child,read,domains,below⟩ := ih view.output order
      refine ⟨(formal,view.formal)::checks,child,by simp [readGuards,profile,read],?_,below⟩
      intro f d existsHere z fit
      rcases List.mem_cons.mp existsHere with first | next
      · cases first
        exact domain z fit
      · exact domains f d next z fit

private def chosenGuarded {n : Nat} (a : OutputFormal n → MonoTy) :
    List (GuardedStep n) → Demand → Demand
  | [],result => result
  | .field l::rest,result => .record (.cons l (chosenGuarded a rest result) .nil)
  | .call arg::rest,result => .arrow (a arg) (chosenGuarded a rest result)

private theorem chosen_guarded_exact {n : Nat} (args : OutputFormal n → MonoTy) (p : MonoTy) (d : Demand)
    (path : List (GuardedStep n)) :
    Accepts CastTable.empty p (chosenGuarded args path d) ↔
      ∃ checks child, readGuards p path = some (checks,child) ∧
        (∀ f e, (f,e) ∈ checks → Accepts CastTable.empty (args f) e) ∧
        Accepts CastTable.empty child d := by
  -- The first proof used an assignment only to provide the argument.
  induction path generalizing p with
  | nil =>
    constructor
    · intro yes
      exact ⟨[],p,rfl,fun _ _ absent => False.elim (List.not_mem_nil absent),yes⟩
    · rintro ⟨cs,child,eq,_,fits⟩
      change some ([],p) = some (cs,child) at eq
      cases eq
      exact fits
  | cons step rest ih =>
    cases step with
    | field key =>
      rw [chosenGuarded,producer_field_acceptance]
      cases child : producerField p key with
      | none => simp [readGuards,child,fitsProjected]
      | some payload => simpa [readGuards,child,fitsProjected] using ih payload
    | call formal =>
      refine (call_profile_accepts_empty p (args formal) (chosenGuarded args rest d)).trans ?_
      cases profile : callProfile p with
      | none => simp [profile,readGuards]
      | some view =>
        have fold :
            (∃ v, some view = some v ∧ Accepts CastTable.empty (args formal) v.formal ∧
              Accepts CastTable.empty v.output (chosenGuarded args rest d)) ↔
            Accepts CastTable.empty (args formal) view.formal ∧
              Accepts CastTable.empty view.output (chosenGuarded args rest d) := by
          refine ⟨?_,fun h => ⟨view,rfl,h⟩⟩
          rintro ⟨v,eq,h⟩
          cases eq
          exact h
        rw [fold,ih]
        cases read : readGuards view.output rest with
        | none => simp [readGuards,profile,read]
        | some payload =>
          obtain ⟨checks,child⟩ := payload
          simp [readGuards,profile,read,List.mem_cons,or_imp,forall_and,and_assoc]

private theorem chosen_guarded_eq {n : Nat} (a : Assignment n)
    (path : List (GuardedStep n)) (t : Demand) :
    chosenGuarded (fun f => f.value a .producer) path t = buildGuarded a .demand path t := by
  induction path with
  | nil => rfl
  | cons s r ih => cases s <;> simp [chosenGuarded,buildGuarded,Polarity.flip,ih]

private theorem guarded_accepts_exact {n : Nat} (a : Assignment n) (p : MonoTy) (d : Demand)
    (path : List (GuardedStep n)) :
    Accepts CastTable.empty p (buildGuarded a .demand path d) ↔
      ∃ checks child, readGuards p path = some (checks,child) ∧
        GuardChecks a checks ∧ Accepts CastTable.empty child d := by
  rw [← chosen_guarded_eq]
  exact chosen_guarded_exact _ _ _ _

private theorem chosen_guarded_pair {n : Nat} (a : Assignment n) (args : OutputFormal n → MonoTy)
    (agrees : ∀ f c k q, Probe.holdsAt c k (args f) q ↔ Probe.holdsAt c k (f.value a .demand) q)
    (path : List (GuardedStep n)) {p : MonoTy} {d : Demand}
    (paired : ∀ c k q, Probe.holdsAt c k p q ↔ Probe.holdsAt c k d q) :
    ∀ c k test, Probe.holdsAt c k (buildGuarded a .producer path p) test ↔
      Probe.holdsAt c k (chosenGuarded args path d) test := by
  induction path with
  | nil => exact paired
  | cons step rest ih =>
    cases step with
    | field l =>
      intro c k test
      cases test with
      | field name payload =>
        simp only [buildGuarded,chosenGuarded,CastExtension.holds_field,CastExtension.fieldAt]
        by_cases h : l = name <;> simp [h,ih]
      | _ => cases k <;> rfl
    | call formal =>
      intro c k test
      cases test with
      | call arg payload =>
        cases k with
        | zero => exact and_congr Iff.rfl (ih c 0 payload)
        | succ k =>
          apply and_congr _ (ih c (k+1) payload)
          constructor
          · intro accepted q need
            exact accepted q ((agrees _ _ _ _).mp need)
          · intro accepted q need
            exact accepted q ((agrees _ _ _ _).mpr need)
      | _ => cases k <;> rfl

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

open ProjectionGraph.SignedPaths (ClosedCallDomain)

private def port {n : Nat} (i : Fin n) (negative : Bool) : Fin (2*n) :=
  ⟨2*i.val + (if negative then 1 else 0),by have := i.isLt; split <;> omega⟩

private def portIndex {n : Nat} (p : Fin (2*n)) : Fin n :=
  ⟨p.val / 2,by have := p.isLt; omega⟩

private def isDemand {n : Nat} (p : Fin (2*n)) : Bool := p.val % 2 == 1

private theorem port_index {n : Nat} (i : Fin n) (m : Bool) : portIndex (port i m) = i := by
  apply Fin.ext
  cases m <;> simp [port,portIndex] <;> omega

private theorem is_demand_port {n : Nat} (i : Fin n) (m : Bool) : isDemand (port i m) = m := by
  cases m <;> simp [isDemand,port] <;> omega

private def wire {n : Nat} (arc : GuardedOutputArc n) (negative : Bool) : OutputArc (2*n) :=
  ⟨port arc.origin false,arc.steps.map GuardedStep.erase,port arc.next negative⟩

private def promoteWire {n : Nat} (i : Fin n) : OutputArc (2*n) :=
  ⟨port i true,[],port i false⟩

/-- One structurally specified language, with differently signed edges.
The Boolean marks acceptance: it ends at the demand port. A subtype edge
ends at the producer port, and constrains the demand port of each call input. -/
structure OutputNetwork (n : Nat) where
  seeds : List ((Fin n × MonoTy) × Bool)
  arcs : List (GuardedOutputArc n × Bool)
  hard : List (Fin n × Demand)

private def arcBound {n : Nat} (arc : GuardedOutputArc n) (acceptance : Bool) : Bound (Fin n) :=
  if acceptance then .accepts (.param arc.origin) (writeGuarded .demand arc.steps (.param arc.next))
  else .subtype (.param arc.origin) (writeGuarded .producer arc.steps (.param arc.next))

private def capBound {n : Nat} (pt : Fin n × MonoTy) (acceptance : Bool) : Bound (Fin n) :=
  if acceptance then .accepts (MonomorphicCtor.liftClosed pt.2) (.param pt.1)
  else .subtype (MonomorphicCtor.liftClosed pt.2) (.param pt.1)

private def hardBound {n : Nat} (pt : Fin n × Demand) : Bound (Fin n) :=
  .accepts (.param pt.1) (MonomorphicCtor.liftClosed pt.2)

def OutputNetwork.bounds {n : Nat} (g : OutputNetwork n) : List (Bound (Fin n)) :=
  g.seeds.map (fun (pair,mode) => capBound pair mode) ++
    g.arcs.map (fun (arc,mode) => arcBound arc mode) ++ g.hard.map hardBound

private def OutputNetwork.graph {n : Nat} (g : OutputNetwork n) :=
  g.arcs.map (fun (arc,mode) => wire arc mode) ++ (List.finRange n).map promoteWire

private def OutputNetwork.sources {n : Nat} (g : OutputNetwork n) :=
  g.seeds.map (fun ((i,p),mode) => (port i mode,p))


private abbrev CapPoint (n : Nat) := Fin (2*n) × MonoTy

private def OutputNetwork.pool {n : Nat} (g : OutputNetwork n) : List MonoTy :=
  (g.sources.flatMap fun start => OpenOutputTrace.sourceSubterms start.2).eraseDups

private theorem output_pool_closed {n : Nat} (g : OutputNetwork n) : CapPoolClosed g.pool := by
  intro p there q below
  have member : p ∈ g.sources.flatMap (fun start => OpenOutputTrace.sourceSubterms start.2) := by
    simpa [OutputNetwork.pool] using there
  obtain ⟨source,seed,found⟩ := List.mem_flatMap.mp member
  have inRoot := OpenOutputTrace.subterms_transitive source.2 p found below
  have all : q ∈ g.sources.flatMap (fun start => OpenOutputTrace.sourceSubterms start.2) :=
    List.mem_flatMap.mpr ⟨source,seed,inRoot⟩
  simpa [OutputNetwork.pool] using all

private theorem source_is_in_pool {n : Nat} (g : OutputNetwork n) {p : CapPoint n}
    (seen : p ∈ g.sources) : p.2 ∈ g.pool := by
  simpa [OutputNetwork.pool] using
    (List.mem_flatMap.mpr ⟨p,seen,OpenOutputTrace.subterm_self p.2⟩ :
      p.2 ∈ g.sources.flatMap (fun start => OpenOutputTrace.sourceSubterms start.2))

private def formalLowerCaps {n : Nat} (f : OutputFormal n) (d : Demand) : List (CapPoint n) :=
  ((OpenOutputTrace.generalCompile (f.written .producer) d).getD []).filterMap fun c =>
    match c with
    | .lower i q => some (port i true,q)
    | _ => none

private theorem lower_mem_formal_caps {n : Nat} (f : OutputFormal n) (d : Demand)
    (i : Fin n) (q : MonoTy)
    (seen : OpenOutputTrace.ArgCheck.lower i q ∈ (OpenOutputTrace.generalCompile (f.written .producer) d).getD []) :
    (port i true,q) ∈ formalLowerCaps f d :=
  List.mem_filterMap.mpr ⟨.lower i q,seen,rfl⟩

private theorem formal_caps_mem_lower {n : Nat} (f : OutputFormal n) (d : Demand)
    (arrives : CapPoint n) (seen : arrives ∈ formalLowerCaps f d) :
    ∃ i q, OpenOutputTrace.ArgCheck.lower i q ∈ (OpenOutputTrace.generalCompile (f.written .producer) d).getD [] ∧
      arrives = (port i true,q) := by
  obtain ⟨row,offered,matched⟩ := List.mem_filterMap.mp seen
  cases row with
  | lower i q => exact ⟨i,q,offered,(Option.some.inj matched).symm⟩
  | ground | upper => contradiction

private def guardConsequences {n : Nat} (arc : GuardedOutputArc n) (mode : Bool)
    (p : MonoTy) : List (CapPoint n) :=
  match readGuards p arc.steps with
  | none => []
  | some (checks,child) =>
    (outputLeaves child).map (fun q => (port arc.next mode,q)) ++
      if mode then checks.flatMap (fun (f,d) => formalLowerCaps f d) else []

private def promotePoint {n : Nat} (p : CapPoint n) : List (CapPoint n) :=
  if isDemand p.1 then [(port (portIndex p.1) false,p.2)] else []

private def capConsequences {n : Nat} (g : OutputNetwork n) (p : CapPoint n) : List (CapPoint n) :=
  promotePoint p ++ g.arcs.flatMap (fun (a,mode) =>
    if p.1 = port a.origin false then guardConsequences a mode p.2 else [])

private theorem cap_consequence_in_pool {n : Nat} (g : OutputNetwork n)
    (p next : CapPoint n) (source : p.2 ∈ g.pool) (reached : next ∈ capConsequences g p) :
    next.2 ∈ g.pool := by
  rcases List.mem_append.mp reached with promoted | authored
  · unfold promotePoint at promoted
    split at promoted
    · rw [List.mem_singleton] at promoted
      rw [promoted]
      exact source
    · contradiction
  · obtain ⟨⟨arc,mode⟩,_,appears⟩ := List.mem_flatMap.mp authored
    by_cases active : p.1 = port arc.origin false
    · have actual : next ∈ guardConsequences arc mode p.2 := by simpa [active] using appears
      cases read : readGuards p.2 arc.steps with
      | none => simp [guardConsequences,read] at actual
      | some both =>
        obtain ⟨checks,child⟩ := both
        have parts := guards_lie_in_pool g.pool (output_pool_closed g) arc.steps p.2 child checks read
          (fun _ leaf => output_pool_closed g _ source (authored_outputs_are_subterms p.2 (output_leaves_written p.2 leaf)))
        have h : next ∈ (outputLeaves child).map (fun q => (port arc.next mode,q)) ++
              (if mode then checks.flatMap (fun (f,d) => formalLowerCaps f d) else []) := by
          simpa only [guardConsequences,read] using actual
        rcases List.mem_append.mp h with outgoing | becomesGuard
        · obtain ⟨q,seen,rfl⟩ := List.mem_map.mp outgoing
          exact parts.1 seen
        · cases mode with
          | false => simp at becomesGuard
          | true =>
            obtain ⟨⟨f,d⟩,used,arrives⟩ := List.mem_flatMap.mp becomesGuard
            obtain ⟨i,q,plan,rfl⟩ := formal_caps_mem_lower f d next arrives
            exact parts.2 (f,d) used (OpenOutputTrace.general_compile_finite (f.written .producer) d i q plan)
    · simp [active] at appears

private def OutputNetwork.universe {n : Nat} (g : OutputNetwork n) : List (CapPoint n) :=
  (List.finRange (2*n)).flatMap fun i => g.pool.map fun p => (i,p)

private theorem universe_caps {n : Nat} (g : OutputNetwork n) (p : CapPoint n) :
    p ∈ g.universe ↔ p.2 ∈ g.pool := by
  constructor
  · intro h
    obtain ⟨i,_,found⟩ := List.mem_flatMap.mp h
    obtain ⟨q,source,rfl⟩ := List.mem_map.mp found
    exact source
  · intro seen
    exact List.mem_flatMap.mpr ⟨p.1,by simp,List.mem_map.mpr ⟨p.2,seen,Prod.eta p⟩⟩

/-- One finite closure for both output movement and input derivatives.
The inventory retires authored catalogue entries, never a fuel budget. -/
private def OutputNetwork.inventory {n : Nat} (g : OutputNetwork n) :=
  ConstraintWorklist.close (fun xs => xs.flatMap (capConsequences g)) g.universe g.sources

private theorem inventory_includes_source {n : Nat} (g : OutputNetwork n) {p : CapPoint n}
    (source : p ∈ g.sources) : p ∈ g.inventory :=
  (ConstraintWorklist.closed _ _ _).1 source

private theorem inventory_shows_pool {n : Nat} (g : OutputNetwork n) {p : CapPoint n}
    (seen : p ∈ g.inventory) : p.2 ∈ g.pool := by
  rcases List.mem_append.mp ((ConstraintWorklist.closed _ _ _).2.1 seen) with source | catalog
  · exact source_is_in_pool g source
  · exact (universe_caps g p).mp catalog

private theorem inventory_emits {n : Nat} (g : OutputNetwork n) {p q : CapPoint n}
    (seen : p ∈ g.inventory) (derived : q ∈ capConsequences g p) : q ∈ g.inventory :=
  (ConstraintWorklist.closed _ _ _).2.2 q
    (List.mem_flatMap.mpr ⟨p,seen,derived⟩)
    (List.mem_append_right _ ((universe_caps g q).mpr
      (cap_consequence_in_pool g p q (inventory_shows_pool g seen) derived)))

private theorem inventory_arc_emits {n : Nat} (g : OutputNetwork n) {arc : GuardedOutputArc n} {mode : Bool}
    {p : MonoTy} {q : CapPoint n} (source : (port arc.origin false,p) ∈ g.inventory)
    (present : (arc,mode) ∈ g.arcs) (derived : q ∈ guardConsequences arc mode p) :
    q ∈ g.inventory :=
  inventory_emits g source (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(arc,mode),present,by simpa using derived⟩))

private theorem inventory_promotes {n : Nat} (g : OutputNetwork n) (i : Fin n) (p : MonoTy)
    (here : (port i true,p) ∈ g.inventory) : (port i false,p) ∈ g.inventory := by
  apply inventory_emits g here
  apply List.mem_append_left
  simp [promotePoint,is_demand_port,port_index]

private theorem inventory_output_leaves {n : Nat} (g : OutputNetwork n) (arc : GuardedOutputArc n)
    (mode : Bool) (written : (arc,mode) ∈ g.arcs) (p q : MonoTy)
    (cap : (port arc.origin false,p) ∈ g.inventory) (checks : List (OutputFormal n × Demand))
    (read : readGuards p arc.steps = some (checks,q)) :
    ∀ child ∈ outputLeaves q, (port arc.next mode,child) ∈ g.inventory := by
  intro child seen
  apply inventory_arc_emits g cap written
  rw [guardConsequences,read]
  exact List.mem_append_left _ (List.mem_map.mpr ⟨child,seen,rfl⟩)

private theorem inventory_input_lower {n : Nat} (g : OutputNetwork n) (arc : GuardedOutputArc n)
    (written : (arc,true) ∈ g.arcs) (p q : MonoTy)
    (cap : (port arc.origin false,p) ∈ g.inventory) (checks : List (OutputFormal n × Demand))
    (read : readGuards p arc.steps = some (checks,q))
    (f : OutputFormal n) (d : Demand) (seen : (f,d) ∈ checks)
    (i : Fin n) (arg : MonoTy)
    (after : OpenOutputTrace.ArgCheck.lower i arg ∈ (OpenOutputTrace.generalCompile (f.written .producer) d).getD []) :
    (port i true,arg) ∈ g.inventory := by
  apply inventory_arc_emits g cap written
  rw [guardConsequences,read]
  exact List.mem_append_right _ (List.mem_flatMap.mpr ⟨(f,d),seen,lower_mem_formal_caps f d i arg after⟩)


private def inventoryAtPort {n : Nat} (stock : List (Fin (2*n) × MonoTy)) (i : Fin (2*n)) : List MonoTy :=
  stock.filterMap fun (k,p) => if k.val=i.val then some p else none

private abbrev incomingAt {n : Nat} (g : OutputNetwork n) (i : Fin (2*n)) : List MonoTy :=
  inventoryAtPort g.inventory i

private theorem incoming_at_exact {n : Nat} (g : OutputNetwork n) (i : Fin (2*n)) (p : MonoTy) :
    p ∈ incomingAt g i ↔ (i,p) ∈ g.inventory := by
  constructor
  · intro yes
    obtain ⟨⟨j,t⟩,used,read⟩ := List.mem_filterMap.mp yes
    by_cases h : j.val=i.val
    · have equal : j=i := Fin.ext h
      have q : t=p := by simpa [h] using read
      subst j t
      exact used
    · simp [h] at read
  · intro arrives
    exact List.mem_filterMap.mpr ⟨(i,p),arrives,by simp⟩

private def pairedLowers : List MonoTy → ClosedCallDomain
  | [] => ClosedCallDomain.bottom
  | p::rest => (ClosedCallDomain.normalize p).common (pairedLowers rest)

private theorem paired_lowers_observations (sources : List MonoTy) (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k ((pairedLowers sources).ty .producer) q ↔
      ∀ s ∈ sources, Probe.holdsAt CastTable.empty k s q := by
  induction sources with
  | nil => exact ⟨fun _ _ no => False.elim (List.not_mem_nil no),
      fun _ => FunctionOrder.neverProbe _ _ _⟩
  | cons top rest ih =>
    change Probe.holdsAt CastTable.empty k
      (((ClosedCallDomain.normalize top).common (pairedLowers rest)).ty .producer) q ↔ _
    rw [ClosedCallDomain.common_exact,← ClosedCallDomain.normalize_observations,List.forall_mem_cons,ih]

private theorem paired_lowers_accepts (sources : List MonoTy) (d : Demand) :
    Accepts CastTable.empty ((pairedLowers sources).ty .producer) d ↔
      ∀ s ∈ sources, Accepts CastTable.empty s d := by
  exact ⟨fun h src member k q test => (paired_lowers_observations sources k q).mp (h k q test) src member,
    fun all k q test => (paired_lowers_observations sources k q).mpr (fun s has => all s has k q test)⟩

private def atPort {n : Nat} (g : OutputNetwork n) (i : Fin n) (mode : Bool) : ClosedCallDomain :=
  pairedLowers (incomingAt g (port i mode))

private def selectedPort {n : Nat} (stock : List (Fin (2*n) × MonoTy)) (i : Fin n) (mode : Bool) :
    ClosedCallDomain :=
  pairedLowers (inventoryAtPort stock (port i mode))

private def assignmentFromStock {n : Nat} (stock : List (CapPoint n)) : Assignment n :=
  fun p i => match p with
    | .producer => (selectedPort stock i false).ty .producer
    | .demand => (selectedPort stock i true).ty .demand

def solveOutputNetwork {n : Nat} (g : OutputNetwork n) : Assignment n :=
  assignmentFromStock g.inventory

private theorem source_admits_port {n : Nat} (g : OutputNetwork n) (i : Fin n) (which : Bool) (p : MonoTy)
    (known : producerHeads p = some [] ∨ (port i which,p) ∈ g.inventory) :
    Accepts CastTable.empty p ((atPort g i which).ty .demand) := by
  intro k q need
  rcases known with bottom | reached
  · exact bottom_profile_observes _ bottom _ _ _
  · have intoProducer := ((atPort g i which).paired CastTable.empty k q).mpr need
    exact (paired_lowers_observations _ k q).mp intoProducer p ((incoming_at_exact _ _ _).mpr reached)

private theorem paired_accepts_implies_subtype (s p : MonoTy) (d : Demand)
    (same : ∀ c k q, Probe.holdsAt c k p q ↔ Probe.holdsAt c k d q)
    (fits : Accepts CastTable.empty s d) : Subtype s p := by
  apply FunctionOrder.subtype_of_probes
  intro c k q need
  exact CastExtension.empty_accepts_extends _ _ fits c k q ((same c k q).mp need)

theorem solve_output_network_coherent {n : Nat} (g : OutputNetwork n) :
    Intro.Compatible (solveOutputNetwork g) := by
  intro i casts k q lower
  have accepts : Accepts CastTable.empty ((atPort g i true).ty .producer) ((atPort g i false).ty .demand) := by
    apply (paired_lowers_accepts _ _).mpr
    intro t has
    have cap := (incoming_at_exact _ _ _).mp has
    exact source_admits_port g i false t (.inr (inventory_promotes g i t cap))
  exact ((atPort g i true).paired casts k q).mp
    (CastExtension.empty_accepts_extends _ _ accepts casts k q
      (((atPort g i false).paired casts k q).mp lower))

private def Arrival {n : Nat} (a : Assignment n) (point : Fin (2*n)) (p : MonoTy) : Prop :=
  if isDemand point then Accepts CastTable.empty p (a .demand (portIndex point))
  else Subtype p (a .producer (portIndex point))

@[simp] private theorem arrives_producer {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) :
    Arrival a (port i false) p ↔ Subtype p (a .producer i) := by
  simp [Arrival,is_demand_port,port_index]

@[simp] private theorem arrives_demand {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) :
    Arrival a (port i true) p ↔ Accepts CastTable.empty p (a .demand i) := by
  simp [Arrival,is_demand_port,port_index]

private theorem read_written_arc {n : Nat} (a : Assignment n) (arc : GuardedOutputArc n) (mode : Bool)
    (s : MonoTy) (point : Arrival a (port arc.origin false) s)
    (h : Apply.Holds a (arcBound arc mode)) :
    ∃ checks child, readGuards s arc.steps = some (checks,child) ∧
      (if mode then GuardChecks a checks else GuardUpper a checks) ∧
      Arrival a (port arc.next mode) child := by
  have incoming := (arrives_producer _ _ _).mp point
  cases mode with
  | false =>
    have link : Subtype (a .producer arc.origin) (buildGuarded a .producer arc.steps (a .producer arc.next)) := by
      simpa [arcBound,Apply.Holds,Ty.subst] using h
    obtain ⟨checks,child,seen,formals,leaf⟩ :=
      guarded_below_projects _ _ _ _ (Order.subtype_trans incoming link)
    exact ⟨checks,child,seen,formals,(arrives_producer _ _ _).mpr leaf⟩
  | true =>
    have link : Accepts CastTable.empty (a .producer arc.origin)
        (buildGuarded a .demand arc.steps (a .demand arc.next)) := by
      simpa [arcBound,Apply.Holds,Ty.subst] using h
    obtain ⟨checks,child,seen,formals,leaf⟩ :=
      (guarded_accepts_exact _ _ _ _).mp (incoming CastTable.empty _ link)
    exact ⟨checks,child,seen,formals,(arrives_demand _ _ _).mpr leaf⟩


private theorem arrival_contains_leaves {n : Nat} (a : Assignment n) (i : Fin (2*n))
    (p : MonoTy) (inside : Arrival a i p) :
    ∀ q ∈ outputLeaves p, Arrival a i q := by
  cases p with
  | param name => exact nomatch name
  | union l r =>
    have parts : Arrival a i l ∧ Arrival a i r := by
      cases demand : isDemand i with
      | false =>
        have sub : Subtype (.union l r) (a .producer (portIndex i)) := by
          simpa [Arrival,demand] using inside
        exact ⟨by simpa [Arrival,demand] using (Order.union_is_join _ _ _).mp sub |>.1,
          by simpa [Arrival,demand] using (Order.union_is_join _ _ _).mp sub |>.2⟩
      | true =>
        have acc : Accepts CastTable.empty (.union l r) (a .demand (portIndex i)) := by
          simpa [Arrival,demand] using inside
        exact ⟨by simpa [Arrival,demand] using (Order.accepts_union_iff _ _ _ _).mp acc |>.1,
          by simpa [Arrival,demand] using (Order.accepts_union_iff _ _ _ _).mp acc |>.2⟩
    intro q seen
    rcases List.mem_append.mp seen with left | right
    · exact arrival_contains_leaves a i l parts.1 q left
    · exact arrival_contains_leaves a i r parts.2 q right
  | _ =>
    intro q seen
    simp [outputLeaves,outputLeavesAux] at seen
    subst q
    exact inside
termination_by sizeOf p

private theorem satisfies_compiled_plan {n : Nat} (a : Assignment n) (f : OutputFormal n) (d : Demand)
    (fits : Accepts CastTable.empty (f.value a .producer) d) :
    OpenOutputTrace.PlanOK a (OpenOutputTrace.generalCompile (f.written .producer) d) := by
  apply (OpenOutputTrace.general_compile_exact a _ _).mpr
  simpa only [formal_subst] using fits

private theorem derive_cap_arrival {n : Nat} (g : OutputNetwork n) {a : Assignment n}
    (coherent : Intro.Compatible a) (valid : ∀ row ∈ g.bounds, Apply.Holds a row)
    (p q : CapPoint n) (inside : Arrival a p.1 p.2) (derived : q ∈ capConsequences g p) :
    Arrival a q.1 q.2 := by
  rcases List.mem_append.mp derived with promote | forward
  · have info : isDemand p.1 = true ∧ q=(port (portIndex p.1) false,p.2) := by
      cases sign : isDemand p.1 <;> simp [promotePoint,sign] at promote ⊢
      exact promote
    obtain ⟨sign,rfl⟩ := info
    apply (arrives_producer _ _ _).mpr
    apply FunctionOrder.subtype_of_probes
    intro casts depth obs seen
    have input : Accepts CastTable.empty p.2 (a .demand (portIndex p.1)) :=
      by simpa [Arrival,sign] using inside
    exact CastExtension.empty_accepts_extends _ _ input casts depth obs (coherent _ _ _ _ seen)
  · obtain ⟨⟨arc,mode⟩,there,seen⟩ := List.mem_flatMap.mp forward
    by_cases points : p.1 = port arc.origin false
    · have bound : arcBound arc mode ∈ g.bounds := by
        simp only [OutputNetwork.bounds,List.mem_append]
        exact .inl (.inr (List.mem_map.mpr ⟨(arc,mode),there,rfl⟩))
      have original : Arrival a (port arc.origin false) p.2 := by simpa only [points] using inside
      obtain ⟨checks,child,read,guards,arrived⟩ := read_written_arc a arc mode p.2 original (valid _ bound)
      have selected : q ∈ (outputLeaves child).map (fun t => (port arc.next mode,t)) ++
            (if mode then checks.flatMap (fun (f,d) => formalLowerCaps f d) else []) := by
        simpa only [points,ite_true,guardConsequences,read] using seen
      rcases List.mem_append.mp selected with out | input
      · obtain ⟨t,branch,rfl⟩ := List.mem_map.mp out
        exact arrival_contains_leaves a _ child arrived t branch
      · cases mode with
        | false => simp at input
        | true =>
          obtain ⟨⟨formal,d⟩,used,fromPlan⟩ := List.mem_flatMap.mp input
          obtain ⟨i,t,lower,rfl⟩ := formal_caps_mem_lower formal d q fromPlan
          obtain ⟨clauses,known,truth⟩ := satisfies_compiled_plan a formal d (guards formal d used)
          have present : OpenOutputTrace.ArgCheck.lower i t ∈ clauses := by
            simpa [known] using lower
          exact (arrives_demand _ _ _).mpr (truth _ present)
    · simp [points] at seen

private theorem seed_arrival {n : Nat} (g : OutputNetwork n) {a : Assignment n}
    (valid : ∀ row ∈ g.bounds, Apply.Holds a row) (p : CapPoint n) (seed : p ∈ g.sources) :
    Arrival a p.1 p.2 := by
  obtain ⟨⟨⟨slot,ty⟩,mode⟩,has,rfl⟩ := List.mem_map.mp seed
  have bound : capBound (slot,ty) mode ∈ g.bounds := by
    simp only [OutputNetwork.bounds,List.mem_append]
    exact .inl (.inl (List.mem_map.mpr ⟨((slot,ty),mode),has,rfl⟩))
  have init := valid _ bound
  cases mode <;> simpa [capBound,Apply.Holds,Ty.subst,MonomorphicCtor.subst_lift_closed] using init

private theorem every_arrival_in_model {n : Nat} (g : OutputNetwork n) {a : Assignment n}
    (coherent : Intro.Compatible a) (valid : ∀ row ∈ g.bounds, Apply.Holds a row)
    {i : Fin (2*n)} {p : MonoTy} (inCaps : p ∈ incomingAt g i) :
    Arrival a i p := by
  have rule : ∀ xs : List (CapPoint n), (∀ f ∈ xs, Arrival a f.1 f.2) →
      ∀ f ∈ xs.flatMap (capConsequences g), Arrival a f.1 f.2 := by
    intro xs isValid f derived
    obtain ⟨source,seen,step⟩ := List.mem_flatMap.mp derived
    exact derive_cap_arrival g coherent valid source f (isValid _ seen) step
  exact ConstraintWorklist.preserves _ _ _
    (fun f : CapPoint n => Arrival a f.1 f.2) (seed_arrival g valid) rule
      (i,p) ((incoming_at_exact _ _ _).mp inCaps)



end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

open ProjectionGraph.SignedPaths (ClosedCallDomain)

/-- Every closed producer has an exact finite mirror for its **empty**
observations. Thus empty observation inclusion is a consequence of
the frozen all-cast subtype order, not a replacement for it. -/
theorem subtype_keeps_empty_observations {p q : MonoTy} (h : Subtype p q)
    (k : Nat) (obs : Probe) (found : Probe.holdsAt CastTable.empty k q obs) :
    Probe.holdsAt CastTable.empty k p obs := by
  let view := ClosedCallDomain.normalize q
  have same (k : Nat) (obs : Probe) : Probe.holdsAt CastTable.empty k q obs ↔
      Probe.holdsAt CastTable.empty k (view.ty .demand) obs :=
    (ClosedCallDomain.normalize_observations _ k obs).trans (view.paired _ k obs)
  exact h CastTable.empty _ (fun k obs seen => (same k obs).mpr seen) k obs
    ((same k obs).mp found)


private theorem empty_observed_callable_output (src target : MonoTy) (f : Demand)
    (c : CallProfile) (read : callProfile src = some c)
    (seen : ∀ k (q : Probe), q.holdsAt CastTable.empty k (.arrow f target : MonoTy) →
      q.holdsAt CastTable.empty k src) :
    ∀ k (q : Probe), q.holdsAt CastTable.empty k target → q.holdsAt CastTable.empty k c.output := by
  intro k q reached
  obtain ⟨actual,yes,_,result⟩ := (call_profile_exact _ _ _ _ _).mp (seen _ _ (empty_never_call f target k q reached))
  have eq : actual = c := Option.some.inj (yes.symm.trans read)
  exact eq ▸ result

/-- Covariant output information can be retained when a separate argument
acceptance gives the callable profile. Neither use replaces full subtyping
by empty-table comparison on the original constraint. -/
theorem call_along_subtyped_result (src inherited input : MonoTy) (formal : Demand) (need rest : Demand)
    (upper : Subtype src (.arrow formal inherited))
    (called : Accepts CastTable.empty src (.arrow input rest))
    (inheritedFits : Accepts CastTable.empty inherited need) :
    Accepts CastTable.empty src (.arrow input need) := by
  obtain ⟨prof,read,fits,_⟩ := (call_profile_accepts_empty _ _ _).mp called
  have result := empty_observed_callable_output src inherited formal prof read
    (fun k q seen => subtype_keeps_empty_observations upper k q seen)
  exact (call_profile_accepts_empty _ _ _).mpr ⟨prof,read,fits,fun k q h => result k q (inheritedFits k q h)⟩

/-- An offer that enters the formal of an arrow it implements must also
enter its own formal. All the written upper result's observations survive
in the offer's result. -/
theorem self_offer_through_upper_arrow (p upper : MonoTy) (d formal : Demand)
    (observed : ∀ k (q : Probe), q.holdsAt CastTable.empty k (.arrow formal upper : MonoTy) →
      q.holdsAt CastTable.empty k (.arrow d p : MonoTy))
    (fits : Accepts CastTable.empty (.arrow d p) formal) :
    Accepts CastTable.empty (.arrow d p) d ∧
      ∀ k (q : Probe), q.holdsAt CastTable.empty k upper → q.holdsAt CastTable.empty k p := by
  have target : Accepts CastTable.empty (.arrow formal upper) (.arrow (.arrow d p) .any) :=
    FunctionOrder.arrow_accepts_intro _ _ _ _ _ fits (FunctionOrder.acceptsAny _ _)
  have returned : Accepts CastTable.empty (.arrow d p) (.arrow (.arrow d p) .any) :=
    fun k q h => observed k q (target k q h)
  obtain ⟨v,read,admits,_⟩ := (call_profile_accepts_empty _ _ _).mp returned
  have same : (⟨d,p⟩ : CallProfile) = v := Option.some.inj read
  subst v
  exact ⟨admits,empty_observed_callable_output _ _ _ ⟨d,p⟩ rfl observed⟩

/-- When a recursive identity offer gives back the same callable producer,
a second identity offer cannot occur as the argument of an accepted
returned call. The producer and demand variables on the two offers need
not agree, and the first argument is arbitrary. -/
theorem recursive_return_argument_conflict (p q first : MonoTy) (d e : Demand)
    (coherent : ObsCoherent d p) (other : ObsCoherent e q)
    (cycle : Accepts CastTable.empty (.arrow d p) d)
    (pressure : Accepts CastTable.empty p (.arrow first (.arrow (.arrow e q) .any))) :
    False := by
  let a := (Ty.arrow d p : MonoTy)
  let b := (Ty.arrow e q : MonoTy)
  let last := (Ty.arrow b .any : Demand)
  have lift (x : MonoTy) (fits : Accepts CastTable.empty x d) (req : Demand)
      (has : Accepts CastTable.empty p req) : Accepts CastTable.empty x req :=
    fun k probe seen => fits k probe (coherent CastTable.empty k probe (has k probe seen))
  have aNested : Accepts CastTable.empty a (.arrow first last) := lift a cycle _ pressure
  have lastAtP : Accepts CastTable.empty p last := FunctionOrder.arrow_output _ _ _ _ _ aNested
  have aLast : Accepts CastTable.empty a last := lift a cycle _ lastAtP
  obtain ⟨v,read,joins,_⟩ := (call_profile_accepts_empty _ _ _).mp aLast
  have same : (⟨d,p⟩ : CallProfile) = v := Option.some.inj read
  subst v
  have bNested := lift b joins (.arrow first last) pressure
  have lastAtQ : Accepts CastTable.empty q last := FunctionOrder.arrow_output _ _ _ _ _ bNested
  have bLast := lift b joins last lastAtP
  obtain ⟨v,read, own,_⟩ := (call_profile_accepts_empty _ _ _).mp bLast
  have same : (⟨e,q⟩ : CallProfile) = v := Option.some.inj read
  subst v
  exact ProjectionGraph.SignedPaths.no_finite_self_formal_cycle q q e (other CastTable.empty) own lastAtQ

#print axioms recursive_return_argument_conflict


/-- The reconstructed pair is maximal in empty observations, separately
at both ports, among all assignments satisfying the original rows.
It is not a claim about all-cast maximality or a principal instance. -/
theorem output_network_observation_maximum {n : Nat} (g : OutputNetwork n)
    (a : Assignment n) (coherent : Intro.Compatible a)
    (valid : ∀ row ∈ g.bounds, Apply.Holds a row)
    (p : Polarity) (i : Fin n) (k : Nat) (obs : Probe)
    (seen : Probe.holdsAt CastTable.empty k (a p i) obs) :
    Probe.holdsAt CastTable.empty k (solveOutputNetwork g p i) obs := by
  cases p with
  | producer =>
    apply (paired_lowers_observations _ _ _).mpr
    intro p arrives
    exact subtype_keeps_empty_observations
      ((arrives_producer _ _ _).mp (every_arrival_in_model g coherent valid arrives)) k obs seen
  | demand =>
    apply ((atPort g i true).paired _ _ _).mp
    apply (paired_lowers_observations _ _ _).mpr
    intro p arrives
    exact (arrives_demand _ _ _).mp (every_arrival_in_model g coherent valid arrives) k obs seen

#print axioms subtype_keeps_empty_observations
#print axioms output_network_observation_maximum

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private def portAssignment {n : Nat} (g : OutputNetwork n) (mode : Bool) : Assignment n :=
  fun p i => (atPort g i mode).ty p

private theorem port_assignment_paired {n : Nat} (g : OutputNetwork n) (mode : Bool) :
    PairedAssign (portAssignment g mode) :=
  fun i c k q => (atPort g i mode).paired c k q

private def pickFormalFrom {n : Nat} (stock : List (Fin (2*n) × MonoTy)) (mode : Bool) :
    OutputFormal n → MonoTy
  | .bottom => .never
  | .fixed t => t.ty .producer
  | .slot i => (selectedPort stock i (!mode)).ty .producer
  | .template term _ _ => (term.toTy .producer).subst (fun p i => (selectedPort stock i (!mode)).ty p)
  | .mixedInput term => if mode then term.subst (assignmentFromStock stock) else .any

private abbrev pickFormal {n : Nat} (g : OutputNetwork n) (mode : Bool) :=
  pickFormalFrom g.inventory mode

private def checkFormal {n : Nat} (g : OutputNetwork n) (mode : Bool)
    (d : Demand) (arg : OutputFormal n) : Bool := GroundCheck.accepts (pickFormal g mode arg) d

private theorem check_formal_exact {n : Nat} (g : OutputNetwork n) (mode : Bool)
    (arg : OutputFormal n) (d : Demand) :
    checkFormal g mode d arg = true ↔ Accepts CastTable.empty (pickFormal g mode arg) d :=
  GroundCheck.accepts_iff _ _

private theorem positive_guard_choice {n : Nat} (g : OutputNetwork n) (f : OutputFormal n) :
    pickFormal g true f = f.value (solveOutputNetwork g) .producer := by
  cases f with
  | bottom | fixed | slot | mixedInput => rfl
  | template term pos _ =>
    apply subst_agrees_away _ _ _ _ _ pos
    intro p i used
    cases p with
    | producer => rfl
    | demand => cases used


private theorem realize_compiled_guard {n : Nat} (g : OutputNetwork n) {a : Assignment n}
    (coherent : Intro.Compatible a) (valid : ∀ row ∈ g.bounds, Apply.Holds a row)
    (f : OutputFormal n) (d : Demand)
    (fits : Accepts CastTable.empty (f.value a .producer) d)
    (discharged : ∀ i q, OpenOutputTrace.ArgCheck.lower i q ∈
      (OpenOutputTrace.generalCompile (f.written .producer) d).getD [] →
      (port i true,q) ∈ g.inventory) :
    Accepts CastTable.empty (f.value (solveOutputNetwork g) .producer) d := by
  obtain ⟨clauses,compiled,holds⟩ := satisfies_compiled_plan a f d fits
  rw [← formal_subst]
  apply (OpenOutputTrace.general_compile_exact _ _ _).mp
  refine ⟨clauses,compiled,?_⟩
  intro c mem
  have used : OpenOutputTrace.ArgCheck.Holds a c := holds c mem
  cases c with
  | ground => exact used
  | upper i d =>
    apply (paired_lowers_accepts _ _).mpr
    intro cap isThere
    exact (arrives_producer _ _ _).mp (every_arrival_in_model g coherent valid isThere) _ _ used
  | lower i q =>
    exact source_admits_port g i true q (.inr (discharged i q (by simpa [compiled] using mem)))

private theorem model_passes_formal {n : Nat} (g : OutputNetwork n) {a : Assignment n}
    (coherent : Intro.Compatible a) (valid : ∀ row ∈ g.bounds, Apply.Holds a row)
    (mode : Bool) (cs : List (OutputFormal n × Demand))
    (requires : if mode then GuardChecks a cs else GuardUpper a cs)
    (f : OutputFormal n) (d : Demand) (used : (f,d) ∈ cs)
    (discharged : mode = true → ∀ i q, OpenOutputTrace.ArgCheck.lower i q ∈
      (OpenOutputTrace.generalCompile (f.written .producer) d).getD [] →
      (port i true,q) ∈ g.inventory) :
    checkFormal g mode d f = true := by
  apply (check_formal_exact g mode f d).mpr
  cases mode with
  | true =>
    rw [positive_guard_choice]
    exact realize_compiled_guard g coherent valid f d (requires f d used) (discharged rfl)
  | false =>
    cases f with
    | bottom => exact Order.never_accepts_all_demands _ _
    | fixed t =>
      exact requires (.fixed t) d used (t.ty .producer)
        (fun k q h => (t.paired CastTable.empty k q).mpr h)
    | slot i =>
      apply (paired_lowers_accepts _ _).mpr
      intro p scope
      have incoming := every_arrival_in_model g coherent valid scope
      exact requires (.slot i) d used p ((arrives_demand _ _ _).mp incoming)
    | template term pos neg =>
      let b := portAssignment g true
      have fits : Accepts CastTable.empty ((term.toTy .producer).subst b) ((term.toTy .demand).subst a) := by
        intro k q given
        exact (paired_annotation b (port_assignment_paired g true) term _ _ _).mpr
          (covariant_demand_empty a b (term.toTy .demand) neg
            (fun i k q obs => output_network_observation_maximum g a coherent valid .demand i k q obs) k q given)
      exact requires (.template term pos neg) d used _ fits
    | mixedInput written => exact requires (.mixedInput written) d used .any (FunctionOrder.acceptsAny _ _)



private def guardedCheckFrom {n : Nat} (stock : List (Fin (2*n) × MonoTy))
    (arc : GuardedOutputArc n) (mode : Bool) (p : MonoTy) : Bool :=
  match readGuards p arc.steps with
  | none => false
  | some (cs,_) => cs.all fun (f,d) => GroundCheck.accepts (pickFormalFrom stock mode f) d

private abbrev guardedCheck {n : Nat} (g : OutputNetwork n) :=
  guardedCheckFrom g.inventory

/-- Deterministic finite saturation, followed by local shape and guard
tests. No candidate assignment is tried or used to detect failure. -/
def checkOutputNetwork {n : Nat} (g : OutputNetwork n) : Bool :=
  let stock := g.inventory
  (g.arcs.all fun (arc,mode) =>
    (inventoryAtPort stock (port arc.origin false)).all (guardedCheckFrom stock arc mode)) &&
  (g.hard.all fun (i,d) => (inventoryAtPort stock (port i false)).all fun p => GroundCheck.accepts p d)

/-- Every model forces the actual signed pressure at each reached port.
An acceptance call inspects incoming *producer* values of its argument;
a subtype call inspects incoming *demand* values. -/
theorem output_network_check_necessary {n : Nat} (g : OutputNetwork n) (a : Assignment n)
    (coherent : Intro.Compatible a) (valid : ∀ row ∈ g.bounds, Apply.Holds a row) :
    checkOutputNetwork g = true := by
  apply Bool.and_eq_true_iff.mpr
  constructor
  · apply List.all_eq_true.mpr
    rintro ⟨arc,mode⟩ written
    apply List.all_eq_true.mpr
    intro p isCap
    have bound : arcBound arc mode ∈ g.bounds := by
      simp only [OutputNetwork.bounds,List.mem_append]
      exact .inl (.inr (List.mem_map.mpr ⟨(arc,mode),written,rfl⟩))
    obtain ⟨cs,out,read,tests,_⟩ := read_written_arc a arc mode p
      (every_arrival_in_model g coherent valid isCap) (valid _ bound)
    change guardedCheck g arc mode p = true
    unfold guardedCheck guardedCheckFrom
    rw [read]
    apply List.all_eq_true.mpr
    rintro ⟨f,d⟩ used
    apply model_passes_formal g coherent valid mode cs tests f d used
    intro accepts i q lower
    subst mode
    exact inventory_input_lower g arc written p out ((incoming_at_exact _ _ _).mp isCap) cs read f d used i q lower
  · apply List.all_eq_true.mpr
    rintro ⟨i,d⟩ written
    apply List.all_eq_true.mpr
    intro p isCap
    have bound : hardBound (i,d) ∈ g.bounds :=
      List.mem_append_right _ (List.mem_map.mpr ⟨(i,d),written,rfl⟩)
    have discharged : Accepts CastTable.empty (a .producer i) d := by
      simpa [hardBound,Apply.Holds,Ty.subst,MonomorphicCtor.subst_lift_closed] using valid _ bound
    apply (GroundCheck.accepts_iff _ _).mpr
    exact (arrives_producer _ _ _).mp (every_arrival_in_model g coherent valid isCap) _ _ discharged

private theorem arc_canonical_accepts {n : Nat} (g : OutputNetwork n)
    (yes : checkOutputNetwork g = true) (arc : GuardedOutputArc n) (mode : Bool)
    (used : (arc,mode) ∈ g.arcs) :
    Accepts CastTable.empty (solveOutputNetwork g .producer arc.origin)
      (chosenGuarded (pickFormal g mode) arc.steps ((atPort g arc.next mode).ty .demand)) := by
  apply (paired_lowers_accepts _ _).mpr
  intro p inside
  have pressure := List.all_eq_true.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).1 (arc,mode) used) p inside
  cases read : readGuards p arc.steps with
  | none => simp [guardedCheckFrom,read] at pressure
  | some tuple =>
    obtain ⟨cs,child⟩ := tuple
    apply (chosen_guarded_exact _ _ _ _).mpr
    refine ⟨cs,child,read,?_,?_⟩
    · intro f d requested
      have all : (cs.all fun (f,d) => checkFormal g mode d f) = true := by
        unfold guardedCheckFrom at pressure
        rw [read] at pressure
        exact pressure
      exact (check_formal_exact g mode f d).mp (List.all_eq_true.mp all (f,d) requested)
    · intro depth probe needed
      apply (output_leaves_observations child _ _ _).mpr
      intro value present
      have came := inventory_output_leaves g arc mode used p child ((incoming_at_exact _ _ _).mp inside)
        cs read value present
      exact source_admits_port g arc.next mode value (.inr came) depth probe needed

private theorem negative_guard_choice {n : Nat} (g : OutputNetwork n) (f : OutputFormal n)
    (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (pickFormal g false f) q ↔
      Probe.holdsAt c k (f.value (solveOutputNetwork g) .demand) q := by
  cases f with
  | bottom => exact ⟨fun _ => FunctionOrder.neverProbe _ _ _,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | fixed t => exact t.paired _ _ _
  | slot i => exact (atPort g i true).paired _ _ _
  | mixedInput term => cases k <;> cases q <;> exact Iff.rfl
  | template term _ neg =>
    have eq : (term.toTy .demand).subst (portAssignment g true) =
        (term.toTy .demand).subst (solveOutputNetwork g) := by
      apply subst_agrees_away _ _ _ _ _ neg
      intro p i used
      cases p with
      | producer => cases used
      | demand => rfl
    exact (paired_annotation (portAssignment g true) (port_assignment_paired g true) term c k q).trans
      (by rw [eq]; rfl)

theorem solve_output_network_realizes {n : Nat} (g : OutputNetwork n)
    (yes : checkOutputNetwork g = true) :
    ∀ row ∈ g.bounds, Apply.Holds (solveOutputNetwork g) row := by
  let a := solveOutputNetwork g
  intro row used
  change Apply.Holds a row
  simp only [OutputNetwork.bounds,List.mem_append] at used
  rcases used with (seed | edge) | hard
  · obtain ⟨⟨⟨i,p⟩,mode⟩,used,rfl⟩ := List.mem_map.mp seed
    have source : (port i mode,p) ∈ g.sources :=
      List.mem_map.mpr ⟨((i,p),mode),used,rfl⟩
    have covers : Accepts CastTable.empty p ((atPort g i mode).ty .demand) :=
      source_admits_port g i mode p (.inr (inventory_includes_source g source))
    cases mode with
    | false =>
      have exactOrder : Subtype p (a .producer i) :=
        paired_accepts_implies_subtype p _ _ (atPort g i false).paired covers
      simpa [capBound,Apply.Holds,Ty.subst,MonomorphicCtor.subst_lift_closed] using exactOrder
    | true =>
      simp only [capBound,Apply.Holds,Ty.subst,ite_true,MonomorphicCtor.subst_lift_closed]
      change Accepts CastTable.empty p ((atPort g i true).ty .demand)
      exact covers
  · obtain ⟨⟨arc,mode⟩,inGraph,rfl⟩ := List.mem_map.mp edge
    cases mode with
    | false =>
      have exactOrder : Subtype (a .producer arc.origin)
          (buildGuarded a .producer arc.steps (a .producer arc.next)) :=
        paired_accepts_implies_subtype _ _ _
          (chosen_guarded_pair a _ (negative_guard_choice g) arc.steps (atPort g arc.next false).paired)
          (arc_canonical_accepts g yes arc false inGraph)
      simpa [arcBound,Apply.Holds,Ty.subst] using exactOrder
    | true =>
      have read : pickFormal g true = fun f => f.value a .producer := funext (positive_guard_choice g)
      have performed := arc_canonical_accepts g yes arc true inGraph
      rw [read,chosen_guarded_eq] at performed
      simp only [arcBound,Apply.Holds,Ty.subst,ite_true,subst_guarded]
      change Accepts CastTable.empty (solveOutputNetwork g .producer arc.origin)
        (buildGuarded a .demand arc.steps ((atPort g arc.next true).ty .demand))
      exact performed
  · obtain ⟨⟨i,d⟩,there,rfl⟩ := List.mem_map.mp hard
    have passes : Accepts CastTable.empty (a .producer i) d := by
      apply (paired_lowers_accepts _ _).mpr
      intro p isCap
      exact (GroundCheck.accepts_iff _ _).mp
        (List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp yes).2 (i,d) there) p isCap)
    simpa [hardBound,Apply.Holds,Ty.subst,MonomorphicCtor.subst_lift_closed] using passes

theorem check_output_network_exact {n : Nat} (g : OutputNetwork n) (body : Ty (Fin n) .producer) :
    checkOutputNetwork g = true ↔ ∃ t, (⟨n,g.bounds,body⟩ : Scheme).Instance t := by
  constructor
  · intro okay
    let a := solveOutputNetwork g
    have all := solve_output_network_realizes g okay
    exact ⟨body.subst a,a,solve_output_network_coherent g,fun r mem => by cases r <;> exact all _ mem,rfl⟩
  · rintro ⟨t,a,coherent,rows,_⟩
    exact output_network_check_necessary g a coherent (fun r mem => by cases r <;> exact rows _ mem)

#print axioms checkOutputNetwork
#print axioms solveOutputNetwork
#print axioms solve_output_network_coherent
#print axioms check_output_network_exact

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

open ProjectionGraph.SignedPaths (ClosedCallDomain)

private def readFixedFormal {n : Nat} : {p : Polarity} → Ty (Fin n) p → Option ClosedCallDomain
  | .producer,t => (CloseWrittenType.close t).map ClosedCallDomain.normalize
  | .demand,t => do
    let demand ← CloseWrittenType.close t
    let producer ← representFormal demand
    some (ClosedCallDomain.normalize producer)

private def readPairedFormal {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : Option (OutputFormal n) :=
  match slotName t with
  | some i => some (.slot i)
  | none =>
    match readFixedFormal t with
    | some closed => some (.fixed closed)
    | none => do
      let term ← BoundlessLet.read t
      if hp : withoutViews (onlyNegative (fun _ => true)) (term.toTy .producer) = true then
        if hn : withoutViews (onlyPositive (fun _ => true)) (term.toTy .demand) = true then
          some (.template term hp hn)
        else none
      else none

private theorem read_fixed_formal_exact {n : Nat} (a : Assignment n) {p : Polarity}
    (t : Ty (Fin n) p) (d : ClosedCallDomain) (h : readFixedFormal t = some d)
    (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k (t.subst a) q ↔ Probe.holdsAt CastTable.empty k (d.ty p) q := by
  cases p with
  | producer =>
    cases ready : CloseWrittenType.close t with
    | none => simp [readFixedFormal,ready] at h
    | some producer =>
      have eq : ClosedCallDomain.normalize producer = d := by simpa [readFixedFormal,ready] using h
      subst d
      rw [CloseWrittenType.closed_subst _ _ ready a]
      exact ClosedCallDomain.normalize_observations producer k q
  | demand =>
    cases ready : CloseWrittenType.close t with
    | none => simp [readFixedFormal,ready] at h
    | some demand =>
      cases represented : representFormal demand with
      | none => simp [readFixedFormal,ready,represented] at h
      | some producer =>
        have eq : ClosedCallDomain.normalize producer = d := by
          simpa [readFixedFormal,ready,represented] using h
        subst d
        rw [CloseWrittenType.closed_subst _ _ ready a]
        exact (represent_formal_exact represented k q).symm.trans
          ((ClosedCallDomain.normalize_observations _ k q).trans
            ((ClosedCallDomain.normalize producer).paired _ k q))

private theorem read_paired_formal_exact {n : Nat} (a : Assignment n) {p : Polarity}
    (t : Ty (Fin n) p) (out : OutputFormal n) (h : readPairedFormal t = some out)
    (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k (t.subst a) q ↔
      Probe.holdsAt CastTable.empty k (out.value a p) q := by
  cases param : slotName t with
  | some i =>
    have same : OutputFormal.slot i = out := by simpa [readPairedFormal,param] using h
    subst out
    rw [slot_name_exact param]
    rfl
  | none =>
    cases read : readFixedFormal t with
    | none =>
      cases annRead : BoundlessLet.read t with
      | none => simp [readPairedFormal,param,read,annRead] at h
      | some term =>
        by_cases hp : withoutViews (onlyNegative (fun _ => true)) (term.toTy .producer) = true <;>
          by_cases hn : withoutViews (onlyPositive (fun _ => true)) (term.toTy .demand) = true <;>
          simp [readPairedFormal,param,read,annRead,hp,hn] at h
        subst out
        change _ ↔ Probe.holdsAt CastTable.empty k ((term.toTy p).subst a) q
        rw [BoundlessLet.reads_exact t term annRead]
    | some d =>
      have same : OutputFormal.fixed d = out := by simpa [readPairedFormal,param,read] using h
      subst out
      exact read_fixed_formal_exact a t d read k q

private def readFormal {n : Nat} : {p : Polarity} → Ty (Fin n) p → Option (OutputFormal n)
  | .producer,t => some ((readPairedFormal t).getD (.mixedInput t))
  | .demand,t => readPairedFormal t

private theorem read_formal_exact {n : Nat} (a : Assignment n) {p : Polarity}
    (t : Ty (Fin n) p) (out : OutputFormal n) (h : readFormal t = some out)
    (k : Nat) (q : Probe) :
    Probe.holdsAt CastTable.empty k (t.subst a) q ↔
      Probe.holdsAt CastTable.empty k (out.value a p) q := by
  cases p with
  | demand => exact read_paired_formal_exact a t out h k q
  | producer =>
    cases read : readPairedFormal t with
    | none =>
      have eq : OutputFormal.mixedInput t = out := by simpa [readFormal,read] using h
      subst out
      rfl
    | some view =>
      have eq : view = out := by simpa [readFormal,read] using h
      subst out
      exact read_paired_formal_exact a t view read k q

private def readGuardedEnd {n : Nat} {p : Polarity} : Ty (Fin n) p → Option (List (GuardedStep n) × Fin n)
  | .param i => some ([],i)
  | .record (.cons label payload .nil) => (readGuardedEnd payload).map fun (steps,i) => (.field label::steps,i)
  | .arrow domain out => do
    let formal ← readFormal domain
    let (steps,i) ← readGuardedEnd out
    some (.call formal::steps,i)
  | _ => none

private theorem read_guarded_end_exact {n : Nat} (a : Assignment n) {p : Polarity}
    (t : Ty (Fin n) p) (steps : List (GuardedStep n)) (i : Fin n)
    (read : readGuardedEnd t = some (steps,i)) :
    ∀ c k q, Probe.holdsAt c k (t.subst a) q ↔
      Probe.holdsAt c k (buildGuarded a p steps (a p i)) q := by
  have go : ∀ fuel (p : Polarity) (t : Ty (Fin n) p), GroundCheck.nodeCount t < fuel →
      ∀ steps i, readGuardedEnd t = some (steps,i) →
      ∀ c k q, Probe.holdsAt c k (t.subst a) q ↔
        Probe.holdsAt c k (buildGuarded a p steps (a p i)) q := by
    intro fuel
    induction fuel with
    | zero => intro _ _ contradiction; omega
    | succ fuel ih =>
      intro p t size steps i read c k q
      cases t with
      | param j =>
        have eq : ([] : List (GuardedStep n)) = steps ∧ j=i := by simpa [readGuardedEnd] using read
        obtain ⟨rfl,rfl⟩ := eq
        exact Iff.rfl
      | arrow domain out =>
        cases formal : readFormal domain with
        | none => simp [readGuardedEnd,formal] at read
        | some arg =>
          cases below : readGuardedEnd out with
          | none => simp [readGuardedEnd,formal,below] at read
          | some plan =>
            obtain ⟨tail,j⟩ := plan
            have eq : GuardedStep.call arg :: tail = steps ∧ j=i := by
              simpa [readGuardedEnd,formal,below] using read
            obtain ⟨rfl,rfl⟩ := eq
            have small : GroundCheck.nodeCount out < fuel := by
              simp only [GroundCheck.nodeCount] at size
              omega
            cases q with
            | call val probe =>
              cases k with
              | zero =>
                change (True ∧ Probe.holdsAt c 0 (out.subst a) probe) ↔
                  (True ∧ Probe.holdsAt c 0 (buildGuarded a p tail (a p j)) probe)
                exact and_congr Iff.rfl (ih _ out small _ _ below c 0 probe)
              | succ k =>
                change ((∀ test, Probe.holdsAt CastTable.empty k (domain.subst a) test →
                    Probe.holdsAt c k val test) ∧ Probe.holdsAt c (k+1) (out.subst a) probe) ↔
                  ((∀ test, Probe.holdsAt CastTable.empty k (arg.value a p.flip) test →
                    Probe.holdsAt c k val test) ∧
                    Probe.holdsAt c (k+1) (buildGuarded a p tail (a p j)) probe)
                apply and_congr _ (ih _ out small _ _ below c (k+1) probe)
                constructor
                · intro path test needed
                  exact path test ((read_formal_exact a domain arg formal k test).mpr needed)
                · intro path test needed
                  exact path test ((read_formal_exact a domain arg formal k test).mp needed)
            | _ => cases k <;> exact Iff.rfl
      | record fields =>
        cases fields with
        | nil => simp [readGuardedEnd] at read
        | cons label payload rest =>
          cases rest with
          | cons => simp [readGuardedEnd] at read
          | nil =>
            cases below : readGuardedEnd payload with
            | none => simp [readGuardedEnd,below] at read
            | some plan =>
              obtain ⟨tail,j⟩ := plan
              have eq : GuardedStep.field label :: tail = steps ∧ j=i := by
                simpa [readGuardedEnd,below] using read
              obtain ⟨rfl,rfl⟩ := eq
              have small : GroundCheck.nodeCount payload < fuel := by
                simp only [GroundCheck.nodeCount,GroundCheck.fieldCount] at size
                omega
              cases q with
              | field tag probe =>
                simp only [buildGuarded,Ty.subst,RecordTy.subst,CastExtension.holds_field,CastExtension.fieldAt]
                by_cases same : label=tag <;> simp [same,ih _ payload small _ _ below _ _ _]
              | _ => cases k <;> exact Iff.rfl
      | _ => simp [readGuardedEnd] at read
  exact go _ p t (Nat.lt_succ_self _) steps i read

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

private inductive WrittenOutputRow (n : Nat) where
  | cap (i : Fin n) (value : MonoTy) (acceptance : Bool)
  | edge (value : GuardedOutputArc n) (acceptance : Bool)
  | hard (i : Fin n) (need : Demand)

private def WrittenOutputRow.bound {n : Nat} : WrittenOutputRow n → Bound (Fin n)
  | .cap i value mode => capBound (i,value) mode
  | .edge arc mode => arcBound arc mode
  | .hard i d => hardBound (i,d)

private def readOutputRow {n : Nat} : Bound (Fin n) → Option (WrittenOutputRow n)
  | .accepts p d =>
    match slotName p with
    | none => do
      let src ← CloseWrittenType.close p
      let j ← slotName d
      some (.cap j src true)
    | some i =>
      match CloseWrittenType.close d with
      | some closed => some (.hard i closed)
      | none => (readGuardedEnd d).map fun (path,j) => .edge ⟨i,path,j⟩ true
  | .subtype p q =>
    match slotName p with
    | none => do
      let src ← CloseWrittenType.close p
      let j ← slotName q
      some (.cap j src false)
    | some i =>
      match readGuardedEnd q with
      | some (path,j) => some (.edge ⟨i,path,j⟩ false)
      | none => do
        let closed ← CloseWrittenType.close q
        let ann ← BoundlessLet.read closed
        some (.hard i (ann.toTy .demand))

private theorem read_output_row_exact {n : Nat} (a : Assignment n) (r : Bound (Fin n))
    (decoded : WrittenOutputRow n) (read : readOutputRow r = some decoded) :
    Apply.Holds a decoded.bound ↔ Apply.Holds a r := by
  cases r with
  | accepts p d =>
    cases left : slotName p with
    | none =>
      cases closed : CloseWrittenType.close p <;> cases right : slotName d <;>
        simp [readOutputRow,left,closed,right] at read
      subst decoded
      rw [slot_name_exact right]
      simp [WrittenOutputRow.bound,capBound,Apply.Holds,Ty.subst,
        MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ closed a]
    | some i =>
      cases closed : CloseWrittenType.close d with
      | some inner =>
        have eq : WrittenOutputRow.hard i inner = decoded := by simpa [readOutputRow,left,closed] using read
        subst decoded
        rw [slot_name_exact left]
        simp [WrittenOutputRow.bound,hardBound,Apply.Holds,Ty.subst,
          MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ closed a]
      | none =>
        cases endRead : readGuardedEnd d with
        | none => simp [readOutputRow,left,closed,endRead] at read
        | some plan =>
          obtain ⟨steps,j⟩ := plan
          have eq : WrittenOutputRow.edge ⟨i,steps,j⟩ true = decoded := by
            simpa [readOutputRow,left,closed,endRead] using read
          subst decoded
          rw [slot_name_exact left]
          change Accepts CastTable.empty (a .producer i)
              ((writeGuarded .demand steps (.param j)).subst a) ↔
            Accepts CastTable.empty (a .producer i) (d.subst a)
          rw [subst_guarded]
          exact forall_congr' fun k => forall_congr' fun q =>
            imp_congr ((read_guarded_end_exact a d steps j endRead _ _ _).symm) Iff.rfl
  | subtype p q =>
    cases left : slotName p with
    | none =>
      cases closed : CloseWrittenType.close p <;> cases right : slotName q <;>
        simp [readOutputRow,left,closed,right] at read
      subst decoded
      rw [slot_name_exact right]
      simp [WrittenOutputRow.bound,capBound,Apply.Holds,Ty.subst,
        MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ closed a]
    | some i =>
      cases endRead : readGuardedEnd q with
      | some plan =>
        obtain ⟨steps,j⟩ := plan
        have eq : WrittenOutputRow.edge ⟨i,steps,j⟩ false = decoded := by
          simpa [readOutputRow,left,endRead] using read
        subst decoded
        rw [slot_name_exact left]
        change Subtype (a .producer i) ((writeGuarded .producer steps (.param j)).subst a) ↔
          Subtype (a .producer i) (q.subst a)
        rw [subst_guarded]
        have same := read_guarded_end_exact a q steps j endRead
        constructor
        · intro sub c d holds
          exact sub c d (fun k probe need => (same c k probe).mp (holds k probe need))
        · intro sub c d holds
          exact sub c d (fun k probe need => (same c k probe).mpr (holds k probe need))
      | none =>
        cases closed : CloseWrittenType.close q with
        | none => simp [readOutputRow,left,endRead,closed] at read
        | some target =>
          cases annRead : BoundlessLet.read target with
          | none => simp [readOutputRow,left,endRead,closed,annRead] at read
          | some ann =>
            have same : WrittenOutputRow.hard i (ann.toTy .demand) = decoded := by
              simpa [readOutputRow,left,endRead,closed,annRead] using read
            subst decoded
            rw [slot_name_exact left]
            change Accepts CastTable.empty (a .producer i) ((MonomorphicCtor.liftClosed _).subst a) ↔
              Subtype (a .producer i) (q.subst a)
            rw [MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ closed a,
              ← BoundlessLet.reads_exact target ann annRead]
            exact (subtype_to_rigid_iff _ _).symm

private def OutputNetwork.prepend {n : Nat} (row : WrittenOutputRow n) (g : OutputNetwork n) :
    OutputNetwork n :=
  match row with
  | .cap i p m => {g with seeds := ((i,p),m)::g.seeds}
  | .edge arc m => {g with arcs := (arc,m)::g.arcs}
  | .hard i d => {g with hard := (i,d)::g.hard}

private theorem prepend_output_rows {n : Nat} (a : Assignment n) (r : WrittenOutputRow n)
    (g : OutputNetwork n) :
    (∀ row ∈ (g.prepend r).bounds, Apply.Holds a row) ↔
      Apply.Holds a r.bound ∧ ∀ row ∈ g.bounds, Apply.Holds a row := by
  have member (q : Bound (Fin n)) : q ∈ (g.prepend r).bounds ↔ q = r.bound ∨ q ∈ g.bounds := by
    cases r <;> simp only [OutputNetwork.prepend,OutputNetwork.bounds,WrittenOutputRow.bound,
      List.map_cons,List.mem_append,List.mem_cons,or_assoc,or_left_comm,or_comm]
  simp only [member,or_imp,forall_and,forall_eq]

private def readOutputRows {n : Nat} : List (Bound (Fin n)) → Option (OutputNetwork n)
  | [] => some ⟨[],[],[]⟩
  | r::rest => do
    let code ← readOutputRow r
    let later ← readOutputRows rest
    some (later.prepend code)

private theorem read_output_rows_exact {n : Nat} (a : Assignment n)
    (rows : List (Bound (Fin n))) (g : OutputNetwork n) (read : readOutputRows rows = some g) :
    (∀ r ∈ g.bounds, Apply.Holds a r) ↔ ∀ r ∈ rows, Apply.Holds a r := by
  induction rows generalizing g with
  | nil =>
    have eq : (⟨[],[],[]⟩ : OutputNetwork n) = g := Option.some.inj read
    subst g
    simp [OutputNetwork.bounds]
  | cons r rest ih =>
    cases head : readOutputRow r <;> cases tail : readOutputRows rest <;>
      simp [readOutputRows,head,tail] at read
    subst g
    rw [prepend_output_rows,read_output_row_exact a _ _ head,ih _ tail]
    exact List.forall_mem_cons.symm

def readOutputNetwork (s : Scheme) : Option (OutputNetwork s.parameters) :=
  readOutputRows s.bounds


private def directClosedOrigin {n : Nat} : Bound (Fin n) → Option MonoTy
  | .accepts p q => if (slotName q).isSome then none else CloseWrittenType.close p
  | .subtype p q => if (slotName q).isSome then none else CloseWrittenType.close p

private def oldOrigin {n m : Nat} (i : Fin n) : Fin (n+m) :=
  Fin.castLE (Nat.le_add_right n m) i

private def newOrigin {n m : Nat} (i : Fin m) : Fin (n+m) :=
  ⟨n+i.val,by have := i.isLt; omega⟩

private def raiseOrigin {n m : Nat} {p : Polarity} (t : Ty (Fin n) p) : Ty (Fin (n+m)) p :=
  t.subst (fun _ i => .param (oldOrigin i))

private def restrictOrigins {n m : Nat} (a : Assignment (n+m)) : Assignment n :=
  fun p i => a p (oldOrigin i)

private theorem raised_origin_subst {n m : Nat} (a : Assignment (n+m))
    {p : Polarity} (t : Ty (Fin n) p) :
    (raiseOrigin t).subst a = t.subst (restrictOrigins a) :=
  Intro.subst_comp _ _ _

private def relinkOrigin {n m : Nat} (row : Bound (Fin n)) (p : Ty (Fin (n+m)) .producer) :
    Bound (Fin (n+m)) :=
  match row with
  | .accepts _ q => .accepts p (raiseOrigin q)
  | .subtype _ q => .subtype p (raiseOrigin q)

private def boundOrigin {n : Nat} : Bound (Fin n) → Ty (Fin n) .producer
  | .accepts p _ | .subtype p _ => p

private theorem origin_closed_subst {n : Nat} (r : Bound (Fin n)) (a : Assignment n) (p : MonoTy)
    (h : directClosedOrigin r = some p) : (boundOrigin r).subst a = p := by
  have eq : CloseWrittenType.close (boundOrigin r) = some p := by
    cases r with
    | accepts l t =>
      by_cases named : (slotName t).isSome <;> simp_all [directClosedOrigin,boundOrigin]
    | subtype l t =>
      by_cases named : (slotName t).isSome <;> simp_all [directClosedOrigin,boundOrigin]
  exact CloseWrittenType.closed_subst _ _ eq a

private theorem relink_original_origin {n m : Nat} (a : Assignment (n+m)) (row : Bound (Fin n)) :
    Apply.Holds a (relinkOrigin row (raiseOrigin (boundOrigin row))) ↔
      Apply.Holds (restrictOrigins a) row := by
  cases row <;> simp [relinkOrigin,boundOrigin,Apply.Holds,raised_origin_subst]

private theorem relink_fixed_origin {n m : Nat} (a : Assignment (n+m))
    (row : Bound (Fin n)) (p : Ty (Fin (n+m)) .producer)
    (equal : p.subst a = (boundOrigin row).subst (restrictOrigins a)) :
    Apply.Holds a (relinkOrigin row p) ↔ Apply.Holds (restrictOrigins a) row := by
  cases row <;>
    simp only [relinkOrigin,boundOrigin] at equal ⊢ <;>
    simp [Apply.Holds,raised_origin_subst,equal]

private theorem relink_lower_origin {n m : Nat} (a : Assignment (n+m))
    (row : Bound (Fin n)) (p : Ty (Fin (n+m)) .producer)
    (lower : Subtype ((boundOrigin row).subst (restrictOrigins a)) (p.subst a))
    (constraint : Apply.Holds a (relinkOrigin row p)) :
    Apply.Holds (restrictOrigins a) row := by
  cases row with
  | accepts origin required =>
    have needs : Accepts CastTable.empty (p.subst a) (required.subst (restrictOrigins a)) := by
      simpa [relinkOrigin,Apply.Holds,raised_origin_subst] using constraint
    exact lower CastTable.empty _ needs
  | subtype origin demand =>
    have needs : Subtype (p.subst a) (demand.subst (restrictOrigins a)) := by
      simpa [relinkOrigin,Apply.Holds,raised_origin_subst] using constraint
    exact Order.subtype_trans lower needs

private def factorOrigin {n : Nat} (rows : List (Bound (Fin n))) (i : Fin rows.length) :
    List (Bound (Fin (n+rows.length))) :=
  let row := rows[i.val]
  match directClosedOrigin row with
  | none => [relinkOrigin row (raiseOrigin (boundOrigin row))]
  | some p =>
    let x : Ty (Fin (n+rows.length)) .producer := .param (newOrigin i)
    [.subtype (MonomorphicCtor.liftClosed p) x,relinkOrigin row x]

private def factorOriginsAlways (s : Scheme) : Scheme :=
  ⟨s.parameters+s.bounds.length,
   (List.finRange s.bounds.length).flatMap (factorOrigin s.bounds),
   raiseOrigin s.body⟩

private def fillNewOrigins {n : Nat} (rows : List (Bound (Fin n)))
    (a : Assignment n) (p : Polarity) (i : Fin (n+rows.length)) : Ty Empty p :=
  if h : i.val < n then a p ⟨i.val,h⟩
  else match p with
    | .demand => .never
    | .producer => (rows[i.val - n]?.bind directClosedOrigin).getD .any

private theorem filled_old_origins {n : Nat} (rows : List (Bound (Fin n))) (a : Assignment n) :
    restrictOrigins (fillNewOrigins rows a) = a := by
  funext p i
  simp [restrictOrigins,fillNewOrigins,oldOrigin,i.isLt]

private theorem filled_new_origin {n : Nat} (rows : List (Bound (Fin n)))
    (a : Assignment n) (i : Fin rows.length) (p : MonoTy)
    (source : directClosedOrigin rows[i.val] = some p) :
    fillNewOrigins rows a .producer (newOrigin i) = p := by
  have bound : ¬ n+i.val<n := by omega
  simp [fillNewOrigins,newOrigin,bound,i.isLt,source]

private theorem fill_origins_coherent {n : Nat} (rows : List (Bound (Fin n)))
    (a : Assignment n) (well : Intro.Compatible a) :
    Intro.Compatible (fillNewOrigins rows a) := by
  intro i casts depth obs got
  by_cases old : i.val<n
  · simpa [fillNewOrigins,old] using well ⟨i.val,old⟩ casts depth obs
      (by simpa [fillNewOrigins,old] using got)
  · simpa [fillNewOrigins,old] using (FunctionOrder.neverProbe (p:=.demand) casts depth obs)

private theorem factor_origins_always_exact (s : Scheme) (t : MonoTy) :
    (factorOriginsAlways s).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,coherent,all,result⟩
    refine ⟨restrictOrigins a,fun i => coherent (oldOrigin i),?_,?_⟩
    · intro old used
      obtain ⟨j,lt,read⟩ := List.mem_iff_getElem.mp used
      let i : Fin s.bounds.length := ⟨j,lt⟩
      have endpoint : s.bounds[i.val] = old := read
      have get (row : Bound (Fin (s.parameters+s.bounds.length))) (seen : row ∈ factorOrigin s.bounds i) :
          Apply.Holds a row := by
        have visible : row ∈ (factorOriginsAlways s).bounds :=
          List.mem_flatMap.mpr ⟨i,by simp,seen⟩
        cases row <;> exact all _ visible
      cases h : directClosedOrigin old with
      | none =>
        have after := get (relinkOrigin old (raiseOrigin (boundOrigin old))) (by simp [factorOrigin,endpoint,h])
        have used := (relink_original_origin a old).mp after
        cases old <;> exact used
      | some p =>
        let q : Ty (Fin (s.parameters+s.bounds.length)) .producer := .param (newOrigin i)
        have seed : Apply.Holds a (.subtype (MonomorphicCtor.liftClosed p) q) :=
          get _ (by simp only [factorOrigin,endpoint,h,q]; exact List.mem_cons_self)
        have next : Apply.Holds a (relinkOrigin old q) :=
          get _ (by simp [factorOrigin,endpoint,h,q])
        have lower : Subtype ((boundOrigin old).subst (restrictOrigins a)) (q.subst a) := by
          rw [origin_closed_subst old _ p h]
          simpa [Apply.Holds,MonomorphicCtor.subst_lift_closed] using seed
        have used := relink_lower_origin a old q lower next
        cases old <;> exact used
    · change (raiseOrigin s.body).subst a = t at result
      exact (raised_origin_subst a s.body).symm.trans result
  · rintro ⟨a,coherent,all,result⟩
    let b := fillNewOrigins s.bounds a
    have orig : restrictOrigins b = a := filled_old_origins _ _
    refine ⟨b,fill_origins_coherent _ _ coherent,?_,?_⟩
    · intro new used
      obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp used
      let old := s.bounds[i.val]
      have premises (row : Bound (Fin s.parameters)) (found : row ∈ s.bounds) : Apply.Holds a row := by
        cases row <;> exact all _ found
      have valid : Apply.Holds a old := premises old (List.getElem_mem (n:=i.val) i.isLt)
      have transported : Apply.Holds (restrictOrigins b) old := by simpa only [orig] using valid
      have final : Apply.Holds b new := by
        cases h : directClosedOrigin old with
        | none =>
          have eq : new = relinkOrigin old (raiseOrigin (boundOrigin old)) := by
            apply List.mem_singleton.mp
            change new ∈ factorOrigin s.bounds i at mem
            unfold factorOrigin at mem
            change new ∈ (match directClosedOrigin old with | none => _ | some _ => _) at mem
            rw [h] at mem
            exact mem
          subst new
          exact (relink_original_origin b old).mpr transported
        | some p =>
          let slot : Ty (Fin (s.parameters+s.bounds.length)) .producer := .param (newOrigin i)
          have found : slot.subst b = p := filled_new_origin _ _ _ _ h
          have variants : new = .subtype (MonomorphicCtor.liftClosed p) slot ∨ new = relinkOrigin old slot := by
            change new ∈ factorOrigin s.bounds i at mem
            unfold factorOrigin at mem
            change new ∈ (match directClosedOrigin old with | none => _ | some _ => _) at mem
            rw [h] at mem
            rcases List.mem_cons.mp mem with left | right
            · exact Or.inl left
            · exact Or.inr (List.mem_singleton.mp right)
          rcases variants with rfl | rfl
          · change Subtype ((MonomorphicCtor.liftClosed p).subst b) (slot.subst b)
            rw [MonomorphicCtor.subst_lift_closed,found]
            exact Order.subtype_refl _
          · have same : slot.subst b = (boundOrigin old).subst (restrictOrigins b) :=
              found.trans (origin_closed_subst old _ p h).symm
            exact (relink_fixed_origin b old slot same).mpr transported
      cases new <;> exact final
    · simpa [factorOriginsAlways,raised_origin_subst,orig] using result

/-- Factor closed left sides through private fresh producer slots.  The
unconditional test only avoids widening a packet with no selected rows. -/
def factorClosedOrigins (s : Scheme) : Scheme :=
  if s.bounds.any (fun r => (directClosedOrigin r).isSome) then factorOriginsAlways s else s

theorem factor_closed_origins_exact (s : Scheme) (t : MonoTy) :
    (factorClosedOrigins s).Instance t ↔ s.Instance t := by
  unfold factorClosedOrigins
  split
  · exact factor_origins_always_exact s t
  · rfl

#print axioms factorClosedOrigins
#print axioms factor_closed_origins_exact


private theorem profile_below_arrow (p : MonoTy) (view : CallProfile)
    (read : callProfile p = some view) :
    Subtype p (.arrow view.formal view.output) := by
  apply FunctionOrder.subtype_of_probes
  intro casts depth test observed
  cases test with
  | trivial => exact CastExtension.triv _ _ _
  | call arg response =>
    apply (call_profile_exact _ _ _ _ _).mpr
    refine ⟨view,read,?_,?_⟩
    · cases depth <;> exact observed.1
    · cases depth <;> exact observed.2
  | _ => cases depth <;> cases observed

private theorem live_call_output_below (p r : MonoTy) (test : Subtype p (.arrow .never r)) :
    ∃ view, callProfile p = some view ∧ Subtype view.output r := by
  let a : Assignment 0 := fun _ i => Fin.elim0 i
  have structurally : Subtype p (buildGuarded a .producer [.call .bottom] r) := test
  obtain ⟨checks,child,found,_,out⟩ := guarded_below_projects a p r [.call .bottom] structurally
  cases h : callProfile p with
  | none => simp [readGuards,h] at found
  | some view =>
    have next : view.output = child := by
      have both : ([((OutputFormal.bottom : OutputFormal 0), view.formal)],view.output) = (checks,child) := by
        simpa [readGuards,h] using found
      exact congrArg Prod.snd both
    exact ⟨view,rfl,next.symm ▸ out⟩

/-- Existential elimination of a hidden call-argument demand shared by
arbitrarily many supplied producers and all-cast call edges.  The return
constraints are not replaced by empty-table acceptance. -/
theorem hidden_call_demand_exact (args : List MonoTy) (calls : List (MonoTy × MonoTy)) :
    (∃ d : Demand, (∀ a ∈ args, Accepts CastTable.empty a d) ∧
      ∀ call ∈ calls, Subtype call.1 (.arrow d call.2)) ↔
    ∀ call ∈ calls, Subtype call.1 (.arrow .never call.2) ∧
      ∀ a ∈ args, Accepts CastTable.empty call.1 (.arrow a .any) := by
  constructor
  · rintro ⟨d,allowed,callsValid⟩ call written
    refine ⟨Order.subtype_trans (callsValid call written)
      (FunctionOrder.arrow_domain call.2 (fun k q _ => FunctionOrder.neverProbe _ _ _)),?_⟩
    intro a used
    exact callsValid call written CastTable.empty _
      (FunctionOrder.arrow_accepts_intro _ _ _ _ _ (allowed a used) (FunctionOrder.acceptsAny _ _))
  · intro checks
    let d := canonicalGreat (joinLower args)
    have greatest : GreatestDemand (joinLower args) d := canonical_greatest (joinLower args)
    refine ⟨d,(join_lower_exact _ _).mp greatest.1,?_⟩
    intro call present
    obtain ⟨outputTests,argTests⟩ := checks call present
    obtain ⟨view,read,results⟩ := live_call_output_below call.1 call.2 outputTests
    have everyArg : ∀ a ∈ args, Accepts CastTable.empty a view.formal := by
      intro a written
      obtain ⟨found,same,ok,_⟩ := (call_profile_accepts_empty _ _ _).mp (argTests a written)
      rw [read] at same
      cases same
      exact ok
    have covered : DemandContainment.Includes view.formal d :=
      greatest.2 view.formal ((join_lower_exact _ _).mpr everyArg)
    exact Order.subtype_trans (profile_below_arrow call.1 view read)
      (Order.subtype_trans (FunctionOrder.arrow_domain view.output (covered CastTable.empty))
        (FunctionOrder.arrow_result results d))

#print axioms hidden_call_demand_exact


private abbrev WrittenCall (n : Nat) := Ty (Fin n) .producer × Ty (Fin n) .producer

private def directHiddenCall {n : Nat} (i : Fin n) : Bound (Fin n) → Option (WrittenCall n)
  | .subtype f (.arrow (.param j) r) => if j=i then some (f,r) else none
  | _ => none

private theorem direct_hidden_call_exact {n : Nat} {i : Fin n} {row : Bound (Fin n)} {call : WrittenCall n}
    (h : directHiddenCall i row = some call) :
    row = .subtype call.1 (.arrow (.param i) call.2) := by
  cases row with
  | accepts p q => contradiction
  | subtype p q =>
    cases q <;> simp [directHiddenCall] at h
    rename_i input output
    cases input <;> simp at h
    obtain ⟨rfl,rfl⟩ := h
    rfl

private def skipsSlot {n : Nat} (i : Fin n) {p : Polarity} (t : Ty (Fin n) p) : Bool :=
  withoutViews (fun _ j => decide (j=i)) t

private def skipsBoundSlot {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .accepts p q => skipsSlot i p && skipsSlot i q
  | .subtype p q => skipsSlot i p && skipsSlot i q

private def cleanHiddenRow {n : Nat} (i : Fin n) (row : Bound (Fin n)) : Bool :=
  match directDemandInput i row, directHiddenCall i row with
  | some v,_ => skipsSlot i v
  | none,some (p,r) => skipsSlot i p && skipsSlot i r
  | none,none => skipsBoundSlot i row

private def hardHiddenRest {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filter fun b => (directDemandInput i b).isNone && (directHiddenCall i b).isNone

private def writtenHiddenArgs {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filterMap (directDemandInput i)

private def writtenHiddenCalls {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filterMap (directHiddenCall i)

private def hiddenSplitRows {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) : List (Bound (Fin n)) :=
  hardHiddenRest i rows ++ (writtenHiddenCalls i rows).flatMap (fun (p,r) =>
    .subtype p (.arrow .never r) ::
      (writtenHiddenArgs i rows).map (fun v => .accepts p (.arrow v (.param i))))

private def assignHiddenSlot {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    (p : Polarity) (j : Fin n) : Ty Empty p :=
  if j=i then match p with | .producer => .any | .demand => d
  else a p j

private theorem hidden_slot_subst {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    {p : Polarity} (t : Ty (Fin n) p) (safe : skipsSlot i t = true) :
    t.subst (assignHiddenSlot a i d) = t.subst a := by
  apply subst_agrees_away _ _ _ _ _ safe
  intro p j unused
  have ne : j ≠ i := of_decide_eq_false unused
  simp [assignHiddenSlot,ne]

private theorem hidden_bound_subst {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    (b : Bound (Fin n)) (safe : skipsBoundSlot i b = true) :
    Apply.Holds (assignHiddenSlot a i d) b ↔ Apply.Holds a b := by
  cases b with
  | accepts p q =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    simp [Apply.Holds,hidden_slot_subst a i d p l,hidden_slot_subst a i d q r]
  | subtype p q =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe
    simp [Apply.Holds,hidden_slot_subst a i d p l,hidden_slot_subst a i d q r]

private theorem hidden_coherent {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand)
    (coherent : Intro.Compatible a) : Intro.Compatible (assignHiddenSlot a i d) := by
  intro j casts depth obs held
  by_cases same : j=i
  · subst j
    have fromAny : Probe.holdsAt casts depth (.any : MonoTy) obs := by
      simpa [assignHiddenSlot] using held
    have desired : Probe.holdsAt casts depth d obs := by
      cases depth <;> cases obs <;> first | exact CastExtension.triv _ _ _ | cases fromAny
    simpa [assignHiddenSlot] using desired
  · have valid : Probe.holdsAt casts depth (a .producer j) obs := by
      simpa [assignHiddenSlot,same] using held
    simpa [assignHiddenSlot,same] using coherent j casts depth obs valid

private theorem untouched_hidden_safe {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (safe : ∀ row ∈ rows, cleanHiddenRow i row = true)
    (b : Bound (Fin n)) (mem : b ∈ hardHiddenRest i rows) : skipsBoundSlot i b = true := by
  obtain ⟨member,skipped⟩ := List.mem_filter.mp mem
  have input : directDemandInput i b = none := by
    cases q : directDemandInput i b <;> simp [q] at skipped ⊢
  have target : directHiddenCall i b = none := by
    cases q : directHiddenCall i b <;> simp [q] at skipped ⊢
  simpa [cleanHiddenRow,input,target] using safe b member

private theorem hidden_arg_safe {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (safe : ∀ row ∈ rows, cleanHiddenRow i row = true)
    (a : Ty (Fin n) .producer) (mem : a ∈ writtenHiddenArgs i rows) :
    skipsSlot i a = true := by
  obtain ⟨b,member,seen⟩ := List.mem_filterMap.mp mem
  simpa [cleanHiddenRow,seen] using safe b member

private theorem hidden_call_safe {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (safe : ∀ row ∈ rows, cleanHiddenRow i row = true)
    (call : WrittenCall n) (mem : call ∈ writtenHiddenCalls i rows) :
    skipsSlot i call.1 = true ∧ skipsSlot i call.2 = true := by
  obtain ⟨row,member,seen⟩ := List.mem_filterMap.mp mem
  have guarded := safe row member
  have noInput : directDemandInput i row = none := by
    rw [direct_hidden_call_exact seen]
    rfl
  simpa [cleanHiddenRow,noInput,seen] using guarded

private theorem original_hidden_rows {n : Nat} (a : Assignment n) (i : Fin n)
    (rows : List (Bound (Fin n))) :
    (∀ b ∈ rows, Apply.Holds a b) ↔
      (∀ b ∈ hardHiddenRest i rows, Apply.Holds a b) ∧
      (∀ v ∈ writtenHiddenArgs i rows, Accepts CastTable.empty (v.subst a) (a .demand i)) ∧
      ∀ call ∈ writtenHiddenCalls i rows,
        Subtype (call.1.subst a) (.arrow (a .demand i) (call.2.subst a)) := by
  constructor
  · intro valid
    refine ⟨fun b seen => valid b (List.mem_filter.mp seen).1,?_,?_⟩
    · intro v seen
      obtain ⟨b,member,got⟩ := List.mem_filterMap.mp seen
      have proof := valid b member
      rw [direct_input_exact got] at proof
      exact proof
    · intro call seen
      obtain ⟨b,member,got⟩ := List.mem_filterMap.mp seen
      have proof := valid b member
      rw [direct_hidden_call_exact got] at proof
      exact proof
  · rintro ⟨untouched,inputs,calls⟩ b mem
    cases inp : directDemandInput i b with
    | some v =>
      have useful := inputs v (List.mem_filterMap.mpr ⟨b,mem,inp⟩)
      rw [direct_input_exact inp]
      exact useful
    | none =>
      cases c : directHiddenCall i b with
      | some call =>
        have useful := calls call (List.mem_filterMap.mpr ⟨b,mem,c⟩)
        rw [direct_hidden_call_exact c]
        exact useful
      | none =>
        exact untouched b (List.mem_filter.mpr ⟨mem,by simp [inp,c]⟩)

private theorem split_hidden_rows {n : Nat} (a : Assignment n) (i : Fin n)
    (rows : List (Bound (Fin n))) :
    (∀ b ∈ hiddenSplitRows i rows, Apply.Holds a b) ↔
      (∀ b ∈ hardHiddenRest i rows, Apply.Holds a b) ∧
      ∀ call ∈ writtenHiddenCalls i rows,
        Subtype (call.1.subst a) (.arrow .never (call.2.subst a)) ∧
        ∀ v ∈ writtenHiddenArgs i rows,
          Accepts CastTable.empty (call.1.subst a) (.arrow (v.subst a) (a .demand i)) := by
  constructor
  · intro valid
    refine ⟨fun b h => valid b (List.mem_append_left _ h),?_⟩
    rintro ⟨p,r⟩ seen
    refine ⟨?_,?_⟩
    · exact valid _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨(p,r),seen,List.mem_cons_self⟩))
    · intro v used
      exact valid _ (List.mem_append_right _ (List.mem_flatMap.mpr
        ⟨(p,r),seen,List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v,used,rfl⟩)⟩))
  · rintro ⟨untouched,split⟩ b mem
    rcases List.mem_append.mp mem with rest | fact
    · exact untouched b rest
    · obtain ⟨⟨p,r⟩,shown,what⟩ := List.mem_flatMap.mp fact
      rcases List.mem_cons.mp what with rfl | arg
      · exact (split (p,r) shown).1
      · obtain ⟨v,used,rfl⟩ := List.mem_map.mp arg
        exact (split (p,r) shown).2 v used


private theorem hidden_call_at_assignment_exact {n : Nat} (a : Assignment n)
    (args : List (Ty (Fin n) .producer)) (calls : List (WrittenCall n)) :
    (∃ d : Demand, (∀ v ∈ args, Accepts CastTable.empty (v.subst a) d) ∧
      ∀ call ∈ calls, Subtype (call.1.subst a) (.arrow d (call.2.subst a))) ↔
    ∀ call ∈ calls, Subtype (call.1.subst a) (.arrow .never (call.2.subst a)) ∧
      ∀ v ∈ args, Accepts CastTable.empty (call.1.subst a) (.arrow (v.subst a) .any) := by
  simpa only [List.forall_mem_map] using hidden_call_demand_exact (args.map (Ty.subst a))
    (calls.map (fun c => (c.1.subst a,c.2.subst a)))

private theorem accepts_forget_return (p arg : MonoTy) (d : Demand)
    (h : Accepts CastTable.empty p (.arrow arg d)) :
    Accepts CastTable.empty p (.arrow arg .any) := by
  obtain ⟨view,read,accepted,_⟩ := (call_profile_accepts_empty _ _ _).mp h
  exact (call_profile_accepts_empty _ _ _).mpr
    ⟨view,read,accepted,FunctionOrder.acceptsAny _ _⟩

private def RowsModel {n : Nat} (rows : List (Bound (Fin n))) (body : Ty (Fin n) .producer)
    (t : MonoTy) : Prop :=
  ∃ a : Assignment n, Intro.Compatible a ∧ (∀ b ∈ rows, Apply.Holds a b) ∧ body.subst a = t

private theorem scheme_rows_model (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ RowsModel s.bounds s.body t := by
  constructor <;> rintro ⟨a,coh,bounds,result⟩ <;>
    exact ⟨a,coh,fun b mem => by cases b <;> exact bounds _ mem,result⟩

private theorem hidden_split_exact {n : Nat} (i : Fin n)
    (rows : List (Bound (Fin n))) (body : Ty (Fin n) .producer)
    (safeBody : skipsSlot i body = true)
    (safe : ∀ b ∈ rows, cleanHiddenRow i b = true) (t : MonoTy) :
    RowsModel (hiddenSplitRows i rows) body t ↔ RowsModel rows body t := by
  constructor
  · rintro ⟨a,coherent,valid,result⟩
    obtain ⟨unmoved,branches⟩ := (split_hidden_rows a i rows).mp valid
    have normalized : ∀ call ∈ writtenHiddenCalls i rows,
        Subtype (call.1.subst a) (.arrow .never (call.2.subst a)) ∧
        ∀ v ∈ writtenHiddenArgs i rows, Accepts CastTable.empty (call.1.subst a) (.arrow (v.subst a) .any) := by
      intro call used
      obtain ⟨out,fits⟩ := branches call used
      exact ⟨out,fun v mem => accepts_forget_return _ _ _ (fits v mem)⟩
    obtain ⟨d,supplies,calls⟩ := (hidden_call_at_assignment_exact a _ _).mpr normalized
    let b := assignHiddenSlot a i d
    refine ⟨b,hidden_coherent a i d coherent,(original_hidden_rows b i rows).mpr ⟨?_,?_,?_⟩,
      (hidden_slot_subst a i d body safeBody).trans result⟩
    · intro old used
      exact (hidden_bound_subst a i d old (untouched_hidden_safe _ _ safe _ used)).mpr
        (unmoved old used)
    · intro v used
      simpa only [b,hidden_slot_subst a i d v (hidden_arg_safe _ _ safe _ used),
        assignHiddenSlot, ite_true, eq_self] using supplies v used
    · intro call used
      have h := hidden_call_safe i rows safe call used
      simpa only [b,hidden_slot_subst a i d call.1 h.1,hidden_slot_subst a i d call.2 h.2,
        assignHiddenSlot, ite_true, eq_self] using calls call used
  · rintro ⟨a,coherent,valid,result⟩
    obtain ⟨unmoved,inputs,calls⟩ := (original_hidden_rows a i rows).mp valid
    have normalized := (hidden_call_at_assignment_exact a _ _).mp ⟨a .demand i,inputs,calls⟩
    let b := assignHiddenSlot a i .any
    refine ⟨b,hidden_coherent a i .any coherent,(split_hidden_rows b i rows).mpr ⟨?_,?_⟩,
      (hidden_slot_subst a i .any body safeBody).trans result⟩
    · intro old used
      exact (hidden_bound_subst a i .any old (untouched_hidden_safe _ _ safe _ used)).mpr
        (unmoved old used)
    · intro call used
      have h := hidden_call_safe i rows safe call used
      have allowed := normalized call used
      refine ⟨?_,?_⟩
      · simpa only [b,hidden_slot_subst a i .any call.1 h.1,hidden_slot_subst a i .any call.2 h.2] using allowed.1
      · intro v usedV
        simpa only [b,hidden_slot_subst a i .any call.1 h.1,
          hidden_slot_subst a i .any v (hidden_arg_safe _ _ safe _ usedV),assignHiddenSlot, ite_true, eq_self] using
          allowed.2 v usedV

private def factorOneArgument {n : Nat} (body : Ty (Fin n) .producer)
    (rows : List (Bound (Fin n))) (i : Fin n) : List (Bound (Fin n)) :=
  if skipsSlot i body && rows.all (cleanHiddenRow i) &&
      !(writtenHiddenArgs i rows).isEmpty && !(writtenHiddenCalls i rows).isEmpty then
    hiddenSplitRows i rows
  else rows

private theorem factor_one_argument_exact {n : Nat} (body : Ty (Fin n) .producer)
    (rows : List (Bound (Fin n))) (i : Fin n) (t : MonoTy) :
    RowsModel (factorOneArgument body rows i) body t ↔ RowsModel rows body t := by
  unfold factorOneArgument
  split
  · rename_i allowed
    have binds := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp allowed).1).1
    exact hidden_split_exact i rows body binds.1 (List.all_eq_true.mp binds.2) t
  · rfl

private theorem factor_arguments_fold_exact {n : Nat} (body : Ty (Fin n) .producer)
    (order : List (Fin n)) (rows : List (Bound (Fin n))) (t : MonoTy) :
    RowsModel (order.foldl (factorOneArgument body) rows) body t ↔ RowsModel rows body t := by
  induction order generalizing rows with
  | nil => rfl
  | cons i rest ih =>
    exact (ih (factorOneArgument body rows i)).trans (factor_one_argument_exact body rows i t)

/-- Eliminate only a checked, isolated call formal. The original slot
can be reused as an existential return sink because neither view
survives in an outside row or the result type. -/
def factorHiddenArguments (s : Scheme) : Scheme :=
  ⟨s.parameters,(List.finRange s.parameters).foldl (factorOneArgument s.body) s.bounds,s.body⟩

theorem factor_hidden_arguments_exact (s : Scheme) (t : MonoTy) :
    (factorHiddenArguments s).Instance t ↔ s.Instance t :=
  (scheme_rows_model _ _).trans ((factor_arguments_fold_exact _ _ _ _).trans (scheme_rows_model _ _).symm)

#print axioms factorHiddenArguments
#print axioms factor_hidden_arguments_exact


/-- The reader does not select acceptable models: for every assignment,
it preserves every written row, and leaves the public body untouched. -/
theorem read_output_network_instances (s : Scheme) (g : OutputNetwork s.parameters)
    (read : readOutputNetwork s = some g) (t : MonoTy) :
    (⟨s.parameters,g.bounds,s.body⟩ : Scheme).Instance t ↔ s.Instance t := by
  constructor
  · rintro ⟨a,coherent,rows,body⟩
    have exactRows := (read_output_rows_exact a _ _ read).mp (fun r mem => by cases r <;> exact rows _ mem)
    exact ⟨a,coherent,fun r mem => by cases r <;> exact exactRows _ mem,body⟩
  · rintro ⟨a,coherent,rows,body⟩
    have exactRows := (read_output_rows_exact a _ _ read).mpr (fun r mem => by cases r <;> exact rows _ mem)
    exact ⟨a,coherent,fun r mem => by cases r <;> exact exactRows _ mem,body⟩



private theorem closed_arrow_domains_exact (d e : Demand) (p q : MonoTy) (r : MonoTy)
    (pair : EmptyRep r e) :
    Subtype (.arrow d p) (.arrow e q) ↔
      Accepts CastTable.empty r d ∧ Subtype p q := by
  constructor
  · intro h
    exact ⟨FunctionOrder.sub_arrow_accepts_argument h (fun k obs => (pair k obs).mpr),
      FunctionOrder.sub_arrow_result h⟩
  · rintro ⟨accept,output⟩
    have compare : ∀ k obs, Probe.holdsAt CastTable.empty k d obs →
        Probe.holdsAt CastTable.empty k e obs := fun k obs needed => (pair k obs).mp (accept k obs needed)
    exact Order.subtype_trans (FunctionOrder.arrow_domain p compare) (FunctionOrder.arrow_result output e)

private def oneArrowExpansion {n : Nat} : Bound (Fin n) → Option (List (Bound (Fin n)))
  | .accepts (.arrow d p) (.arrow a out) => some [.accepts a d,.accepts p out]
  | .subtype (.arrow d p) (.arrow e q) => do
    let closed ← CloseWrittenType.close e
    let representative ← representFormal closed
    some [.accepts (MonomorphicCtor.liftClosed representative) d,.subtype p q]
  | _ => none

set_option linter.unusedSimpArgs false in
private theorem one_arrow_expansion_exact {n : Nat} (a : Assignment n)
    {b : Bound (Fin n)} {rows : List (Bound (Fin n))} (seen : oneArrowExpansion b = some rows) :
    (∀ r ∈ rows, Apply.Holds a r) ↔ Apply.Holds a b := by
  cases b with
  | accepts p q =>
    cases p <;> simp [oneArrowExpansion] at seen
    rename_i arg value
    cases q <;> simp [oneArrowExpansion] at seen
    rename_i call result
    subst rows
    simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Apply.Holds,Ty.subst]
    exact (GraphDemandStructure.arrow_acceptance _ _ _ _).symm
  | subtype p q =>
    cases p <;> simp [oneArrowExpansion] at seen
    rename_i arg value
    cases q <;> simp [oneArrowExpansion] at seen
    rename_i call result
    cases closed : CloseWrittenType.close call with
    | none => simp [closed,Option.bind] at seen
    | some d =>
      cases represented : representFormal d with
      | none => simp [closed,represented,Option.bind] at seen
      | some r =>
        simp [closed,represented,Option.bind] at seen
        subst rows
        simp only [List.mem_cons,List.not_mem_nil,or_false,forall_eq_or_imp,forall_eq,Apply.Holds,Ty.subst]
        rw [MonomorphicCtor.subst_lift_closed,CloseWrittenType.closed_subst _ _ closed a]
        exact (closed_arrow_domains_exact _ _ _ _ r (represent_formal_exact represented)).symm

private def unwrapArrowRows {n : Nat} : Nat → Bound (Fin n) → List (Bound (Fin n))
  | 0,row => [row]
  | k+1,row => match oneArrowExpansion row with
    | none => [row]
    | some xs => xs.flatMap (unwrapArrowRows k)

private theorem unwrap_arrow_rows_exact {n : Nat} (a : Assignment n) (fuel : Nat) (b : Bound (Fin n)) :
    (∀ r ∈ unwrapArrowRows fuel b, Apply.Holds a r) ↔ Apply.Holds a b := by
  induction fuel generalizing b with
  | zero => simp [unwrapArrowRows]
  | succ fuel ih =>
    simp only [unwrapArrowRows]
    cases seen : oneArrowExpansion b with
    | none => simp
    | some xs =>
      refine Iff.trans ?_ (one_arrow_expansion_exact a seen)
      constructor
      · intro expanded row used
        exact (ih row).mp (fun r via => expanded r (List.mem_flatMap.mpr ⟨row,used,via⟩))
      · intro plain r used
        obtain ⟨row,via,last⟩ := List.mem_flatMap.mp used
        exact (ih row).mpr (plain row via) r last

private def rowNodes {n : Nat} : Bound (Fin n) → Nat
  | .subtype p q => GroundCheck.nodeCount p + GroundCheck.nodeCount q
  | .accepts p q => GroundCheck.nodeCount p + GroundCheck.nodeCount q

private def exposeKnownArrows {n : Nat} (b : Bound (Fin n)) : List (Bound (Fin n)) :=
  unwrapArrowRows (rowNodes b + 1) b

private theorem expose_known_arrows_exact {n : Nat} (a : Assignment n) (b : Bound (Fin n)) :
    (∀ r ∈ exposeKnownArrows b, Apply.Holds a r) ↔ Apply.Holds a b :=
  unwrap_arrow_rows_exact a _ b

private def impossibleComparisonRow {n : Nat} : Bound (Fin n) := .accepts .int .bool

private theorem impossible_comparison_row {n : Nat} (a : Assignment n) :
    ¬ Apply.Holds a (impossibleComparisonRow (n:=n)) := by
  intro h
  have no : GroundCheck.accepts .int .bool = false := rfl
  exact Bool.false_ne_true (no ▸ (GroundCheck.accepts_iff .int .bool).mpr h)

private def comparisonRows {n : Nat} : OpenOutputTrace.ArgCheck n → List (Bound (Fin n))
  | .ground p q => if GroundCheck.accepts p q then [] else [impossibleComparisonRow]
  | .upper i q => [.accepts (.param i) (MonomorphicCtor.liftClosed q)]
  | .lower i p => [.accepts (MonomorphicCtor.liftClosed p) (.param i)]

private theorem comparison_rows_exact {n : Nat} (a : Assignment n) (clause : OpenOutputTrace.ArgCheck n) :
    (∀ r ∈ comparisonRows clause, Apply.Holds a r) ↔ clause.Holds a := by
  cases clause with
  | ground p q =>
    by_cases valid : GroundCheck.accepts p q = true
    · simp [comparisonRows,valid,OpenOutputTrace.ArgCheck.Holds,(GroundCheck.accepts_iff _ _).mp valid]
    · have bad := fun success => valid ((GroundCheck.accepts_iff p q).mpr success)
      simp [comparisonRows,valid,OpenOutputTrace.ArgCheck.Holds,impossible_comparison_row a]
      exact bad
  | upper i q =>
    simp [comparisonRows,OpenOutputTrace.ArgCheck.Holds,Apply.Holds,Ty.subst,
      MonomorphicCtor.subst_lift_closed]
  | lower i p =>
    simp [comparisonRows,OpenOutputTrace.ArgCheck.Holds,Apply.Holds,Ty.subst,
      MonomorphicCtor.subst_lift_closed]

private def dispatchPlan {n : Nat} : OpenOutputTrace.ComparisonPlan n → List (Bound (Fin n))
  | none => [impossibleComparisonRow]
  | some xs => xs.flatMap comparisonRows

private theorem dispatch_plan_exact {n : Nat} (a : Assignment n) (plan : OpenOutputTrace.ComparisonPlan n) :
    (∀ r ∈ dispatchPlan plan, Apply.Holds a r) ↔ OpenOutputTrace.PlanOK a plan := by
  cases plan with
  | none =>
    simp [dispatchPlan,OpenOutputTrace.PlanOK,impossible_comparison_row a]
  | some clauses =>
    change (∀ r ∈ clauses.flatMap comparisonRows, Apply.Holds a r) ↔
      ∃ xs, some clauses = some xs ∧ ∀ cl ∈ xs, OpenOutputTrace.ArgCheck.Holds a cl
    constructor
    · intro h
      exact ⟨clauses,rfl,fun cl here => (comparison_rows_exact a cl).mp
        (fun r used => h r (List.mem_flatMap.mpr ⟨cl,here,used⟩))⟩
    · rintro ⟨xs,same,valid⟩ r seen
      cases same
      obtain ⟨cl,here,via⟩ := List.mem_flatMap.mp seen
      exact (comparison_rows_exact a cl).mpr (valid cl here) r via

private def factorOneClosedComparison {n : Nat} (row : Bound (Fin n)) : List (Bound (Fin n)) :=
  match row with
  | .accepts p d =>
    match CloseWrittenType.close d with
    | some rhs => dispatchPlan (OpenOutputTrace.generalCompile p rhs)
    | none =>
      match CloseWrittenType.close p with
      | some lhs => dispatchPlan (OpenOutputTrace.generalCompileDemand lhs d)
      | none => [row]
  | .subtype p t =>
    match (CloseWrittenType.close t).bind BoundlessLet.read with
    | some ann => dispatchPlan (OpenOutputTrace.generalCompile p (ann.toTy .demand))
    | none => [row]

private theorem factor_one_closed_comparison_exact {n : Nat} (a : Assignment n) (row : Bound (Fin n)) :
    (∀ r ∈ factorOneClosedComparison row, Apply.Holds a r) ↔ Apply.Holds a row := by
  cases row with
  | accepts p d =>
    cases rhs : CloseWrittenType.close d with
    | some q =>
      simp only [factorOneClosedComparison,rhs,dispatch_plan_exact,Apply.Holds]
      rw [CloseWrittenType.closed_subst _ _ rhs a]
      exact OpenOutputTrace.general_compile_exact a p q
    | none =>
      cases lhs : CloseWrittenType.close p with
      | none => simp [factorOneClosedComparison,rhs,lhs]
      | some v =>
        simp only [factorOneClosedComparison,rhs,lhs,dispatch_plan_exact,Apply.Holds]
        rw [CloseWrittenType.closed_subst _ _ lhs a]
        exact OpenOutputTrace.general_compile_demand_exact a v d
  | subtype p t =>
    cases rhs : CloseWrittenType.close t with
    | none => simp [factorOneClosedComparison,rhs]
    | some q =>
      cases read : BoundlessLet.read q with
      | none => simp [factorOneClosedComparison,rhs,read]
      | some ann =>
        simp only [factorOneClosedComparison,rhs,Option.bind,read,dispatch_plan_exact,Apply.Holds]
        rw [CloseWrittenType.closed_subst _ _ rhs a,← BoundlessLet.reads_exact q ann read]
        exact (OpenOutputTrace.general_compile_exact a p (ann.toTy .demand)).trans
          (subtype_to_rigid_iff _ _).symm

/-- One closed side is enough to reduce a comparison to ordinary signed
bounds. For subtype, a closed target must have the rigid annotation shape,
so an empty cast-table comparison alone is never taken for full subtyping. -/
def factorClosedComparisons (s : Scheme) : Scheme :=
  ⟨s.parameters,(s.bounds.flatMap exposeKnownArrows).flatMap factorOneClosedComparison,s.body⟩

theorem factor_closed_comparisons_exact (s : Scheme) (t : MonoTy) :
    (factorClosedComparisons s).Instance t ↔ s.Instance t := by
  rw [scheme_rows_model,scheme_rows_model]
  have calls (a : Assignment s.parameters) :
      (∀ r ∈ s.bounds.flatMap exposeKnownArrows, Apply.Holds a r) ↔
        ∀ row ∈ s.bounds, Apply.Holds a row := by
    constructor
    · intro xs b used
      exact (expose_known_arrows_exact a b).mp (fun r via =>
        xs r (List.mem_flatMap.mpr ⟨b,used,via⟩))
    · intro base r used
      obtain ⟨b,via,last⟩ := List.mem_flatMap.mp used
      exact (expose_known_arrows_exact a b).mpr (base b via) r last
  constructor
  · rintro ⟨a,coherent,valid,body⟩
    exact ⟨a,coherent,(calls a).mp (fun r used => (factor_one_closed_comparison_exact a r).mp
      (fun b via => valid b (List.mem_flatMap.mpr ⟨r,used,via⟩))),body⟩
  · rintro ⟨a,coherent,valid,body⟩
    refine ⟨a,coherent,?_,body⟩
    intro b used
    obtain ⟨r,orig,via⟩ := List.mem_flatMap.mp used
    exact (factor_one_closed_comparison_exact a r).mpr ((calls a).mpr valid r orig) b via

#print axioms factorClosedComparisons
#print axioms factor_closed_comparisons_exact

/-- The rewrites preserve the original closed instances before
the common signed reader; they do not pick one candidate instance. -/
def prepareWrittenOutput (s : Scheme) : Scheme :=
  factorClosedOrigins (factorClosedComparisons (factorHiddenArguments s))

theorem prepare_written_output_exact (s : Scheme) (t : MonoTy) :
    (prepareWrittenOutput s).Instance t ↔ s.Instance t :=
  (factor_closed_origins_exact _ t).trans
    ((factor_closed_comparisons_exact _ t).trans (factor_hidden_arguments_exact s t))


/-- The greatest requirement admitted by a producer is written in the
rigid fragment. Its producer view keeps its observations at every
cast table, not just at the empty table used for acceptance. -/
def greatestProducerView (p : MonoTy) : MonoTy :=
  ((BoundlessLet.read (canonicalGreat p)).map (AnnotationTy.toTy .producer)).getD .any

theorem greatest_producer_view_exact (p : MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (greatestProducerView p) q ↔ Probe.holdsAt c k (canonicalGreat p) q := by
  have accepted := (canonical_outputs_read (canonicalHeight p + 1)).1 p
  change (BoundlessLet.read (canonicalGreat p)).isSome = true at accepted
  cases read : BoundlessLet.read (canonicalGreat p) with
  | none => simp [read] at accepted
  | some ann =>
    have picked : greatestProducerView p = ann.toTy .producer := by simp [greatestProducerView,read]
    rw [picked,← BoundlessLet.reads_exact _ _ read]
    exact (AnnotationViews.holds_eq c k ann q).symm

def signedCutDemand (supplied : List MonoTy) : Demand :=
  canonicalGreat (joinLower supplied)

def signedCutBridge (supplied : List MonoTy) : MonoTy :=
  greatestProducerView (joinLower supplied)

private theorem signed_cut_bridge_is_paired (supplied : List MonoTy) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (signedCutBridge supplied) q ↔ Probe.holdsAt c k (signedCutDemand supplied) q :=
  greatest_producer_view_exact _ _ _ _

private theorem signed_cut_bridge_accepts (supplied : List MonoTy) (d : Demand) :
    Accepts CastTable.empty (signedCutBridge supplied) d ↔ ∀ b ∈ supplied, Accepts CastTable.empty b d := by
  have greatest := canonical_greatest (joinLower supplied)
  rw [← join_lower_exact]
  constructor
  · intro bridge k q seen
    exact greatest.1 k q ((signed_cut_bridge_is_paired supplied CastTable.empty k q).mp (bridge k q seen))
  · intro all k q seen
    exact (signed_cut_bridge_is_paired supplied CastTable.empty k q).mpr (greatest.2 d all CastTable.empty k q seen)

private theorem signed_cut_bridge_below (supplied : List MonoTy) (p : MonoTy) (d : Demand)
    (fit : ∀ b ∈ supplied, Accepts CastTable.empty b d)
    (coherent : ObsCoherent d p) :
    Subtype (signedCutBridge supplied) p := by
  have greatest := canonical_greatest (joinLower supplied)
  apply FunctionOrder.subtype_of_probes
  intro c k q seen
  exact (signed_cut_bridge_is_paired supplied c k q).mpr
    (greatest.2 d ((join_lower_exact _ _).mpr fit) c k q (coherent c k q seen))

private theorem join_subtype_exact (xs : List MonoTy) (q : MonoTy) :
    Subtype (joinLower xs) q ↔ ∀ p ∈ xs, Subtype p q := by
  induction xs with
  | nil => exact ⟨fun _ _ h => False.elim (List.not_mem_nil h),fun _ => Order.never_is_bottom _⟩
  | cons p ps ih => rw [joinLower,Order.union_is_join,ih,List.forall_mem_cons]

def CutInterior (a b : List MonoTy) (p : MonoTy) (d : Demand) : Prop :=
  ObsCoherent d p ∧
    (∀ x ∈ a, Subtype x p) ∧
    (∀ x ∈ b, Accepts CastTable.empty x d)

def CutExterior (a b sub : List MonoTy) (acc : List Demand) : Prop :=
  (∀ t ∈ sub, (∀ x ∈ a, Subtype x t) ∧ Subtype (signedCutBridge b) t) ∧
  (∀ t ∈ acc, (∀ x ∈ a, Accepts CastTable.empty x t) ∧ (∀ x ∈ b, Accepts CastTable.empty x t))

/-- A boundary with naked inbound/outbound references has a least producer
view. Incoming all-table subtype bounds and empty-table acceptance bounds
remain distinct. Every old coherent solution has this new producer below
it at *all* tables. The bound is attained by a finite coherent pair. -/
theorem signed_cut_least (a b : List MonoTy) :
    let p := Ty.union (joinLower a) (signedCutBridge b)
    CutInterior a b p (signedCutDemand b) ∧
      ∀ p' d', CutInterior a b p' d' → Subtype p p' := by
  dsimp only
  constructor
  · refine ⟨?_,?_,(join_lower_exact _ _).mp (canonical_greatest (joinLower b)).1⟩
    · intro c k q seen
      exact (signed_cut_bridge_is_paired b c k q).mp ((DemandContainment.union_probe _ _ _ _ _).mp seen).2
    · intro x mem
      have into : Subtype (joinLower a) (.union (joinLower a) (signedCutBridge b)) :=
        ((Order.union_is_join _ _ _).mp (Order.subtype_refl _)).1
      exact Order.subtype_trans ((join_subtype_exact _ _).mp (Order.subtype_refl _) x mem) into
  · intro p' d' h
    exact (Order.union_is_join _ _ _).mpr
      ⟨(join_subtype_exact _ _).mpr h.2.1,signed_cut_bridge_below b p' d' h.2.2 h.1⟩

/-- Existential, full-cast cut elimination for arbitrarily many incoming
and outgoing bounds at a signed boundary. It does not equate the two views
of any assignment and does not discard a full-table obligation. -/
theorem signed_cut_exact (a b sub : List MonoTy) (acc : List Demand) :
    (∃ p d, CutInterior a b p d ∧
      (∀ t ∈ sub, Subtype p t) ∧ (∀ t ∈ acc, Accepts CastTable.empty p t)) ↔
    CutExterior a b sub acc := by
  constructor
  · rintro ⟨p,d,inward,upper,requirements⟩
    have relay := signed_cut_bridge_below b p d inward.2.2 inward.1
    refine ⟨fun t mem => ⟨fun x used => Order.subtype_trans (inward.2.1 x used) (upper t mem),
      Order.subtype_trans relay (upper t mem)⟩,?_⟩
    intro t mem
    exact ⟨fun x used => inward.2.1 x used CastTable.empty t (requirements t mem),
      (signed_cut_bridge_accepts b t).mp (relay CastTable.empty t (requirements t mem))⟩
  · intro checks
    let p := Ty.union (joinLower a) (signedCutBridge b)
    refine ⟨p,signedCutDemand b,(signed_cut_least a b).1,?_,?_⟩
    · intro t mem
      exact (Order.union_is_join _ _ _).mpr
        ⟨(join_subtype_exact _ _).mpr (checks.1 t mem).1,(checks.1 t mem).2⟩
    · intro t mem
      exact (Order.accepts_union_iff _ _ _ _).mpr
        ⟨(join_lower_exact _ _).mpr (checks.2 t mem).1,
         (signed_cut_bridge_accepts b t).mpr (checks.2 t mem).2⟩

private theorem empty_signed_cut_bridge : signedCutBridge [] = .never := rfl

#print axioms greatestProducerView
#print axioms greatest_producer_view_exact
#print axioms signed_cut_least
#print axioms signed_cut_exact



/-- Close a requirement under retaining a call's output at the same
value slot. Only demand subexpressions at written output positions occur. -/
def returnPressureClosure {α : Type} {p : Polarity} : Ty α p → Ty α p
  | .param name => .param name
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .nominal f => .nominal f
  | .any => .any
  | .never => .never
  | .record fs => .record fs
  | .union l r => .union l r
  | .inter l r => .inter (returnPressureClosure l) (returnPressureClosure r)
  | .arrow i r =>
    match p with
    | .demand => .inter (.arrow i r) (returnPressureClosure r)
    | .producer => .arrow i r
termination_by structural d => d

private theorem closure_keeps_need (d : Demand) (p : MonoTy) :
    Accepts CastTable.empty p (returnPressureClosure d) → Accepts CastTable.empty p d := by
  intro h
  cases d with
  | arrow i r => exact ((Order.accepts_inter_iff _ _ _ _).mp h).1
  | inter l r =>
    obtain ⟨hl,hr⟩ := (Order.accepts_inter_iff _ _ _ _).mp h
    exact (Order.accepts_inter_iff _ _ _ _).mpr ⟨closure_keeps_need l p hl,closure_keeps_need r p hr⟩
  | param x => exact nomatch x
  | _ => simpa only [returnPressureClosure] using h
termination_by sizeOf d

private theorem shared_output_closes (d : Demand) (p : MonoTy) (input : Demand)
    (relay : ∀ t, Accepts CastTable.empty p t → Accepts CastTable.empty (.arrow input p) t)
    (h : Accepts CastTable.empty p d) :
    Accepts CastTable.empty p (returnPressureClosure d) := by
  cases d with
  | inter l r =>
    obtain ⟨left,right⟩ := (Order.accepts_inter_iff _ _ _ _).mp h
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨shared_output_closes l p input relay left,shared_output_closes r p input relay right⟩
  | arrow arg ret =>
    obtain ⟨v,head,arrived,result⟩ := (call_profile_accepts_empty _ _ _).mp (relay _ h)
    have eq : (⟨input,p⟩ : CallProfile) = v := Option.some.inj head
    subst v
    exact (Order.accepts_inter_iff _ _ _ _).mpr ⟨h,shared_output_closes ret p input relay result⟩
  | param x => exact nomatch x
  | _ => simpa only [returnPressureClosure] using h
termination_by sizeOf d

private theorem closed_returns (d : Demand) (p : MonoTy) (v : RequiredCallProfile)
    (read : requiredCalls (returnPressureClosure d) = some v)
    (accepted : Accepts CastTable.empty p (returnPressureClosure d)) :
    Accepts CastTable.empty p v.returns := by
  cases d with
  | arrow arg ret =>
    obtain ⟨_,below⟩ : Accepts CastTable.empty p (.arrow arg ret) ∧
        Accepts CastTable.empty p (returnPressureClosure ret) :=
      (Order.accepts_inter_iff _ _ _ _).mp accepted
    have base := closure_keeps_need ret p below
    cases h : requiredCalls (returnPressureClosure ret) with
    | none =>
      have eq : (⟨arg,ret⟩ : RequiredCallProfile) = v :=
        by simpa [returnPressureClosure,requiredCalls,h] using read
      subst v
      exact base
    | some more =>
      have eq : (⟨.union arg more.arguments,.inter ret more.returns⟩ : RequiredCallProfile) = v :=
        by simpa [returnPressureClosure,requiredCalls,h] using read
      subst v
      exact (Order.accepts_inter_iff _ _ _ _).mpr ⟨base,closed_returns ret p more h below⟩
  | inter l r =>
    obtain ⟨al,ar⟩ := (Order.accepts_inter_iff _ _ _ _).mp accepted
    cases left : requiredCalls (returnPressureClosure l) with
    | none =>
      cases right : requiredCalls (returnPressureClosure r) with
      | none => simp [returnPressureClosure,requiredCalls,left,right] at read
      | some rv =>
        have eq : rv = v := by simpa [returnPressureClosure,requiredCalls,left,right] using read
        subst v
        exact closed_returns r p rv right ar
    | some lv =>
      cases right : requiredCalls (returnPressureClosure r) with
      | none =>
        have eq : lv = v := by simpa [returnPressureClosure,requiredCalls,left,right] using read
        subst v
        exact closed_returns l p lv left al
      | some rv =>
        have eq : (⟨.union lv.arguments rv.arguments,.inter lv.returns rv.returns⟩ : RequiredCallProfile) = v :=
          by simpa [returnPressureClosure,requiredCalls,left,right] using read
        subst v
        exact (Order.accepts_inter_iff _ _ _ _).mpr
          ⟨closed_returns l p lv left al,closed_returns r p rv right ar⟩
  | param x => exact nomatch x
  | _ => simp [returnPressureClosure,requiredCalls] at read
termination_by sizeOf d

private theorem arrow_can_only_accept_surface (d : Demand) (i : Demand) (p : MonoTy)
    (accepted : Accepts CastTable.empty (.arrow i p) d) : ArrowSurface d := by
  cases d with
  | inter l r =>
    obtain ⟨hl,hr⟩ := (Order.accepts_inter_iff _ _ _ _).mp accepted
    exact ⟨arrow_can_only_accept_surface l i p hl,arrow_can_only_accept_surface r i p hr⟩
  | any | arrow => trivial
  | param x => exact nomatch x
  | never => exact accepted 0 .int (by trivial)
  | int => exact accepted 0 .int (by simp [Probe.holdsAt,Probe.step])
  | bool => exact accepted 0 .bool (by simp [Probe.holdsAt,Probe.step])
  | unit => exact accepted 0 .unit (by simp [Probe.holdsAt,Probe.step])
  | nominal x => exact accepted 0 (.nominal x) (by simp [Probe.holdsAt,Probe.step])
  | record => exact accepted 0 .records (by simp [Probe.holdsAt,Probe.step])
termination_by sizeOf d

private theorem accepts_least_mirror (p : MonoTy) (d : Demand) :
    Accepts CastTable.empty p (mirrorLeast d) ↔ Accepts CastTable.empty p d := by
  have best := canonical_least d
  constructor
  · intro claim k q goal
    exact claim k q ((least_has_exact_mirror _ _ _ _).mp (best.1 k q goal))
  · intro claim k q goal
    exact best.2 p claim CastTable.empty k q ((least_has_exact_mirror _ _ _ _).mpr goal)

private theorem output_closure_arrow_pair (a : MonoTy) (r : Demand)
    (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (.arrow (canonicalGreat a) (canonicalLeast r) : MonoTy) q ↔
      Probe.holdsAt c k (.arrow (greatestProducerView a) (mirrorLeast r) : Demand) q := by
  cases k with
  | zero =>
    cases q <;> try rfl
    case call arg out =>
      exact and_congr Iff.rfl (least_has_exact_mirror r c 0 out)
  | succ k =>
    cases q <;> try rfl
    case call arg out =>
      change ((∀ t, Probe.holdsAt CastTable.empty k (canonicalGreat a) t →
          Probe.holdsAt c k arg t) ∧ Probe.holdsAt c (k+1) (canonicalLeast r) out) ↔
        ((∀ t, Probe.holdsAt CastTable.empty k (greatestProducerView a) t →
          Probe.holdsAt c k arg t) ∧ Probe.holdsAt c (k+1) (mirrorLeast r) out)
      exact and_congr (forall_congr' fun t => imp_congr_left
        (greatest_producer_view_exact a CastTable.empty k t).symm)
        (least_has_exact_mirror r c (k+1) out)

private theorem any_observation {p : Polarity} (x : Ty Empty p) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (.any : Demand) q → Probe.holdsAt c k x q := by
  cases k <;> cases q <;> intro h <;> first | exact CastExtension.triv _ _ _ | cases h

/-- Exact feasible least pair for a recursive supplier with the same return
slot. The formal transformer can mention arbitrary outside values. All
closed pressures are retained and recursively relayed. -/
theorem recursive_callable_closed_minimum (need : Demand) (formal : MonoTy → Demand → Demand)
    (monotone :
      ∀ p₁ p₂ d₁ d₂, DemandContainment.Includes p₁ p₂ →
        DemandContainment.Includes d₁ d₂ →
          DemandContainment.Includes (formal p₁ d₁) (formal p₂ d₂)) :
    let closed := returnPressureClosure need
    let p₀ := canonicalLeast closed
    let d₀ := mirrorLeast closed
    (∃ p : MonoTy, ∃ d : Demand, ObsCoherent d p ∧
      Accepts CastTable.empty p need ∧ Accepts CastTable.empty (.arrow (formal p d) p) d) ↔
    Accepts CastTable.empty (.arrow (formal p₀ d₀) p₀) d₀ := by
  dsimp only
  let closed := returnPressureClosure need
  let p₀ := canonicalLeast closed
  let d₀ := mirrorLeast closed
  have minimal := canonical_least closed
  constructor
  · rintro ⟨p,d,coherent,available,cycle⟩
    have relay (t : Demand) (need : Accepts CastTable.empty p t) :
        Accepts CastTable.empty (.arrow (formal p d) p) t :=
      fun k q seen => cycle k q (coherent CastTable.empty k q (need k q seen))
    have full : Accepts CastTable.empty p closed := shared_output_closes need p _ relay available
    have lessP : DemandContainment.Includes p₀ p := minimal.2 p full
    have lessD : DemandContainment.Includes d₀ d :=
      fun c k q seen => coherent c k q (lessP c k q ((least_has_exact_mirror _ _ _ _).mpr seen))
    have shape : ArrowSurface closed := arrow_can_only_accept_surface closed _ p (relay _ full)
    have original : Accepts CastTable.empty (.arrow (formal p d) p) d₀ :=
      fun k q seen => cycle k q (lessD CastTable.empty k q seen)
    change Accepts CastTable.empty (.arrow (formal p₀ d₀) p₀) d₀
    cases seen : requiredCalls closed with
    | none =>
      have bottom : Accepts CastTable.empty (.any : MonoTy) closed := by
        apply (required_calls_acceptance _ _ shape).mpr
        rw [seen]
        trivial
      intro k q h
      have step := minimal.2 _ bottom CastTable.empty k q ((least_has_exact_mirror _ _ _ _).mpr h)
      exact any_observation _ _ _ _ ((AnnotationViews.holds_eq CastTable.empty k .any q).mpr step)
    | some profile =>
      let arrowP : MonoTy := .arrow (canonicalGreat profile.arguments) (canonicalLeast profile.returns)
      let arrowD : Demand := .arrow (greatestProducerView profile.arguments) (mirrorLeast profile.returns)
      have better : LeastProducer closed arrowP := least_producer_for_call_requirements _ shape _ seen _ _
        (canonical_greatest _) (canonical_least _)
      have equivalent (c : CastTable) (k : Nat) (q : Probe) :
          Probe.holdsAt c k d₀ q ↔ Probe.holdsAt c k arrowD q :=
        (least_has_exact_mirror _ _ _ _).symm.trans
          (Iff.trans ⟨minimal.2 _ better.1 c k q,better.2 _ minimal.1 c k q⟩
            (output_closure_arrow_pair _ _ _ _ _))
      have receives : Accepts CastTable.empty (.arrow (formal p d) p) arrowD :=
        fun k q h => original k q ((equivalent _ _ _).mpr h)
      obtain ⟨v,known,takes,_⟩ := (call_profile_accepts_empty _ _ _).mp receives
      have eq : (⟨formal p d,p⟩ : CallProfile) = v := Option.some.inj known
      subst v
      have fits : Accepts CastTable.empty (.arrow (formal p₀ d₀) p₀) arrowD :=
        FunctionOrder.arrow_accepts_intro _ _ _ _ _
          (fun k q h => takes k q (monotone _ _ _ _ lessP lessD CastTable.empty k q h))
          ((accepts_least_mirror _ _).mpr (closed_returns need p₀ profile seen minimal.1))
      exact fun k q h => fits k q ((equivalent _ _ _).mp h)
  · intro h
    exact ⟨p₀,d₀,fun c k q => (least_has_exact_mirror _ _ _ _).mp,closure_keeps_need _ _ minimal.1,h⟩

#print axioms returnPressureClosure
#print axioms recursive_callable_closed_minimum


private def returnPressureSurface {α : Type} {p : Polarity} : Ty α p → Bool
  | .any => true
  | .arrow _ out =>
    match p with
    | .demand => returnPressureSurface out
    | .producer => false
  | .inter l r => returnPressureSurface l && returnPressureSurface r
  | _ => false
termination_by structural x => x

private def returnPressureInputs {α : Type} {p : Polarity} : Ty α p → List (Ty α .producer)
  | .arrow input output =>
    match p with
    | .demand => input :: returnPressureInputs output
    | .producer => []
  | .inter l r => returnPressureInputs l ++ returnPressureInputs r
  | _ => []
termination_by structural x => x

private theorem open_pressure_subst {n : Nat} (a : Assignment n) (pressure : Ty (Fin n) .demand)
    (seen : returnPressureSurface pressure = true) :
    returnPressureSurface (pressure.subst a) = true ∧
      (returnPressureClosure pressure).subst a = returnPressureClosure (pressure.subst a) ∧
      (returnPressureInputs pressure).map (fun p => p.subst a) = returnPressureInputs (pressure.subst a) := by
  cases pressure with
  | any => exact ⟨rfl,rfl,rfl⟩
  | arrow i o =>
    obtain ⟨hs,hc,hi⟩ := open_pressure_subst a o seen
    exact ⟨hs,congrArg (Ty.inter (.arrow (i.subst a) (o.subst a))) hc,
      congrArg (List.cons (i.subst a)) hi⟩
  | inter l r =>
    obtain ⟨hs,ht⟩ := Bool.and_eq_true_iff.mp seen
    obtain ⟨hl,cl,il⟩ := open_pressure_subst a l hs
    obtain ⟨hr,cr,ir⟩ := open_pressure_subst a r ht
    constructor
    · exact Bool.and_eq_true_iff.mpr ⟨hl,hr⟩
    · constructor
      · change Ty.inter ((returnPressureClosure l).subst a) ((returnPressureClosure r).subst a) =
          Ty.inter (returnPressureClosure (l.subst a)) (returnPressureClosure (r.subst a))
        rw [cl,cr]
      · change ((returnPressureInputs l ++ returnPressureInputs r).map (fun p => p.subst a)) =
          returnPressureInputs (l.subst a) ++ returnPressureInputs (r.subst a)
        rw [List.map_append,il,ir]
  | _ => simp [returnPressureSurface] at seen
termination_by sizeOf pressure

private theorem recursive_pressure_forces_arguments (R D : Demand) (P : MonoTy)
    (known : Accepts CastTable.empty (.arrow D P) (returnPressureClosure R)) :
    ∀ x ∈ returnPressureInputs R, Accepts CastTable.empty x D := by
  cases R with
  | arrow i o =>
    obtain ⟨lhs,rhs⟩ : Accepts CastTable.empty (.arrow D P) (.arrow i o) ∧
        Accepts CastTable.empty (.arrow D P) (returnPressureClosure o) :=
      (Order.accepts_inter_iff _ _ _ _).mp known
    obtain ⟨v,shape,domain,_⟩ := (call_profile_accepts_empty _ _ _).mp lhs
    have eq : (⟨D,P⟩ : CallProfile) = v := Option.some.inj shape
    subst v
    intro x seen
    have h : x = i ∨ x ∈ returnPressureInputs o := List.mem_cons.mp seen
    exact h.elim (fun same => same.symm ▸ domain)
      (fun below => recursive_pressure_forces_arguments o D P rhs x below)
  | inter l r =>
    obtain ⟨hl,hr⟩ := (Order.accepts_inter_iff _ _ _ _).mp known
    intro x seen
    exact (List.mem_append.mp seen).elim
      (recursive_pressure_forces_arguments l D P hl x)
      (recursive_pressure_forces_arguments r D P hr x)
  | _ => intro x none; exact False.elim (List.not_mem_nil none)
termination_by sizeOf R

private theorem recursive_pressure_builds_return (R D : Demand) (P : MonoTy)
    (surface : returnPressureSurface R = true)
    (p : Accepts CastTable.empty P (returnPressureClosure R))
    (arguments : ∀ x ∈ returnPressureInputs R, Accepts CastTable.empty x D) :
    Accepts CastTable.empty (.arrow D P) (returnPressureClosure R) := by
  cases R with
  | any => exact FunctionOrder.acceptsAny _ _
  | arrow i o =>
    obtain ⟨_,keep⟩ : Accepts CastTable.empty P (.arrow i o) ∧
        Accepts CastTable.empty P (returnPressureClosure o) :=
      (Order.accepts_inter_iff _ _ _ _).mp p
    refine (Order.accepts_inter_iff _ _ _ _).mpr ⟨?_,?_⟩
    · exact FunctionOrder.arrow_accepts_intro _ _ _ _ _
        (arguments i List.mem_cons_self) (closure_keeps_need o P keep)
    · exact recursive_pressure_builds_return o D P surface keep
        (fun x hx => arguments x (List.mem_cons_of_mem _ hx))
  | inter l r =>
    obtain ⟨sl,sr⟩ := Bool.and_eq_true_iff.mp surface
    obtain ⟨hl,hr⟩ := (Order.accepts_inter_iff _ _ _ _).mp p
    exact (Order.accepts_inter_iff _ _ _ _).mpr
      ⟨recursive_pressure_builds_return l D P sl hl (fun x h => arguments x (List.mem_append_left _ h)),
       recursive_pressure_builds_return r D P sr hr (fun x h => arguments x (List.mem_append_right _ h))⟩
  | _ => simp [returnPressureSurface] at surface
termination_by sizeOf R

/-- An uninstantiated list of pressures can be handled positionwise without
forming a symbolic canonical type. All callers, including the ordinary
suppliers, must accept the very same finite returned-pressure closure. -/
theorem open_recursive_argument_cut (R : Demand) (sources : List MonoTy)
    (surface : returnPressureSurface R = true) :
    (∃ P : MonoTy, ∃ D : Demand, ObsCoherent D P ∧
      Accepts CastTable.empty P R ∧ Accepts CastTable.empty (.arrow D P) D ∧
      ∀ x ∈ sources, Accepts CastTable.empty x D) ↔
      ∀ x ∈ sources ++ returnPressureInputs R, Accepts CastTable.empty x (returnPressureClosure R) := by
  constructor
  · rintro ⟨p,d,coherent,requires,cycle,source⟩
    have relay (r : Demand) (need : Accepts CastTable.empty p r) :
        Accepts CastTable.empty (.arrow d p) r :=
      fun k q h => cycle k q (coherent CastTable.empty k q (need k q h))
    have own := shared_output_closes R p d relay requires
    have args := recursive_pressure_forces_arguments R d p (relay _ own)
    intro x used k q need
    have accepts := (List.mem_append.mp used).elim (source x) (args x)
    exact accepts k q (coherent CastTable.empty k q (own k q need))
  · intro all
    let C := returnPressureClosure R
    let p := canonicalLeast C
    let d := mirrorLeast C
    have exactD (x : MonoTy) (f : Accepts CastTable.empty x C) : Accepts CastTable.empty x d :=
      (accepts_least_mirror x C).mpr f
    have own := (canonical_least C).1
    refine ⟨p,d,fun c k q => (least_has_exact_mirror _ _ _ _).mp,closure_keeps_need _ _ own,?_,?_⟩
    · exact exactD _ (recursive_pressure_builds_return R d p surface own
        (fun x used => exactD _ (all x (List.mem_append_right _ used))))
    · exact fun x used => exactD _ (all x (List.mem_append_left _ used))

#print axioms open_recursive_argument_cut


namespace SignedCut

private inductive Piece (n : Nat) where
  | rest (row : Bound (Fin n))
  | intoSub (t : Ty (Fin n) .producer)
  | intoAcc (t : Ty (Fin n) .producer)
  | fromSub (t : Ty (Fin n) .producer)
  | fromAcc (t : Ty (Fin n) .demand)

private def Piece.written {n : Nat} (i : Fin n) : Piece n → Bound (Fin n)
  | .rest row => row
  | .intoSub p => .subtype p (.param i)
  | .intoAcc p => .accepts p (.param i)
  | .fromSub p => .subtype (.param i) p
  | .fromAcc p => .accepts (.param i) p

private def Piece.safe {n : Nat} (i : Fin n) : Piece n → Bool
  | .rest row => skipsBoundSlot i row
  | .intoSub p | .intoAcc p | .fromSub p => skipsSlot i p
  | .fromAcc d => skipsSlot i d

private def cutPiece {n : Nat} (i : Fin n) (row : Bound (Fin n)) :
    Option {p : Piece n // p.written i = row ∧ p.safe i = true} :=
  if untouched : skipsBoundSlot i row = true then
    some ⟨.rest row,rfl,untouched⟩
  else
    match row with
    | .subtype p q =>
      if left : slotName p = some i ∧ skipsSlot i q = true then
        some ⟨.fromSub q,by rw [slot_name_exact left.1]; rfl,left.2⟩
      else if right : slotName q = some i ∧ skipsSlot i p = true then
        some ⟨.intoSub p,by rw [slot_name_exact right.1]; rfl,right.2⟩
      else none
    | .accepts p d =>
      if left : slotName p = some i ∧ skipsSlot i d = true then
        some ⟨.fromAcc d,by rw [slot_name_exact left.1]; rfl,left.2⟩
      else if right : slotName d = some i ∧ skipsSlot i p = true then
        some ⟨.intoAcc p,by rw [slot_name_exact right.1]; rfl,right.2⟩
      else none

private def allCutPieces {n : Nat} (i : Fin n) : List (Bound (Fin n)) → Option (List (Piece n))
  | [] => some []
  | row::rest => do
    let piece ← cutPiece i row
    let tail ← allCutPieces i rest
    return piece.val :: tail

private theorem cut_pieces_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (pieces : List (Piece n)) (read : allCutPieces i rows = some pieces) :
    pieces.map (Piece.written i) = rows ∧ ∀ p ∈ pieces, p.safe i = true := by
  induction rows generalizing pieces with
  | nil =>
    have eq : pieces = [] := by simpa [allCutPieces,Eq.comm] using read
    subst pieces
    simp
  | cons row rest ih =>
    cases p : cutPiece i row with
    | none => simp [allCutPieces,p] at read
    | some one =>
      cases q : allCutPieces i rest with
      | none => simp [allCutPieces,p,q] at read
      | some tail =>
        have eq : one.val :: tail = pieces := by simpa [allCutPieces,p,q] using read
        subst pieces
        obtain ⟨writes,checks⟩ := ih tail q
        exact ⟨by simp [one.property.1,writes],
          fun c used => (List.mem_cons.mp used).elim (fun eq => eq.symm ▸ one.property.2) (checks c)⟩

private def Piece.pickRest {n : Nat} : Piece n → Option (Bound (Fin n))
  | .rest t => some t
  | _ => none
private def Piece.pickInSub {n : Nat} : Piece n → Option (Ty (Fin n) .producer)
  | .intoSub t => some t
  | _ => none
private def Piece.pickInAcc {n : Nat} : Piece n → Option (Ty (Fin n) .producer)
  | .intoAcc t => some t
  | _ => none
private def Piece.pickOutSub {n : Nat} : Piece n → Option (Ty (Fin n) .producer)
  | .fromSub t => some t
  | _ => none
private def Piece.pickOutAcc {n : Nat} : Piece n → Option (Ty (Fin n) .demand)
  | .fromAcc t => some t
  | _ => none

private theorem piece_filter_exact {n : Nat} {α : Type} (pick : Piece n → Option α)
    (wrap : α → Piece n)
    (canon : ∀ q a, pick q = some a ↔ q = wrap a)
    (xs : List (Piece n)) (a : α) :
    a ∈ xs.filterMap pick ↔ wrap a ∈ xs := by
  constructor
  · intro h
    obtain ⟨old,seen,selected⟩ := List.mem_filterMap.mp h
    rw [(canon _ _).mp selected] at seen
    exact seen
  · intro h
    exact List.mem_filterMap.mpr ⟨wrap a,h,(canon _ _).mpr rfl⟩

structure Frontier (n : Nat) where
  rest : List (Bound (Fin n))
  a : List (Ty (Fin n) .producer)
  b : List (Ty (Fin n) .producer)
  q : List (Ty (Fin n) .producer)
  d : List (Ty (Fin n) .demand)

private def summarize {n : Nat} (parts : List (Piece n)) : Frontier n :=
  ⟨parts.filterMap Piece.pickRest,parts.filterMap Piece.pickInSub,parts.filterMap Piece.pickInAcc,
   parts.filterMap Piece.pickOutSub,parts.filterMap Piece.pickOutAcc⟩

private def Frontier.scoped {n : Nat} (i : Fin n) (f : Frontier n) : Prop :=
  (∀ r ∈ f.rest, skipsBoundSlot i r = true) ∧
  (∀ x ∈ f.a, skipsSlot i x = true) ∧
  (∀ x ∈ f.b, skipsSlot i x = true) ∧
  (∀ x ∈ f.q, skipsSlot i x = true) ∧
  (∀ x ∈ f.d, skipsSlot i x = true)

private def Frontier.localValid {n : Nat} (i : Fin n) (f : Frontier n) (a : Assignment n) : Prop :=
  (∀ r ∈ f.rest, Apply.Holds a r) ∧
  (∀ x ∈ f.a, Subtype (x.subst a) (a .producer i)) ∧
  (∀ x ∈ f.b, Accepts CastTable.empty (x.subst a) (a .demand i)) ∧
  (∀ x ∈ f.q, Subtype (a .producer i) (x.subst a)) ∧
  (∀ x ∈ f.d, Accepts CastTable.empty (a .producer i) (x.subst a))


private theorem mem_rest {n : Nat} (parts : List (Piece n)) (x : Bound (Fin n)) :
    x ∈ parts.filterMap Piece.pickRest ↔ Piece.rest x ∈ parts :=
  piece_filter_exact _ _ (fun v x => by cases v <;> simp [Piece.pickRest]) parts x

private theorem mem_as {n : Nat} (parts : List (Piece n)) (x : Ty (Fin n) .producer) :
    x ∈ parts.filterMap Piece.pickInSub ↔ Piece.intoSub x ∈ parts :=
  piece_filter_exact _ _ (fun v x => by cases v <;> simp [Piece.pickInSub]) parts x

private theorem mem_bs {n : Nat} (parts : List (Piece n)) (x : Ty (Fin n) .producer) :
    x ∈ parts.filterMap Piece.pickInAcc ↔ Piece.intoAcc x ∈ parts :=
  piece_filter_exact _ _ (fun v x => by cases v <;> simp [Piece.pickInAcc]) parts x

private theorem mem_qs {n : Nat} (parts : List (Piece n)) (x : Ty (Fin n) .producer) :
    x ∈ parts.filterMap Piece.pickOutSub ↔ Piece.fromSub x ∈ parts :=
  piece_filter_exact _ _ (fun v x => by cases v <;> simp [Piece.pickOutSub]) parts x

private theorem mem_ds {n : Nat} (parts : List (Piece n)) (x : Ty (Fin n) .demand) :
    x ∈ parts.filterMap Piece.pickOutAcc ↔ Piece.fromAcc x ∈ parts :=
  piece_filter_exact _ _ (fun v x => by cases v <;> simp [Piece.pickOutAcc]) parts x

private theorem summarize_scoped {n : Nat} (i : Fin n) (parts : List (Piece n))
    (safe : ∀ x ∈ parts, Piece.safe i x = true) : Frontier.scoped i (summarize parts) := by
  refine ⟨?_,?_,?_,?_,?_⟩
  · intro x seen; exact safe _ ((mem_rest parts x).mp seen)
  · intro x seen; exact safe _ ((mem_as parts x).mp seen)
  · intro x seen; exact safe _ ((mem_bs parts x).mp seen)
  · intro x seen; exact safe _ ((mem_qs parts x).mp seen)
  · intro x seen; exact safe _ ((mem_ds parts x).mp seen)

private theorem summarize_holds {n : Nat} (i : Fin n) (parts : List (Piece n)) (a : Assignment n) :
    (∀ x ∈ parts, Apply.Holds a (x.written i)) ↔ (summarize parts).localValid i a := by
  constructor
  · intro h
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro x seen; exact h _ ((mem_rest parts x).mp seen)
    · intro x seen; exact h _ ((mem_as parts x).mp seen)
    · intro x seen; exact h _ ((mem_bs parts x).mp seen)
    · intro x seen; exact h _ ((mem_qs parts x).mp seen)
    · intro x seen; exact h _ ((mem_ds parts x).mp seen)

  · rintro ⟨rest,as,bs,qs,ds⟩ x used
    cases x with
    | rest x => exact rest x ((mem_rest parts x).mpr used)
    | intoSub x => exact as x ((mem_as parts x).mpr used)
    | intoAcc x => exact bs x ((mem_bs parts x).mpr used)
    | fromSub x => exact qs x ((mem_qs parts x).mpr used)
    | fromAcc x => exact ds x ((mem_ds parts x).mpr used)

private theorem cut_read_holds {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (parts : List (Piece n)) (read : allCutPieces i rows = some parts) (a : Assignment n) :
    (∀ b ∈ rows, Apply.Holds a b) ↔ (summarize parts).localValid i a := by
  rw [← (cut_pieces_exact i rows parts read).1,← summarize_holds]
  simp only [List.mem_map]
  exact ⟨fun h p selected => h _ ⟨p,selected,rfl⟩,
    fun h q ⟨p,selected,eq⟩ => eq ▸ h p selected⟩



private def freezeSources {n : Nat} : List (Ty (Fin n) .producer) → Option (List MonoTy)
  | [] => some []
  | x::xs => do
    let p ← CloseWrittenType.close x
    let ps ← freezeSources xs
    return p::ps

private theorem freeze_sources_exact {n : Nat} (xs : List (Ty (Fin n) .producer))
    (closed : List MonoTy) (h : freezeSources xs = some closed) (a : Assignment n) :
    xs.map (fun t => t.subst a) = closed := by
  induction xs generalizing closed with
  | nil => simpa [freezeSources] using h
  | cons x xs ih =>
    cases p : CloseWrittenType.close x with
    | none => simp [freezeSources,p] at h
    | some v =>
      cases q : freezeSources xs with
      | none => simp [freezeSources,p,q] at h
      | some vs =>
        have eq : v::vs = closed := by simpa [freezeSources,p,q] using h
        subst closed
        simp [CloseWrittenType.closed_subst _ _ p a,ih vs q]

private def grid {n : Nat} {α β : Type} (write : α → β → Bound (Fin n))
    (xs : List α) (ys : List β) : List (Bound (Fin n)) :=
  xs.flatMap (fun x => ys.map (write x))

private theorem grid_holds {n : Nat} {α β : Type} (a : Assignment n)
    (write : α → β → Bound (Fin n)) (xs : List α) (ys : List β) :
    (∀ r ∈ grid write xs ys, Apply.Holds a r) ↔
      ∀ x ∈ xs, ∀ y ∈ ys, Apply.Holds a (write x y) := by
  constructor
  · intro h x within y used
    exact h _ (List.mem_flatMap.mpr ⟨x,within,List.mem_map_of_mem used⟩)
  · intro h r used
    obtain ⟨x,belongs,more⟩ := List.mem_flatMap.mp used
    obtain ⟨y,seen,rfl⟩ := List.mem_map.mp more
    exact h x belongs y seen

private theorem forall_mapped {α β : Type} (xs : List α) (f : α → β) (H : β → Prop) :
    (∀ y ∈ xs.map f, H y) ↔ ∀ x ∈ xs, H (f x) := by
  exact ⟨fun h x used => h _ (List.mem_map_of_mem used),
    fun h y hs => by obtain ⟨x,use,rfl⟩ := List.mem_map.mp hs; exact h x use⟩

private def bridges (b : List MonoTy) : List MonoTy :=
  if b.isEmpty then [] else [signedCutBridge b]

private theorem bridges_exact (b : List MonoTy) (q : MonoTy) :
    (∀ p ∈ bridges b, Subtype p q) ↔ Subtype (signedCutBridge b) q := by
  cases b with
  | nil => simp [bridges,empty_signed_cut_bridge,Order.never_is_bottom]
  | cons x xs => simp [bridges]

private def Frontier.projectBase {n : Nat} (f : Frontier n) : List (Bound (Fin n)) :=
  f.rest ++ grid Bound.subtype f.a f.q ++ grid Bound.accepts f.a f.d ++ grid Bound.accepts f.b f.d

private def Frontier.project {n : Nat} (f : Frontier n) : Option (List (Bound (Fin n))) :=
  if f.q.isEmpty then some f.projectBase
  else do
    let closed ← freezeSources f.b
    return f.projectBase ++ grid Bound.subtype ((bridges closed).map MonomorphicCtor.liftClosed) f.q

private def Frontier.exposed {n : Nat} (f : Frontier n) (a : Assignment n) : Prop :=
  (∀ r ∈ f.rest, Apply.Holds a r) ∧
  CutExterior (f.a.map (fun x => x.subst a)) (f.b.map (fun x => x.subst a))
    (f.q.map (fun x => x.subst a)) (f.d.map (fun x => x.subst a))

private theorem project_base_holds {n : Nat} (f : Frontier n) (a : Assignment n) :
    (∀ r ∈ f.projectBase, Apply.Holds a r) ↔
    (∀ r ∈ f.rest, Apply.Holds a r) ∧
    (∀ q ∈ f.q, ∀ x ∈ f.a, Subtype (x.subst a) (q.subst a)) ∧
    (∀ d ∈ f.d, ∀ x ∈ f.a, Accepts CastTable.empty (x.subst a) (d.subst a)) ∧
    (∀ d ∈ f.d, ∀ x ∈ f.b, Accepts CastTable.empty (x.subst a) (d.subst a)) := by
  simp only [Frontier.projectBase,List.forall_mem_append,grid_holds,Apply.Holds]
  constructor
  · rintro ⟨⟨⟨rest,s⟩,a⟩,b⟩
    exact ⟨rest,fun q mq x mx => s x mx q mq,fun d md x mx => a x mx d md,fun d md x mx => b x mx d md⟩
  · rintro ⟨rest,s,a,b⟩
    exact ⟨⟨⟨rest,fun x mx q mq => s q mq x mx⟩,fun x mx d md => a d md x mx⟩,fun x mx d md => b d md x mx⟩

private theorem exposed_iff {n : Nat} (f : Frontier n) (a : Assignment n) :
    f.exposed a ↔
      (∀ r ∈ f.projectBase, Apply.Holds a r) ∧
      ∀ q ∈ f.q, Subtype (signedCutBridge (f.b.map (fun t => t.subst a))) (q.subst a) := by
  rw [project_base_holds]
  unfold Frontier.exposed CutExterior
  simp only [forall_mapped]
  constructor
  · rintro ⟨r,s,t⟩
    exact ⟨⟨r,fun q h => (s q h).1,fun d h => (t d h).1,fun d h => (t d h).2⟩,fun q h => (s q h).2⟩
  · rintro ⟨⟨r,s,a,b⟩,g⟩
    exact ⟨r,fun q h => ⟨s q h,g q h⟩,fun d h => ⟨a d h,b d h⟩⟩

private theorem project_holds {n : Nat} (f : Frontier n) (out : List (Bound (Fin n)))
    (seen : f.project = some out) (a : Assignment n) :
    (∀ r ∈ out, Apply.Holds a r) ↔ f.exposed a := by
  rw [exposed_iff]
  unfold Frontier.project at seen
  split at seen
  · rename_i empty
    have same : f.projectBase = out := Option.some.inj seen
    subst out
    have noNeed : ∀ q ∈ f.q, Subtype (signedCutBridge (f.b.map (fun t => t.subst a))) (q.subst a) := by
      have ε : f.q = [] := List.isEmpty_iff.mp empty
      simp [ε]
    exact ⟨fun h => ⟨h,noNeed⟩,And.left⟩
  · cases frozen : freezeSources f.b with
    | none => simp [frozen] at seen
    | some closed =>
      have same : f.projectBase ++ grid Bound.subtype
          ((bridges closed).map MonomorphicCtor.liftClosed) f.q = out := by simpa [frozen] using seen
      subst out
      rw [freeze_sources_exact f.b closed frozen a]
      simp only [List.forall_mem_append,grid_holds,forall_mapped,Apply.Holds,MonomorphicCtor.subst_lift_closed]
      constructor
      · rintro ⟨base,extra⟩
        exact ⟨base,fun q h => (bridges_exact closed _).mp (fun b hb => extra b hb q h)⟩
      · rintro ⟨base,extra⟩
        exact ⟨base,fun p hp q h => (bridges_exact closed _).mpr (extra q h) p hp⟩

private def fitSlot {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (view : Polarity) (j : Fin n) : Ty Empty view :=
  if j=i then match view with | .producer => p | .demand => d
  else a view j

private theorem fit_slot_good {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (coherent : Intro.Compatible a) (compat : ObsCoherent d p) :
    Intro.Compatible (fitSlot a i p d) := by
  intro j c depth obs h
  by_cases eq : j=i
  · subst j
    simpa [fitSlot] using compat c depth obs (by simpa [fitSlot] using h)
  · simpa [fitSlot,eq] using coherent j c depth obs (by simpa [fitSlot,eq] using h)

private theorem fit_slot_away {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    {view : Polarity} (t : Ty (Fin n) view) (safe : skipsSlot i t = true) :
    t.subst (fitSlot a i p d) = t.subst a := by
  apply subst_agrees_away _ _ _ _ _ safe
  intro view j unseen
  have ne : j ≠ i := of_decide_eq_false unseen
  simp [fitSlot,ne]

private theorem fit_slot_bound_away {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (b : Bound (Fin n)) (safe : skipsBoundSlot i b = true) :
    Apply.Holds (fitSlot a i p d) b ↔ Apply.Holds a b := by
  cases b <;>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp safe <;>
    simp [Apply.Holds,fit_slot_away a i p d _ l,fit_slot_away a i p d _ r]

private theorem frontier_exact {n : Nat} (i : Fin n) (f : Frontier n)
    (scope : f.scoped i) :
    (∃ a, Intro.Compatible a ∧ f.localValid i a) ↔ ∃ a, Intro.Compatible a ∧ f.exposed a := by
  constructor
  · rintro ⟨a,coherent,rest,low,args,upper,needs⟩
    refine ⟨a,coherent,rest,(signed_cut_exact _ _ _ _).mp ⟨a .producer i,a .demand i,?_,?_,?_⟩⟩
    · exact ⟨coherent i,(forall_mapped _ _ _).mpr low,(forall_mapped _ _ _).mpr args⟩
    · exact (forall_mapped _ _ _).mpr upper
    · exact (forall_mapped _ _ _).mpr needs
  · rintro ⟨a,coherent,rest,h⟩
    obtain ⟨p,d,⟨cohere,aLower,bLower⟩,qUpper,dUpper⟩ := (signed_cut_exact _ _ _ _).mpr h
    refine ⟨fitSlot a i p d,fit_slot_good a i p d coherent cohere,?_,?_,?_,?_,?_⟩
    · intro x used
      exact (fit_slot_bound_away a i p d x (scope.1 x used)).mpr (rest x used)
    · intro x used
      simpa [fitSlot,fit_slot_away a i p d x (scope.2.1 x used)] using
        (forall_mapped _ _ _).mp aLower x used
    · intro x used
      simpa [fitSlot,fit_slot_away a i p d x (scope.2.2.1 x used)] using
        (forall_mapped _ _ _).mp bLower x used
    · intro x used
      simpa [fitSlot,fit_slot_away a i p d x (scope.2.2.2.1 x used)] using
        (forall_mapped _ _ _).mp qUpper x used
    · intro x used
      simpa [fitSlot,fit_slot_away a i p d x (scope.2.2.2.2 x used)] using
        (forall_mapped _ _ _).mp dUpper x used



def RowsSatisfiable {n : Nat} (rows : List (Bound (Fin n))) : Prop :=
  ∃ a : Assignment n, Intro.Compatible a ∧ ∀ b ∈ rows, Apply.Holds a b

theorem rows_satisfiable_exact (s : Scheme) :
    RowsSatisfiable s.bounds ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨a,coherent,rows⟩
    exact ⟨s.body.subst a,(scheme_rows_model _ _).mpr ⟨a,coherent,rows,rfl⟩⟩
  · rintro ⟨t,h⟩
    obtain ⟨a,coherent,rows,_⟩ := (scheme_rows_model _ _).mp h
    exact ⟨a,coherent,rows⟩

private def Frontier.hasIncident {n : Nat} (f : Frontier n) : Bool :=
  !(f.a ++ f.b ++ f.q).isEmpty || !f.d.isEmpty

/-- Try the same logical cut at any slot, regardless of the shape of its
open sources. A nonlocal occurrence is not erased. Full-cast outgoing
edges from an open accepting source are deferred, not weakened. -/
def eliminatePort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) := do
  let parts ← allCutPieces i rows
  let f := summarize parts
  if f.hasIncident then f.project else none

theorem eliminate_port_exact {n : Nat} (i : Fin n) (old new : List (Bound (Fin n)))
    (seen : eliminatePort i old = some new) :
    RowsSatisfiable new ↔ RowsSatisfiable old := by
  cases read : allCutPieces i old with
  | none => simp [eliminatePort,read] at seen
  | some parts =>
    have scope := summarize_scoped i parts (cut_pieces_exact i old parts read).2
    have expands : (summarize parts).project = some new := by
      by_cases used : (summarize parts).hasIncident = true
      · simpa [eliminatePort,read,used] using seen
      · simp [eliminatePort,read,used] at seen
    unfold RowsSatisfiable
    calc
      (∃ a : Assignment n, Intro.Compatible a ∧ ∀ r ∈ new, Apply.Holds a r) ↔
          ∃ a : Assignment n, Intro.Compatible a ∧ (summarize parts).exposed a :=
        exists_congr (fun a => and_congr_right (fun _ => project_holds _ _ expands a))
      _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ (summarize parts).localValid i a :=
        (frontier_exact i _ scope).symm
      _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ ∀ r ∈ old, Apply.Holds a r :=
        exists_congr (fun a => and_congr_right (fun _ => (cut_read_holds i old parts read a).symm))


private def cutHere {n : Nat} (i : Fin n) (j : Fin n) : Bool := decide (j=i)

private def keepsProducer {n : Nat} (i : Fin n) {v : Polarity} (t : Ty (Fin n) v) : Bool :=
  withoutViews (onlyNegative (cutHere i)) t

private def keepsDemand {n : Nat} (i : Fin n) {v : Polarity} (t : Ty (Fin n) v) : Bool :=
  withoutViews (onlyPositive (cutHere i)) t

private theorem only_producer_pressure {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (increases : DemandContainment.Includes (a .producer i) p)
    {v : Polarity} (t : Ty (Fin n) v) (guard : keepsProducer i t = true) :
    OrderedView a (fitSlot a i p d) t := by
  let mid := fitSlot a i p (a .demand i)
  have pos : ∀ j, DemandContainment.Includes (a .producer j) (mid .producer j) := by
    intro j c k obs seen
    by_cases same : j=i
    · subst j
      simpa [mid,fitSlot] using increases c k obs seen
    · simpa [mid,fitSlot,same] using seen
  have neg : ∀ j, DemandContainment.Includes (mid .demand j) (a .demand j) := by
    intro j c k obs seen
    by_cases same : j=i
    · subst j; simpa [mid,fitSlot] using seen
    · simpa [mid,fitSlot,same] using seen
  have pressure := signed_substitution a mid pos neg t
  have same : t.subst mid = t.subst (fitSlot a i p d) := by
    apply subst_agrees_away _ _ _ _ _ guard
    intro view j permitted
    cases view with
    | producer => by_cases eq : j=i <;> simp [mid,fitSlot,eq]
    | demand =>
      have ne : j ≠ i := of_decide_eq_false permitted
      simp [mid,fitSlot,ne]
  cases v <;> simpa only [OrderedView,same] using pressure

private theorem only_demand_pressure {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (increases : DemandContainment.Includes (a .demand i) d)
    {v : Polarity} (t : Ty (Fin n) v) (guard : keepsDemand i t = true) :
    OrderedView (fitSlot a i p d) a t := by
  let mid := fitSlot a i (a .producer i) d
  have pos : ∀ j, DemandContainment.Includes (mid .producer j) (a .producer j) := by
    intro j c k obs seen
    by_cases same : j=i
    · subst j; simpa [mid,fitSlot] using seen
    · simpa [mid,fitSlot,same] using seen
  have neg : ∀ j, DemandContainment.Includes (a .demand j) (mid .demand j) := by
    intro j c k obs seen
    by_cases same : j=i
    · subst j; simpa [mid,fitSlot] using increases c k obs seen
    · simpa [mid,fitSlot,same] using seen
  have pressure := signed_substitution mid a pos neg t
  have same : t.subst mid = t.subst (fitSlot a i p d) := by
    apply subst_agrees_away _ _ _ _ _ guard
    intro view j permitted
    cases view with
    | demand => by_cases eq : j=i <;> simp [mid,fitSlot,eq]
    | producer =>
      have ne : j ≠ i := of_decide_eq_false permitted
      simp [mid,fitSlot,ne]
  cases v <;> simpa only [OrderedView,same] using pressure

private def covariantBound {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .subtype p q => keepsProducer i p && keepsDemand i q
  | .accepts p d => keepsProducer i p && keepsProducer i d

private theorem advance_covariant_bound {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (pos : DemandContainment.Includes (a .producer i) p) (neg : DemandContainment.Includes (a .demand i) d)
    (row : Bound (Fin n)) (admitted : covariantBound i row = true) (prior : Apply.Holds a row) :
    Apply.Holds (fitSlot a i p d) row := by
  cases row with
  | subtype q t =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp admitted
    have grows := only_producer_pressure a i p d pos q l
    have less := only_demand_pressure a i p d neg t r
    intro c demand right k obs test
    exact grows c k obs (prior c demand (fun j u h => less c j u (right j u h)) k obs test)
  | accepts q t =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp admitted
    have grows := only_producer_pressure a i p d pos q l
    have less := only_producer_pressure a i p d pos t r
    intro k obs test
    exact grows CastTable.empty k obs (prior k obs (less CastTable.empty k obs test))

private def fixedSlotWritten {n : Nat} (i : Fin n) (p : MonoTy) (d : Demand)
    (v : Polarity) (j : Fin n) : Ty (Fin n) v :=
  if j=i then
    match v with
    | .producer => MonomorphicCtor.liftClosed p
    | .demand => MonomorphicCtor.liftClosed d
  else .param j

private def fixedBound {n : Nat} (i : Fin n) (p : MonoTy) (d : Demand) : Bound (Fin n) → Bound (Fin n)
  | .subtype x y => .subtype (x.subst (fixedSlotWritten i p d)) (y.subst (fixedSlotWritten i p d))
  | .accepts x y => .accepts (x.subst (fixedSlotWritten i p d)) (y.subst (fixedSlotWritten i p d))

private theorem fixed_written_value {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    {v : Polarity} (t : Ty (Fin n) v) :
    (t.subst (fixedSlotWritten i p d)).subst a = t.subst (fitSlot a i p d) := by
  rw [Intro.subst_comp]
  congr 1
  funext v j
  by_cases eq : j=i
  · subst j
    cases v <;> simp [fixedSlotWritten,fitSlot,MonomorphicCtor.subst_lift_closed]
  · simp [fixedSlotWritten,fitSlot,eq,Ty.subst]

private theorem fixed_bound_holds {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (row : Bound (Fin n)) :
    Apply.Holds a (fixedBound i p d row) ↔ Apply.Holds (fitSlot a i p d) row := by
  cases row <;> simp [fixedBound,Apply.Holds,fixed_written_value]

private def demandRemainder {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filter fun row => (directDemandInput i row).isNone

private theorem closed_raise_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (bs : List MonoTy) (frozen : freezeSources (writtenHiddenArgs i rows) = some bs)
    (safe : ∀ row ∈ demandRemainder i rows, covariantBound i row = true) :
    RowsSatisfiable ((demandRemainder i rows).map (fixedBound i (signedCutBridge bs) (signedCutDemand bs))) ↔
    RowsSatisfiable rows := by
  constructor
  · rintro ⟨a,coherent,valid⟩
    let p := signedCutBridge bs
    let d := signedCutDemand bs
    let new := fitSlot a i p d
    have fits : ∀ b ∈ bs, Accepts CastTable.empty b d :=
      (join_lower_exact _ _).mp (canonical_greatest (joinLower bs)).1
    refine ⟨new,fit_slot_good _ _ _ _ coherent (fun c k q => (signed_cut_bridge_is_paired _ c k q).mp),?_⟩
    intro row inOriginal
    cases isInput : directDemandInput i row with
    | none =>
      have used : row ∈ demandRemainder i rows := List.mem_filter.mpr ⟨inOriginal,by simp [isInput]⟩
      exact (fixed_bound_holds a i p d row).mp (valid _ (List.mem_map_of_mem used))
    | some t =>
      have one : t ∈ writtenHiddenArgs i rows := List.mem_filterMap.mpr ⟨row,inOriginal,isInput⟩
      have closed : t.subst new ∈ bs := by rw [← freeze_sources_exact _ _ frozen new]; exact List.mem_map_of_mem one
      rw [direct_input_exact isInput]
      change Accepts CastTable.empty (t.subst new) (fitSlot a i p d .demand i)
      simpa [fitSlot] using fits _ closed
  · rintro ⟨a,coherent,valid⟩
    let p := signedCutBridge bs
    let d := signedCutDemand bs
    have supplied : ∀ v ∈ bs, Accepts CastTable.empty v (a .demand i) := by
      intro v used
      rw [← freeze_sources_exact _ _ frozen a] at used
      obtain ⟨t,inside,rfl⟩ := List.mem_map.mp used
      obtain ⟨row,bound,matchRow⟩ := List.mem_filterMap.mp inside
      have before := valid row bound
      rw [direct_input_exact matchRow] at before
      exact before
    have maxd := (canonical_greatest (joinLower bs)).2 (a .demand i) ((join_lower_exact _ _).mpr supplied)
    have maxp : DemandContainment.Includes (a .producer i) p :=
      fun c k q h => (signed_cut_bridge_is_paired bs c k q).mpr (maxd c k q (coherent i c k q h))
    refine ⟨a,coherent,?_⟩
    intro out found
    obtain ⟨row,spare,rfl⟩ := List.mem_map.mp found
    exact (fixed_bound_holds _ _ _ _ _).mpr
      (advance_covariant_bound a i p d maxp maxd row (safe row spare) (valid row (List.mem_filter.mp spare).1))

/-- A closed accepting frontier can also be eliminated when the slot is
nested, as long as growing its usable observations only helps each
remaining comparison. This is one variance rule, not a shape test. -/
def eliminateCovariantPort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  let rest := demandRemainder i rows
  if rows.any (fun r => !skipsBoundSlot i r) && rest.all (covariantBound i) then do
    let closed ← freezeSources (writtenHiddenArgs i rows)
    return rest.map (fixedBound i (signedCutBridge closed) (signedCutDemand closed))
  else none

theorem eliminate_covariant_port_exact {n : Nat} (i : Fin n) (rows out : List (Bound (Fin n)))
    (known : eliminateCovariantPort i rows = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable rows := by
  unfold eliminateCovariantPort at known
  dsimp only at known
  split at known
  · rename_i allowed
    have guard := (Bool.and_eq_true_iff.mp allowed).2
    cases closed : freezeSources (writtenHiddenArgs i rows) with
    | none => simp [closed] at known
    | some bs =>
      simp [closed] at known
      subst out
      exact closed_raise_exact i rows bs closed (List.all_eq_true.mp guard)
  · contradiction

#print axioms eliminateCovariantPort
#print axioms eliminate_covariant_port_exact



private theorem mirror_call_observations (d : Demand) (p : MonoTy)
    (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (.arrow (mirrorLeast d) (greatestProducerView p) : MonoTy) q ↔
    Probe.holdsAt c k (.arrow (canonicalLeast d) (canonicalGreat p) : Demand) q := by
  cases k with
  | zero =>
    cases q <;> try rfl
    case call arg out =>
      exact and_congr Iff.rfl (greatest_producer_view_exact p c 0 out)
  | succ k =>
    cases q <;> try rfl
    case call arg out =>
      change ((∀ test, Probe.holdsAt CastTable.empty k (mirrorLeast d) test →
          Probe.holdsAt c k arg test) ∧ Probe.holdsAt c (k+1) (greatestProducerView p) out) ↔
        ((∀ test, Probe.holdsAt CastTable.empty k (canonicalLeast d) test →
          Probe.holdsAt c k arg test) ∧ Probe.holdsAt c (k+1) (canonicalGreat p) out)
      exact and_congr
        (forall_congr' fun test => imp_congr_left (least_has_exact_mirror d CastTable.empty k test).symm)
        (greatest_producer_view_exact p c (k+1) out)

private theorem bridge_call_output_exact (s : MonoTy) (call : CallProfile)
    (head : callProfile s = some call) (live : producerHeads s ≠ some [])
    (target : MonoTy) :
    Subtype (greatestProducerView s) (.arrow .never target) ↔
    Subtype (greatestProducerView call.output) target := by
  have best := canonical_greatest s
  have shape := greatest_demand_for_calls s call head live _ _
    (canonical_least call.formal) (canonical_greatest call.output)
  let callable : MonoTy := .arrow (mirrorLeast call.formal) (greatestProducerView call.output)
  have exactObs (c : CastTable) (k : Nat) (q : Probe) :
      Probe.holdsAt c k (greatestProducerView s) q ↔ Probe.holdsAt c k callable q :=
    (greatest_producer_view_exact s c k q).trans
      (Iff.trans ⟨shape.2 _ best.1 c k q,best.2 _ shape.1 c k q⟩
        (mirror_call_observations _ _ _ _ _).symm)
  have into : Subtype (greatestProducerView s) callable :=
    FunctionOrder.subtype_of_probes (fun c k q => (exactObs c k q).mpr)
  have out : Subtype callable (greatestProducerView s) :=
    FunctionOrder.subtype_of_probes (fun c k q => (exactObs c k q).mp)
  constructor
  · intro cmp
    exact FunctionOrder.sub_arrow_result (Order.subtype_trans out cmp)
  · intro cmp
    exact Order.subtype_trans into (Order.subtype_trans
      (FunctionOrder.arrow_domain _ (fun k q _ => FunctionOrder.neverProbe _ k q))
      (FunctionOrder.arrow_result cmp .never))

private def joinedWritten {n : Nat} : List (Ty (Fin n) .producer) → Ty (Fin n) .producer
  | [] => .never
  | x::xs => .union x (joinedWritten xs)

private theorem joined_written_value {n : Nat} (a : Assignment n) (xs : List (Ty (Fin n) .producer)) :
    (joinedWritten xs).subst a = joinLower (xs.map (fun p => p.subst a)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [joinedWritten,joinLower,Ty.subst,ih]

private def callOutputs {n : Nat} {p : Polarity} :
    Ty (Fin n) p → Option (List (Ty (Fin n) .producer))
  | .never => some []
  | .arrow _ r =>
    match p with
    | .producer => some [r]
    | .demand => none
  | .union x y => do
    let l ← callOutputs x
    let r ← callOutputs y
    return l ++ r
  | _ => none
termination_by structural s => s

private theorem call_outputs_exact {n : Nat} (a : Assignment n) (source : Ty (Fin n) .producer)
    (out : List (Ty (Fin n) .producer)) (read : callOutputs source = some out) :
    ∃ v, callProfile (source.subst a) = some v ∧
      producerHeads (source.subst a) = (if out.isEmpty then some [] else none) ∧
      ∀ d, Accepts CastTable.empty v.output d ↔ ∀ x ∈ out, Accepts CastTable.empty (x.subst a) d := by
  cases source with
  | never =>
    have eq : out = [] := by simpa [callOutputs,Eq.comm] using read
    subst out
    exact ⟨⟨.any,.never⟩,rfl,rfl,fun d => by simp [Order.never_accepts_all_demands]⟩
  | arrow d p =>
    have eq : out = [p] := by simpa [callOutputs,Eq.comm] using read
    subst out
    exact ⟨⟨d.subst a,p.subst a⟩,rfl,rfl,fun d => by simp⟩
  | union l r =>
    cases lhs : callOutputs l with
    | none => simp [callOutputs,lhs] at read
    | some ls =>
      cases rhs : callOutputs r with
      | none => simp [callOutputs,lhs,rhs] at read
      | some rs =>
        have eq : ls ++ rs = out := by simpa [callOutputs,lhs,rhs] using read
        subst out
        obtain ⟨vl,vhl,hl,acl⟩ := call_outputs_exact a l ls lhs
        obtain ⟨vr,vhr,hr,acr⟩ := call_outputs_exact a r rs rhs
        refine ⟨⟨.inter vl.formal vr.formal,.union vl.output vr.output⟩,?_,?_,?_⟩
        · simp [Ty.subst,callProfile,vhl,vhr]
        · rw [Ty.subst,producerHeads,hl,hr]
          cases ls <;> cases rs <;> rfl
        · intro d
          rw [Order.accepts_union_iff,acl,acr,List.forall_mem_append]
  | param | any | bool | int | unit | nominal | record => simp [callOutputs] at read
termination_by sizeOf source

private theorem greatest_views_agree {p q : MonoTy}
    (same : ∀ d, Accepts CastTable.empty p d ↔ Accepts CastTable.empty q d)
    (c : CastTable) (k : Nat) (probe : Probe) :
    Probe.holdsAt c k (greatestProducerView p) probe ↔
    Probe.holdsAt c k (greatestProducerView q) probe := by
  have left := canonical_greatest p
  have right := canonical_greatest q
  exact (greatest_producer_view_exact _ _ _ _).trans
    (Iff.trans ⟨right.2 _ ((same _).mp left.1) c k probe,left.2 _ ((same _).mpr right.1) c k probe⟩
      (greatest_producer_view_exact _ _ _ _).symm)

private theorem list_call_bridge_exact {n : Nat} (a : Assignment n)
    (inputs outputs : List (Ty (Fin n) .producer)) (seen : callOutputs (joinedWritten inputs) = some outputs)
    (r : MonoTy) :
    Subtype (signedCutBridge (inputs.map (fun t => t.subst a))) (.arrow .never r) ↔
      Subtype (signedCutBridge (outputs.map (fun t => t.subst a))) r := by
  obtain ⟨profile,shape,heads,receives⟩ := call_outputs_exact a (joinedWritten inputs) outputs seen
  rw [joined_written_value] at shape heads
  let u := joinLower (inputs.map (fun t => t.subst a))
  let v := joinLower (outputs.map (fun t => t.subst a))
  by_cases noOut : outputs.isEmpty = true
  · have empty : outputs = [] := List.isEmpty_iff.mp noOut
    subst outputs
    have anyProbe (c : CastTable) (k : Nat) (q : Probe) : Probe.holdsAt c k (greatestProducerView u) q := by
      apply (greatest_producer_view_exact u c k q).mpr
      exact (canonical_greatest u).2 _ (greatest_bottom u heads).1 _ _ _ (FunctionOrder.neverProbe _ _ _)
    exact ⟨fun _ => empty_signed_cut_bridge ▸ Order.never_is_bottom _,
      fun _ => FunctionOrder.subtype_of_probes (fun c k q _ => anyProbe c k q)⟩
  · have live : producerHeads u ≠ some [] := by
      change producerHeads u = (if outputs.isEmpty then some [] else none) at heads
      rw [heads]
      simp [noOut]
    have obs := greatest_views_agree (show ∀ d, Accepts CastTable.empty profile.output d ↔ Accepts CastTable.empty v d from
      fun d => (receives d).trans (Iff.trans (forall_mapped outputs (fun t => t.subst a) (fun t => Accepts CastTable.empty t d)).symm (join_lower_exact _ _).symm))
    have eq : Subtype (greatestProducerView profile.output) r ↔ Subtype (greatestProducerView v) r := by
      constructor
      · exact Order.subtype_trans (FunctionOrder.subtype_of_probes (fun c k q => (obs c k q).mp))
      · exact Order.subtype_trans (FunctionOrder.subtype_of_probes (fun c k q => (obs c k q).mpr))
    exact (bridge_call_output_exact u profile shape live r).trans eq


/-- For a live callable, rigidifying both sides of an open call is exact.
The negative boundary returns to ordinary empty-table acceptance; the
positive boundary is still a subtype check in every cast table. -/
theorem rigidified_callable_with_rigidified_formal (src arg target : MonoTy)
    (profile : CallProfile) (head : callProfile src = some profile)
    (live : producerHeads src ≠ some []) :
    Subtype (greatestProducerView src) (.arrow (canonicalGreat arg) target) ↔
      Accepts CastTable.empty arg profile.formal ∧
      Subtype (greatestProducerView profile.output) target := by
  have maxOriginal := canonical_greatest src
  have maxArrow := greatest_demand_for_calls src profile head live _ _
    (canonical_least profile.formal) (canonical_greatest profile.output)
  let callable : MonoTy := .arrow (mirrorLeast profile.formal) (greatestProducerView profile.output)
  have same (c : CastTable) (depth : Nat) (q : Probe) :
      Probe.holdsAt c depth (greatestProducerView src) q ↔ Probe.holdsAt c depth callable q :=
    (greatest_producer_view_exact src c depth q).trans
      (Iff.trans ⟨maxArrow.2 _ maxOriginal.1 c depth q,maxOriginal.2 _ maxArrow.1 c depth q⟩
        (mirror_call_observations _ _ _ _ _).symm)
  have into : Subtype (greatestProducerView src) callable :=
    FunctionOrder.subtype_of_probes (fun c k q => (same c k q).mpr)
  have out : Subtype callable (greatestProducerView src) :=
    FunctionOrder.subtype_of_probes (fun c k q => (same c k q).mp)
  have acceptsMirror (p : MonoTy) :
      Accepts CastTable.empty p (mirrorLeast profile.formal) ↔
      Accepts CastTable.empty p profile.formal := by
    have best := canonical_least profile.formal
    constructor
    · intro claim k q goal
      exact claim k q ((least_has_exact_mirror _ _ _ _).mp (best.1 k q goal))
    · intro claim k q goal
      exact best.2 p claim CastTable.empty k q ((least_has_exact_mirror _ _ _ _).mpr goal)
  have mirrorOriginal (d : Demand) :
      Accepts CastTable.empty (greatestProducerView arg) d ↔ Accepts CastTable.empty arg d := by
    have best := canonical_greatest arg
    constructor
    · intro lower k q need
      exact best.1 k q ((greatest_producer_view_exact arg CastTable.empty k q).mp (lower k q need))
    · intro lower k q need
      exact (greatest_producer_view_exact arg CastTable.empty k q).mpr (best.2 d lower CastTable.empty k q need)
  constructor
  · intro cmp
    have collapse := Order.subtype_trans out cmp
    have actual : Accepts CastTable.empty (greatestProducerView arg) (canonicalGreat arg) :=
      fun k q => (greatest_producer_view_exact arg CastTable.empty k q).mpr
    exact ⟨(acceptsMirror arg).mp ((mirrorOriginal _).mp
      (FunctionOrder.sub_arrow_accepts_argument collapse actual)),FunctionOrder.sub_arrow_result collapse⟩
  · rintro ⟨test,ret⟩
    have mirrored := (mirrorOriginal _).mpr ((acceptsMirror arg).mpr test)
    have contains : ∀ k q, Probe.holdsAt CastTable.empty k (mirrorLeast profile.formal) q →
        Probe.holdsAt CastTable.empty k (canonicalGreat arg) q :=
      fun k q need => (greatest_producer_view_exact arg CastTable.empty k q).mp (mirrored k q need)
    exact Order.subtype_trans into
      (Order.subtype_trans (FunctionOrder.arrow_domain _ contains) (FunctionOrder.arrow_result ret _))

private def callFormals {n : Nat} {p : Polarity} :
    Ty (Fin n) p → Option (Ty (Fin n) .demand)
  | .never => some .any
  | .arrow d _ =>
    match p with
    | .producer => some d
    | .demand => none
  | .union x y => do
    let l ← callFormals x
    let r ← callFormals y
    return .inter l r
  | _ => none
termination_by structural s => s

private theorem call_formals_exact {n : Nat} (a : Assignment n)
    (source : Ty (Fin n) .producer) (formal : Ty (Fin n) .demand) (profile : CallProfile)
    (read : callFormals source = some formal) (sub : callProfile (source.subst a) = some profile) :
    profile.formal = formal.subst a := by
  cases source with
  | never =>
    simp [callFormals] at read
    simp [Ty.subst,callProfile] at sub
    cases read
    subst profile
    rfl
  | arrow d p =>
    simp [callFormals] at read
    simp [Ty.subst,callProfile] at sub
    cases read
    subst profile
    rfl
  | union l r =>
    cases lhs : callFormals l with
    | none => simp [callFormals,lhs] at read
    | some ld =>
      cases rhs : callFormals r with
      | none => simp [callFormals,lhs,rhs] at read
      | some rd =>
        have eq : Ty.inter ld rd = formal := by simpa [callFormals,lhs,rhs] using read
        subst formal
        cases lp : callProfile (l.subst a) with
        | none => simp [Ty.subst,callProfile,lp] at sub
        | some lv =>
          cases rp : callProfile (r.subst a) with
          | none => simp [Ty.subst,callProfile,lp,rp] at sub
          | some rv =>
            have val : (⟨.inter lv.formal rv.formal,.union lv.output rv.output⟩ : CallProfile) = profile :=
              by simpa [Ty.subst,callProfile,lp,rp] using sub
            subst profile
            change Ty.inter lv.formal rv.formal = Ty.inter (ld.subst a) (rd.subst a)
            rw [call_formals_exact a l ld lv lhs lp,call_formals_exact a r rd rv rhs rp]
  | param | any | bool | int | unit | nominal | record => simp [callFormals] at read
termination_by sizeOf source

private theorem call_formals_empty {n : Nat} {source : Ty (Fin n) .producer}
    {formal : Ty (Fin n) .demand} (no : callOutputs source = some [])
    (f : callFormals source = some formal) (a : Assignment n) (p : MonoTy) :
    Accepts CastTable.empty p (formal.subst a) := by
  cases source with
  | never =>
    have same : (Ty.any : Ty (Fin n) .demand) = formal := by simpa [callFormals] using f
    subst formal
    exact FunctionOrder.acceptsAny _ _
  | union l r =>
    cases hl : callOutputs l with
    | none => simp [callOutputs,hl] at no
    | some ls =>
      cases hr : callOutputs r with
      | none => simp [callOutputs,hl,hr] at no
      | some rs =>
        have hlr : ls = [] ∧ rs = [] := by simpa [callOutputs,hl,hr] using no
        cases fl : callFormals l with
        | none => simp [callFormals,fl] at f
        | some ld =>
          cases fr : callFormals r with
          | none => simp [callFormals,fl,fr] at f
          | some rd =>
            have eq : Ty.inter ld rd = formal := by simpa [callFormals,fl,fr] using f
            subst formal
            exact (Order.accepts_inter_iff _ _ _ _).mpr
              ⟨call_formals_empty (hlr.1 ▸ hl) fl a p,call_formals_empty (hlr.2 ▸ hr) fr a p⟩
  | param | arrow | any | bool | int | unit | nominal | record => simp [callOutputs] at no
termination_by sizeOf source

private theorem list_call_argument_exact {n : Nat} (a : Assignment n)
    (inputs outputs : List (Ty (Fin n) .producer)) (formal : Ty (Fin n) .demand)
    (seen : callOutputs (joinedWritten inputs) = some outputs)
    (check : callFormals (joinedWritten inputs) = some formal) (arg r : MonoTy) :
    Subtype (signedCutBridge (inputs.map (fun t => t.subst a))) (.arrow (canonicalGreat arg) r) ↔
      Accepts CastTable.empty arg (formal.subst a) ∧
      Subtype (signedCutBridge (outputs.map (fun t => t.subst a))) r := by
  obtain ⟨profile,shape,heads,receives⟩ := call_outputs_exact a (joinedWritten inputs) outputs seen
  have fexact := call_formals_exact a _ formal profile check shape
  rw [joined_written_value] at shape heads
  let u := joinLower (inputs.map (fun t => t.subst a))
  let v := joinLower (outputs.map (fun t => t.subst a))
  by_cases noOut : outputs.isEmpty = true
  · have empty : outputs = [] := List.isEmpty_iff.mp noOut
    subst outputs
    have anyProbe (c : CastTable) (k : Nat) (q : Probe) : Probe.holdsAt c k (greatestProducerView u) q := by
      apply (greatest_producer_view_exact u c k q).mpr
      exact (canonical_greatest u).2 _ (greatest_bottom u heads).1 _ _ _ (FunctionOrder.neverProbe _ _ _)
    exact ⟨fun _ => ⟨call_formals_empty seen check a arg,empty_signed_cut_bridge ▸ Order.never_is_bottom _⟩,
      fun _ => FunctionOrder.subtype_of_probes (fun c k q _ => anyProbe c k q)⟩
  · have live : producerHeads u ≠ some [] := by
      change producerHeads u = (if outputs.isEmpty then some [] else none) at heads
      rw [heads]
      simp [noOut]
    have obs := greatest_views_agree (show ∀ d, Accepts CastTable.empty profile.output d ↔ Accepts CastTable.empty v d from
      fun d => (receives d).trans (Iff.trans (forall_mapped outputs (fun t => t.subst a) (fun t => Accepts CastTable.empty t d)).symm (join_lower_exact _ _).symm))
    have eq : Subtype (greatestProducerView profile.output) r ↔ Subtype (greatestProducerView v) r := by
      constructor
      · exact Order.subtype_trans (FunctionOrder.subtype_of_probes (fun c k q => (obs c k q).mp))
      · exact Order.subtype_trans (FunctionOrder.subtype_of_probes (fun c k q => (obs c k q).mpr))
    exact (rigidified_callable_with_rigidified_formal u arg r profile shape live).trans
      (and_congr (fexact ▸ Iff.rfl) eq)

#print axioms rigidified_callable_with_rigidified_formal
#print axioms list_call_argument_exact


private theorem joined_written_away {n : Nat} (i : Fin n) (xs : List (Ty (Fin n) .producer))
    (safe : ∀ t ∈ xs, skipsSlot i t = true) : skipsSlot i (joinedWritten xs) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (skipsSlot i x && skipsSlot i (joinedWritten xs)) = true
    exact Bool.and_eq_true_iff.mpr ⟨safe x List.mem_cons_self,
      ih (fun t mem => safe t (List.mem_cons_of_mem _ mem))⟩

private theorem call_outputs_away {n : Nat} (i : Fin n) (s : Ty (Fin n) .producer)
    (out : List (Ty (Fin n) .producer)) (read : callOutputs s = some out) (safe : skipsSlot i s = true) :
    ∀ t ∈ out, skipsSlot i t = true := by
  cases s with
  | never =>
    have eq : out = [] := by simpa [callOutputs,Eq.comm] using read
    subst out
    exact fun _ no => False.elim (List.not_mem_nil no)
  | arrow d p =>
    have eq : out = [p] := by simpa [callOutputs,Eq.comm] using read
    subst out
    intro t used
    have eq := List.mem_singleton.mp used
    subst t
    change (skipsSlot i d && skipsSlot i p) = true at safe
    exact (Bool.and_eq_true_iff.mp safe).2
  | union l r =>
    cases lhs : callOutputs l with
    | none => simp [callOutputs,lhs] at read
    | some ls =>
      cases rhs : callOutputs r with
      | none => simp [callOutputs,lhs,rhs] at read
      | some rs =>
        have eq : ls ++ rs = out := by simpa [callOutputs,lhs,rhs] using read
        subst out
        change (skipsSlot i l && skipsSlot i r) = true at safe
        obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp safe
        intro t used
        rcases List.mem_append.mp used with h | h
        · exact call_outputs_away i l ls lhs a t h
        · exact call_outputs_away i r rs rhs b t h
  | param | any | bool | int | unit | nominal | record => simp [callOutputs] at read
termination_by sizeOf s

private def bottomCallTargets {n : Nat} : List (Ty (Fin n) .producer) → Option (List (Ty (Fin n) .producer))
  | [] => some []
  | .arrow .never output :: rest => (bottomCallTargets rest).map (List.cons output)
  | _::_ => none

private theorem bottom_call_targets_written {n : Nat} (qs ts : List (Ty (Fin n) .producer))
    (read : bottomCallTargets qs = some ts) :
    ts.map (fun t => Ty.arrow .never t) = qs := by
  induction qs generalizing ts with
  | nil =>
    have eq : ts = [] := by simpa [bottomCallTargets,Eq.comm] using read
    subst ts
    rfl
  | cons q qs ih =>
    cases q <;> (try simp [bottomCallTargets] at read)
    rename_i d p
    cases d <;> simp [bottomCallTargets] at read
    obtain ⟨tail,more,rfl⟩ := read
    simp [ih tail more]

private theorem grid_scoped {n : Nat} {α β : Type} (i : Fin n) (write : α → β → Bound (Fin n))
    (xs : List α) (ys : List β)
    (safe : ∀ x ∈ xs, ∀ y ∈ ys, skipsBoundSlot i (write x y) = true) :
    ∀ r ∈ grid write xs ys, skipsBoundSlot i r = true := by
  intro r used
  obtain ⟨x,h,tail⟩ := List.mem_flatMap.mp used
  obtain ⟨y,j,rfl⟩ := List.mem_map.mp tail
  exact safe x h y j

private theorem project_base_scoped {n : Nat} (i : Fin n) (f : Frontier n)
    (scopedOk : f.scoped i) :
    ∀ r ∈ f.projectBase, skipsBoundSlot i r = true := by
  simp only [Frontier.projectBase,List.forall_mem_append]
  exact ⟨⟨⟨scopedOk.1,grid_scoped _ _ _ _
        (fun p hp q hq => Bool.and_eq_true_iff.mpr ⟨scopedOk.2.1 p hp,scopedOk.2.2.2.1 q hq⟩)⟩,
      grid_scoped _ _ _ _
        (fun p hp d hd => Bool.and_eq_true_iff.mpr ⟨scopedOk.2.1 p hp,scopedOk.2.2.2.2 d hd⟩)⟩,
      grid_scoped _ _ _ _
        (fun p hp d hd => Bool.and_eq_true_iff.mpr ⟨scopedOk.2.2.1 p hp,scopedOk.2.2.2.2 d hd⟩)⟩

private def returnedFrontier {n : Nat} (f : Frontier n)
    (bs qs : List (Ty (Fin n) .producer)) : Frontier n :=
  ⟨f.projectBase,[],bs,qs,[]⟩

private theorem returned_frontier_scoped {n : Nat} (i : Fin n) (f : Frontier n)
    (valid : f.scoped i) (bs qs : List (Ty (Fin n) .producer))
    (arg : callOutputs (joinedWritten f.b) = some bs) (out : bottomCallTargets f.q = some qs) :
    (returnedFrontier f bs qs).scoped i := by
  refine ⟨project_base_scoped i f valid,fun _ h => False.elim (List.not_mem_nil h),?_,?_,
    fun _ h => False.elim (List.not_mem_nil h)⟩
  · exact call_outputs_away i _ bs arg (joined_written_away i f.b valid.2.2.1)
  · intro t used
    have before : Ty.arrow .never t ∈ f.q :=
      (bottom_call_targets_written f.q qs out) ▸ List.mem_map_of_mem used
    have yes := valid.2.2.2.1 _ before
    change (true && skipsSlot i t) = true at yes
    exact (Bool.and_eq_true_iff.mp yes).2

private theorem returned_frontier_exact {n : Nat} (f : Frontier n)
    (bs qs : List (Ty (Fin n) .producer))
    (arg : callOutputs (joinedWritten f.b) = some bs) (out : bottomCallTargets f.q = some qs)
    (a : Assignment n) :
    (returnedFrontier f bs qs).exposed a ↔ f.exposed a := by
  rw [exposed_iff,exposed_iff]
  have keep : (returnedFrontier f bs qs).projectBase = f.projectBase := by
    simp [Frontier.projectBase,returnedFrontier,grid]
  rw [keep,← bottom_call_targets_written f.q qs out,forall_mapped]
  exact and_congr_right (fun _ => forall_congr' (fun t => forall_congr' (fun _ =>
    (list_call_bridge_exact a f.b bs arg (t.subst a)).symm)))

private def returnedRows {n : Nat} (i : Fin n) (f : Frontier n)
    (bs qs : List (Ty (Fin n) .producer)) : List (Bound (Fin n)) :=
  f.projectBase ++ bs.map (fun p => Bound.accepts p (.param i)) ++ qs.map (fun q => Bound.subtype (.param i) q)

private theorem returned_rows_hold {n : Nat} (i : Fin n) (f : Frontier n)
    (bs qs : List (Ty (Fin n) .producer)) (a : Assignment n) :
    (∀ r ∈ returnedRows i f bs qs, Apply.Holds a r) ↔ (returnedFrontier f bs qs).localValid i a := by
  simp only [returnedRows,List.forall_mem_append,Frontier.localValid,returnedFrontier,
    forall_mapped,Apply.Holds,Ty.subst,and_assoc,List.not_mem_nil,false_implies,implies_true,true_and,and_true]

/-- Transport the strongest full-cast accepting bridge through the entire
common call-output frontier. Multiple callers and requested return types
share one return boundary; arguments are bottom in these subtype rows. -/
def eliminateCallOutputPort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) := do
  let parts ← allCutPieces i rows
  let f := summarize parts
  if f.q.isEmpty then none
  else do
    let bs ← callOutputs (joinedWritten f.b)
    let qs ← bottomCallTargets f.q
    return returnedRows i f bs qs

theorem eliminate_call_output_port_exact {n : Nat} (i : Fin n)
    (rows result : List (Bound (Fin n))) (read : eliminateCallOutputPort i rows = some result) :
    RowsSatisfiable result ↔ RowsSatisfiable rows := by
  cases got : allCutPieces i rows with
  | none => simp [eliminateCallOutputPort,got] at read
  | some parts =>
    let f := summarize parts
    have scopedOk := summarize_scoped i parts (cut_pieces_exact i rows parts got).2
    simp only [eliminateCallOutputPort,got] at read
    change (if f.q.isEmpty = true then none else
      (callOutputs (joinedWritten f.b)).bind (fun bs =>
        (bottomCallTargets f.q).bind (fun qs => some (returnedRows i f bs qs)))) = some result at read
    by_cases noTargets : f.q.isEmpty = true
    · rw [ite_eq_left noTargets] at read
      contradiction
    · rw [ite_eq_right noTargets] at read
      cases bRead : callOutputs (joinedWritten f.b) with
      | none => simp [bRead] at read
      | some bs =>
        cases qRead : bottomCallTargets f.q with
        | none => simp [bRead,qRead] at read
        | some qs =>
          have equals : returnedRows i f bs qs = result := by simpa [bRead,qRead] using read
          subst result
          unfold RowsSatisfiable
          calc
            (∃ a : Assignment n, Intro.Compatible a ∧ ∀ row ∈ returnedRows i f bs qs, Apply.Holds a row) ↔
                ∃ a : Assignment n, Intro.Compatible a ∧ (returnedFrontier f bs qs).localValid i a :=
              exists_congr (fun a => and_congr_right (fun _ => returned_rows_hold i f bs qs a))
            _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ (returnedFrontier f bs qs).exposed a :=
              frontier_exact i _ (returned_frontier_scoped i f scopedOk bs qs bRead qRead)
            _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ f.exposed a :=
              exists_congr (fun a => and_congr_right (fun _ => returned_frontier_exact f bs qs bRead qRead a))
            _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ f.localValid i a :=
              (frontier_exact i f scopedOk).symm
            _ ↔ ∃ a : Assignment n, Intro.Compatible a ∧ ∀ row ∈ rows, Apply.Holds a row :=
              exists_congr (fun a => and_congr_right (fun _ => (cut_read_holds i rows parts got a).symm))

#print axioms eliminateCallOutputPort
#print axioms eliminate_call_output_port_exact

private def rebuildPort {n : Nat} (j : Fin n) (g : Frontier n) (a : Assignment n) : Assignment n :=
  fitSlot a j
    (.union (joinLower (g.a.map (fun t => t.subst a)))
      (signedCutBridge (g.b.map (fun t => t.subst a))))
    (signedCutDemand (g.b.map (fun t => t.subst a)))

private theorem rebuild_port_valid {n : Nat} (j : Fin n) (g : Frontier n) (a : Assignment n)
    (scope : g.scoped j) (compatible : Intro.Compatible a) (outside : g.exposed a) :
    Intro.Compatible (rebuildPort j g a) ∧ g.localValid j (rebuildPort j g a) := by
  let la := g.a.map (fun t => t.subst a)
  let lb := g.b.map (fun t => t.subst a)
  let p := Ty.union (joinLower la) (signedCutBridge lb)
  let d := signedCutDemand lb
  change Intro.Compatible (fitSlot a j p d) ∧ g.localValid j (fitSlot a j p d)
  obtain ⟨rest,edge⟩ := outside
  have inside : CutInterior la lb p d := (signed_cut_least la lb).1
  refine ⟨fit_slot_good _ _ _ _ compatible inside.1,?_,?_,?_,?_,?_⟩
  · intro row used
    exact (fit_slot_bound_away _ _ _ _ _ (scope.1 row used)).mpr (rest row used)
  · intro x used
    simpa [fitSlot,fit_slot_away a j p d x (scope.2.1 x used)] using
      (forall_mapped _ _ _).mp inside.2.1 x used
  · intro x used
    simpa [fitSlot,fit_slot_away a j p d x (scope.2.2.1 x used)] using
      (forall_mapped _ _ _).mp inside.2.2 x used
  · intro x used
    have h := edge.1 (x.subst a) (List.mem_map_of_mem used)
    have yes : Subtype p (x.subst a) :=
      (Order.union_is_join _ _ _).mpr ⟨(join_subtype_exact _ _).mpr h.1,h.2⟩
    simpa [fitSlot,fit_slot_away a j p d x (scope.2.2.2.1 x used)] using yes
  · intro x used
    have h := edge.2 (x.subst a) (List.mem_map_of_mem used)
    have yes : Accepts CastTable.empty p (x.subst a) := (Order.accepts_union_iff _ _ _ _).mpr
      ⟨(join_lower_exact _ _).mpr h.1,(signed_cut_bridge_accepts _ _).mpr h.2⟩
    simpa [fitSlot,fit_slot_away a j p d x (scope.2.2.2.2 x used)] using yes

private theorem rebuild_port_away {n : Nat} (j : Fin n) (g : Frontier n) (a : Assignment n)
    {v : Polarity} (t : Ty (Fin n) v) (safe : skipsSlot j t = true) :
    t.subst (rebuildPort j g a) = t.subst a :=
  fit_slot_away _ _ _ _ _ safe

private theorem local_exposes {n : Nat} (i : Fin n) (f : Frontier n) (a : Assignment n)
    (compatible : Intro.Compatible a) (localModel : f.localValid i a) : f.exposed a := by
  obtain ⟨rest,low,args,upper,needs⟩ := localModel
  exact ⟨rest,(signed_cut_exact _ _ _ _).mp
    ⟨a .producer i,a .demand i,⟨compatible i,(forall_mapped _ _ _).mpr low,
      (forall_mapped _ _ _).mpr args⟩,(forall_mapped _ _ _).mpr upper,(forall_mapped _ _ _).mpr needs⟩⟩

private def sharedFormal {n : Nat} :
    Ty (Fin n) .producer → Option (Fin n)
  | .arrow (.param j) _ => some j
  | _ => none

private def sharedCallTargets {n : Nat} (j : Fin n) :
    (qs : List (Ty (Fin n) .producer)) →
      Option {xs : List (Ty (Fin n) .producer) // xs.map (Ty.arrow (.param j)) = qs}
  | [] => some ⟨[],rfl⟩
  | .arrow (.param k) out :: rest =>
    if h : k = j then do
      let tail ← sharedCallTargets j rest
      return ⟨out :: tail.val,by rw [List.map_cons,tail.property,h]⟩
    else none
  | _::_ => none

private def oneCallFrontier {n : Nat} (g : Frontier n) (decomposed : List (Bound (Fin n)))
    (d : Ty (Fin n) .demand) (bs qs : List (Ty (Fin n) .producer)) : Frontier n :=
  ⟨decomposed ++ g.b.map (fun b => .accepts b d),[],bs,qs,[]⟩

private def Frontier.scopesBool {n : Nat} (i : Fin n) (f : Frontier n) : Bool :=
  f.rest.all (skipsBoundSlot i) && f.a.all (skipsSlot i) && f.b.all (skipsSlot i) &&
    f.q.all (skipsSlot i) && f.d.all (skipsSlot i)

private theorem scope_from_bool {n : Nat} (i : Fin n) (f : Frontier n) :
    f.scopesBool i = true → f.scoped i := by
  simp [Frontier.scopesBool,Frontier.scoped,Bool.and_eq_true,List.all_eq_true,and_assoc]

private def Frontier.rowsAt {n : Nat} (i : Fin n) (t : Frontier n) : List (Bound (Fin n)) :=
  t.rest ++ t.a.map (fun p => .subtype p (.param i)) ++
    t.b.map (fun p => .accepts p (.param i)) ++ t.q.map (fun q => .subtype (.param i) q) ++
      t.d.map (fun d => .accepts (.param i) d)

private theorem frontier_rowsAt {n : Nat} (i : Fin n) (t : Frontier n) (a : Assignment n) :
    (∀ r ∈ t.rowsAt i, Apply.Holds a r) ↔ t.localValid i a := by
  simp only [Frontier.rowsAt,List.forall_mem_append,forall_mapped,Frontier.localValid,
    Apply.Holds,Ty.subst,and_assoc]

private theorem one_call_frontier_exposed {n : Nat} (g : Frontier n)
    (decomposed : List (Bound (Fin n))) (written : g.project = some decomposed)
    (d : Ty (Fin n) .demand) (bs qs : List (Ty (Fin n) .producer)) (a : Assignment n) :
    (oneCallFrontier g decomposed d bs qs).exposed a ↔
      g.exposed a ∧ (∀ p ∈ g.b, Accepts CastTable.empty (p.subst a) (d.subst a)) ∧
        ∀ t ∈ qs, Subtype (signedCutBridge (bs.map (fun x => x.subst a))) (t.subst a) := by
  rw [exposed_iff]
  have eq : (oneCallFrontier g decomposed d bs qs).projectBase =
      decomposed ++ g.b.map (fun b => .accepts b d) := by
    simp [Frontier.projectBase,oneCallFrontier,grid]
  rw [eq,List.forall_mem_append,forall_mapped,project_holds _ _ written]
  simp only [Apply.Holds,oneCallFrontier,and_assoc]

/-- A paired full-cast cut keeps exactly the empty-cast use of the
formal suppliers and the full-cast subtype on the caller's returns.
Both ports can have arbitrary finite collections of supplies. -/
private theorem one_call_frontier_exact {n : Nat} (j : Fin n) (f g : Frontier n)
    (pieces : List (Piece n)) (read : allCutPieces j f.projectBase = some pieces)
    (gsame : summarize pieces = g)
    (decomposed : List (Bound (Fin n))) (written : g.project = some decomposed)
    (d : Ty (Fin n) .demand) (bs qs : List (Ty (Fin n) .producer))
    (formals : callFormals (joinedWritten f.b) = some d)
    (outputs : callOutputs (joinedWritten f.b) = some bs)
    (shape : qs.map (Ty.arrow (.param j)) = f.q)
    (nonempty : qs ≠ [])
    (safeD : skipsSlot j d = true) (safeB : ∀ x ∈ bs, skipsSlot j x = true)
    (safeQ : ∀ x ∈ qs, skipsSlot j x = true) :
    (∃ z, Intro.Compatible z ∧ (oneCallFrontier g decomposed d bs qs).exposed z) ↔
      ∃ z, Intro.Compatible z ∧ f.exposed z := by
  subst g
  let g := summarize pieces
  have gScope : g.scoped j := summarize_scoped _ _ (cut_pieces_exact _ _ _ read).2
  have gBase (a : Assignment n) :
      (∀ b ∈ f.projectBase, Apply.Holds a b) ↔ g.localValid j a := cut_read_holds _ _ _ read a
  obtain ⟨one,used⟩ : ∃ r, r ∈ qs := by
    cases qs with
    | nil => contradiction
    | cons r rs => exact ⟨r,List.mem_cons_self⟩
  constructor
  · rintro ⟨a,coherent,finish⟩
    obtain ⟨outside,inputs,returns⟩ := (one_call_frontier_exposed _ _ written _ _ _ _).mp finish
    let fit := rebuildPort j g a
    have valid := rebuild_port_valid j g a gScope coherent outside
    refine ⟨fit,valid.1,(exposed_iff f fit).mpr ⟨(gBase fit).mpr valid.2,?_⟩⟩
    rw [← shape,forall_mapped]
    intro out seen
    have fixedInputs : g.b.map (fun x => x.subst fit) = g.b.map (fun x => x.subst a) :=
      List.map_congr_left (fun x yes => rebuild_port_away _ _ _ _ (gScope.2.2.1 x yes))
    have fixedOutputs : bs.map (fun x => x.subst fit) = bs.map (fun x => x.subst a) :=
      List.map_congr_left (fun x yes => rebuild_port_away _ _ _ _ (safeB x yes))
    have arg : Accepts CastTable.empty (joinLower (g.b.map (fun x => x.subst fit))) (d.subst fit) := by
      rw [fixedInputs,rebuild_port_away j g a d safeD,join_lower_exact,forall_mapped]
      exact inputs
    have ret : Subtype (signedCutBridge (bs.map (fun x => x.subst fit))) (out.subst fit) := by
      rw [fixedOutputs,rebuild_port_away j g a out (safeQ out seen)]
      exact returns out seen
    have bridge := (list_call_argument_exact fit f.b bs d outputs formals
      (joinLower (g.b.map (fun x => x.subst fit))) (out.subst fit)).mpr ⟨arg,ret⟩
    change Subtype (signedCutBridge (f.b.map (fun x => x.subst fit)))
      (.arrow (fit .demand j) (out.subst fit))
    have yes : fit .demand j = canonicalGreat (joinLower (g.b.map (fun x => x.subst fit))) := by
      rw [fixedInputs]
      simp [fit,rebuildPort,fitSlot,signedCutDemand]
    rw [yes]
    exact bridge
  · rintro ⟨a,coherent,finish⟩
    obtain ⟨keep,calls⟩ := (exposed_iff f a).mp finish
    have inner := (gBase a).mp keep
    have all (target : Ty (Fin n) .producer) (needed : target ∈ qs) :
        Accepts CastTable.empty (joinLower (g.b.map (fun x => x.subst a))) (d.subst a) ∧
          Subtype (signedCutBridge (bs.map (fun x => x.subst a))) (target.subst a) := by
      have call : Subtype (signedCutBridge (f.b.map (fun x => x.subst a)))
          (.arrow (a .demand j) (target.subst a)) :=
        calls (Ty.arrow (.param j) target) (shape ▸ List.mem_map_of_mem needed)
      let u := joinLower (g.b.map (fun x => x.subst a))
      have picked : Accepts CastTable.empty u (a .demand j) :=
        (join_lower_exact _ _).mpr ((forall_mapped _ _ _).mpr inner.2.2.1)
      have relax : Subtype (.arrow (a .demand j) (target.subst a)) (.arrow (canonicalGreat u) (target.subst a)) :=
        FunctionOrder.arrow_domain _ ((canonical_greatest u).2 _ picked CastTable.empty)
      exact (list_call_argument_exact a f.b bs d outputs formals u (target.subst a)).mp
        (Order.subtype_trans call relax)
    refine ⟨a,coherent,(one_call_frontier_exposed _ _ written _ _ _ _).mpr
      ⟨local_exposes _ _ _ coherent inner,?_,fun t ht => (all t ht).2⟩⟩
    exact (forall_mapped _ _ _).mp ((join_lower_exact _ _).mp (all one used).1)

private def certifiedSharedCallCut {n : Nat} (i : Fin n) (old : List (Bound (Fin n))) :
    Option {out : Fin n × List (Bound (Fin n)) // RowsSatisfiable out.2 ↔ RowsSatisfiable old} := do
  let original ← (allCutPieces i old).attach
  let f := summarize original.val
  let first ← f.q.head?
  let j ← sharedFormal first
  let returns ← sharedCallTargets j f.q
  if nonempty : returns.val ≠ [] ∧ j ≠ i then
    let args ← (allCutPieces j f.projectBase).attach
    let g := summarize args.val
    let base ← g.project.attach
    let d ← (callFormals (joinedWritten f.b)).attach
    let bs ← (callOutputs (joinedWritten f.b)).attach
    let t := oneCallFrontier g base.val d.val bs.val returns.val
    if safe : t.scopesBool i = true ∧ skipsSlot j d.val = true ∧
        bs.val.all (skipsSlot j) = true ∧ returns.val.all (skipsSlot j) = true then
      return ⟨(j,t.rowsAt i),by
        have scope := summarize_scoped i original.val (cut_pieces_exact i old original.val original.property).2
        unfold RowsSatisfiable
        calc
          (∃ a : Assignment n, Intro.Compatible a ∧ ∀ r ∈ t.rowsAt i, Apply.Holds a r) ↔
              ∃ a, Intro.Compatible a ∧ t.localValid i a :=
            exists_congr (fun a => and_congr_right (fun _ => frontier_rowsAt _ _ _))
          _ ↔ ∃ a, Intro.Compatible a ∧ t.exposed a :=
            frontier_exact _ _ (scope_from_bool _ _ safe.1)
          _ ↔ ∃ a, Intro.Compatible a ∧ f.exposed a :=
            one_call_frontier_exact _ _ _ args.val args.property rfl _ base.property _ _ _
              d.property bs.property returns.property nonempty.1 safe.2.1
              (List.all_eq_true.mp safe.2.2.1) (List.all_eq_true.mp safe.2.2.2)
          _ ↔ ∃ a, Intro.Compatible a ∧ f.localValid i a :=
            (frontier_exact _ _ scope).symm
          _ ↔ ∃ a, Intro.Compatible a ∧ ∀ r ∈ old, Apply.Holds a r :=
            exists_congr (fun a => and_congr_right (fun _ => (cut_read_holds _ _ _ original.property a).symm))⟩
    else none
  else none

/-- Eliminate the shared argument of a finite frontier of full-cast
calls, then relay all return constraints through the same signed graph.
An unrelated occurrence of either port is not erased. -/
def eliminateSharedCallPort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  (certifiedSharedCallCut i rows).map (fun p => p.val.2)

theorem eliminate_shared_call_port_exact {n : Nat} (i : Fin n)
    (old out : List (Bound (Fin n))) (read : eliminateSharedCallPort i old = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable old := by
  cases got : certifiedSharedCallCut i old with
  | none => simp [eliminateSharedCallPort,got] at read
  | some proof =>
    have eq : proof.val.2 = out := by simpa [eliminateSharedCallPort,got] using read
    exact eq ▸ proof.property

#print axioms eliminateSharedCallPort
#print axioms eliminate_shared_call_port_exact


private def antitoneBound {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .subtype p q => keepsDemand i p && keepsProducer i q
  | .accepts p d => keepsDemand i p && keepsDemand i d

private theorem fit_slot_restore {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand) :
    fitSlot (fitSlot a i p d) i (a .producer i) (a .demand i) = a := by
  funext v j
  by_cases same : j=i
  · subst j
    cases v <;> simp [fitSlot]
  · simp [fitSlot,same]

private theorem retreat_antitone_bound {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) (d : Demand)
    (pos : DemandContainment.Includes p (a .producer i)) (neg : DemandContainment.Includes d (a .demand i))
    (row : Bound (Fin n)) (admitted : antitoneBound i row = true) (prior : Apply.Holds a row) :
    Apply.Holds (fitSlot a i p d) row := by
  let next := fitSlot a i p d
  have ownP : DemandContainment.Includes (next .producer i) (a .producer i) := by simpa [next,fitSlot] using pos
  have ownD : DemandContainment.Includes (next .demand i) (a .demand i) := by simpa [next,fitSlot] using neg
  have back : fitSlot next i (a .producer i) (a .demand i) = a := fit_slot_restore _ _ _ _
  cases row with
  | subtype q t =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp admitted
    have grows := only_demand_pressure next i (a .producer i) (a .demand i) ownD q l
    have less := only_producer_pressure next i (a .producer i) (a .demand i) ownP t r
    rw [back] at grows less
    intro c demand right k obs test
    exact grows c k obs (prior c demand (fun j u h => less c j u (right j u h)) k obs test)
  | accepts q t =>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp admitted
    have grows := only_demand_pressure next i (a .producer i) (a .demand i) ownD q l
    have less := only_demand_pressure next i (a .producer i) (a .demand i) ownD t r
    rw [back] at grows less
    intro k obs test
    exact grows CastTable.empty k obs (prior k obs (less CastTable.empty k obs test))

/-- Demands on a local slot do not restrict its least-observing choice when
all its other occurrences are antitone. A source may itself mention the
slot: it still accepts top. No source syntactic form is recognized. -/
def eliminateUnpressuredPort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  let rest := demandRemainder i rows
  if rows.any (fun r => !skipsBoundSlot i r) && rest.all (antitoneBound i) then
    some (rest.map (fixedBound i .any .any))
  else none

private theorem unpressured_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (safe : ∀ row ∈ demandRemainder i rows, antitoneBound i row = true) :
    RowsSatisfiable ((demandRemainder i rows).map (fixedBound i .any .any)) ↔ RowsSatisfiable rows := by
  constructor
  · rintro ⟨a,compatible,valid⟩
    let next := fitSlot a i .any .any
    have both : ObsCoherent .any .any :=
      fun c k q h => (AnnotationViews.holds_eq c k .any q).mpr h
    refine ⟨next,fit_slot_good _ _ _ _ compatible both,?_⟩
    intro row mem
    cases demand : directDemandInput i row with
    | none =>
      have still : row ∈ demandRemainder i rows := List.mem_filter.mpr ⟨mem,by simp [demand]⟩
      exact (fixed_bound_holds _ _ _ _ _).mp (valid _ (List.mem_map_of_mem still))
    | some src =>
      rw [direct_input_exact demand]
      change Accepts CastTable.empty (src.subst next) (next .demand i)
      simpa [next,fitSlot] using (FunctionOrder.acceptsAny CastTable.empty (src.subst next))
  · rintro ⟨a,compatible,valid⟩
    refine ⟨a,compatible,?_⟩
    intro row used
    obtain ⟨r,rest,rfl⟩ := List.mem_map.mp used
    exact (fixed_bound_holds _ _ _ _ _).mpr (retreat_antitone_bound _ _ _ _
      (any_included _) (any_included _) _ (safe r rest) (valid _ (List.mem_filter.mp rest).1))

theorem eliminate_unpressured_port_exact {n : Nat} (i : Fin n) (old out : List (Bound (Fin n)))
    (seen : eliminateUnpressuredPort i old = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable old := by
  unfold eliminateUnpressuredPort at seen
  dsimp only at seen
  split at seen
  · rename_i allowed
    cases seen
    exact unpressured_exact _ _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp allowed).2)
  · contradiction

#print axioms eliminateUnpressuredPort
#print axioms eliminate_unpressured_port_exact


/-- Read a ground outgoing observation without weakening full-cast subtype:
the latter needs a rigid upper bound before reading it as acceptance. -/
private def closedPressure {n : Nat} (i : Fin n) (r : Bound (Fin n)) :
    Option {d : Demand // ∀ a : Assignment n,
      Apply.Holds a r ↔ Accepts CastTable.empty (a .producer i) d} :=
  match r with
  | .accepts (.param j) d =>
    if same : j=i then do
      let closed ← (CloseWrittenType.close d).attach
      return ⟨closed.val,by
        intro a
        change Accepts CastTable.empty (a .producer j) (d.subst a) ↔ _
        rw [same,CloseWrittenType.closed_subst d closed.val closed.property a]⟩
    else none
  | .subtype (.param j) p =>
    if same : j=i then do
      let closed ← (CloseWrittenType.close p).attach
      let rigid ← (BoundlessLet.read closed.val).attach
      return ⟨rigid.val.toTy .demand,by
        intro a
        change Subtype (a .producer j) (p.subst a) ↔ _
        have fixed : p.subst a = rigid.val.toTy .producer :=
          (CloseWrittenType.closed_subst p closed.val closed.property a).trans
            (BoundlessLet.reads_exact _ _ rigid.property).symm
        rw [same,fixed]
        exact subtype_to_rigid_iff _ _⟩
    else none
  | _ => none

private def closedPressures {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) : List Demand :=
  rows.filterMap fun row => (closedPressure i row).map _root_.Subtype.val

private theorem member_pressure {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (d : Demand) :
    d ∈ closedPressures i rows ↔ ∃ row ∈ rows, ∃ p, closedPressure i row = some p ∧ p.val = d := by
  unfold closedPressures
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨row,used,h⟩
    cases read : closedPressure i row with
    | none => simp [read] at h
    | some p => exact ⟨row,used,p,read,by simpa [read] using h⟩
  · rintro ⟨row,used,p,h,eq⟩
    exact ⟨row,used,by simp [h,eq]⟩

private theorem pressures_forced {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) (a : Assignment n)
    (valid : ∀ row ∈ rows, Apply.Holds a row) :
    Accepts CastTable.empty (a .producer i) (together (closedPressures i rows)) := by
  apply together_accepts
  intro d used
  obtain ⟨r,available,p,_,rfl⟩ := (member_pressure i rows d).mp used
  exact (p.property a).mp (valid r available)

private theorem accepts_each_pressure (p : MonoTy) (ds : List Demand)
    (h : Accepts CastTable.empty p (together ds)) :
    ∀ d ∈ ds, Accepts CastTable.empty p d :=
  fun _d used k q obs => h k q (together_observes used obs)

/-- A return-relay row is not selected from source program shape. It is a
cyclic edge in the normalized constraint language, with the domain
dependency checked by the signed variance analysis. -/
private def recursiveFormal {n : Nat} (i : Fin n) (row : Bound (Fin n)) :
    Option {t : Ty (Fin n) .demand //
      row = .accepts (.arrow t (.param i)) (.param i) ∧ keepsDemand i t = true} :=
  match row with
  | .accepts (.arrow d (.param j)) (.param k) =>
    if same : j=i ∧ k=i ∧ keepsDemand i d = true then
      some ⟨d,by rw [same.1,same.2.1]; exact ⟨rfl,same.2.2⟩⟩
    else none
  | _ => none

private def remainingPressures {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filter fun row => (closedPressure i row).isNone

private theorem fit_at_override {n : Nat} (a : Assignment n) (i : Fin n)
    (p p' : MonoTy) (d d' : Demand) :
    fitSlot (fitSlot a i p d) i p' d' = fitSlot a i p' d' := by
  funext v j
  by_cases h : j=i
  · subst j
    simp [fitSlot]
  · simp [fitSlot,h]

private theorem fit_at_identity {n : Nat} (a : Assignment n) (i : Fin n) :
    fitSlot a i (a .producer i) (a .demand i) = a := by
  funext v j
  by_cases h : j=i
  · subst j
    cases v <;> simp [fitSlot]
  · simp [fitSlot,h]

private theorem fixed_formal_monotone {n : Nat} (a : Assignment n) (i : Fin n)
    (t : Ty (Fin n) .demand) (guard : keepsDemand i t = true)
    (p1 p2 : MonoTy) (d1 d2 : Demand) (_ : DemandContainment.Includes p1 p2)
    (less : DemandContainment.Includes d1 d2) :
    DemandContainment.Includes (t.subst (fitSlot a i p1 d1)) (t.subst (fitSlot a i p2 d2)) := by
  let low := fitSlot a i p1 d1
  have exactLow : DemandContainment.Includes (low .demand i) d2 := by simpa [low,fitSlot] using less
  have move := only_demand_pressure low i p2 d2 exactLow t guard
  unfold OrderedView at move
  rwa [fit_at_override] at move

private theorem cyclic_offer_valid {n : Nat} (a : Assignment n) (i : Fin n) (t : Ty (Fin n) .demand)
    (p : MonoTy) (d : Demand) :
    Apply.Holds (fitSlot a i p d) (.accepts (.arrow t (.param i)) (.param i)) ↔
      Accepts CastTable.empty (.arrow (t.subst (fitSlot a i p d)) p) d := by
  let u := fitSlot a i p d
  have pAt : u .producer i = p := by simp [u,fitSlot]
  have dAt : u .demand i = d := by simp [u,fitSlot]
  change Accepts CastTable.empty (.arrow (t.subst u) (u .producer i)) (u .demand i) ↔ _
  rw [pAt,dAt]

private theorem recursive_pressure_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (cycle : ∃ row ∈ rows, (recursiveFormal i row).isSome = true)
    (safe : ∀ row ∈ remainingPressures i rows, (recursiveFormal i row).isSome = true ∨ antitoneBound i row = true) :
    let ds := closedPressures i rows
    let pressure := returnPressureClosure (together ds)
    RowsSatisfiable ((remainingPressures i rows).map (fixedBound i (canonicalLeast pressure) (mirrorLeast pressure))) ↔
      RowsSatisfiable rows := by
  dsimp only
  let original := together (closedPressures i rows)
  let pressure := returnPressureClosure original
  let p := canonicalLeast pressure
  let d := mirrorLeast pressure
  have smallest := canonical_least pressure
  constructor
  · rintro ⟨a,compatible,valid⟩
    let next := fitSlot a i p d
    have own : ObsCoherent d p := fun c k q => (least_has_exact_mirror _ _ _ _).mp
    refine ⟨next,fit_slot_good _ _ _ _ compatible own,?_⟩
    intro row used
    cases target : closedPressure i row with
    | none =>
      have still : row ∈ remainingPressures i rows := List.mem_filter.mpr ⟨used,by simp [target]⟩
      exact (fixed_bound_holds _ _ _ _ _).mp (valid _ (List.mem_map_of_mem still))
    | some q =>
      have collected : q.val ∈ closedPressures i rows :=
        (member_pressure _ _ _).mpr ⟨row,used,q,target,rfl⟩
      have fits := accepts_each_pressure p _ (closure_keeps_need _ _ smallest.1) _ collected
      exact (q.property next).mpr (by simpa [next,fitSlot] using fits)
  · rintro ⟨a,compatible,valid⟩
    have input := pressures_forced i rows a valid
    obtain ⟨row,present,selected⟩ := cycle
    obtain ⟨w,known⟩ : ∃ w, recursiveFormal i row = some w := by
      cases h : recursiveFormal i row with
      | none => simp [h] at selected
      | some p => exact ⟨p,rfl⟩
    have edge : Accepts CastTable.empty (.arrow (w.val.subst a) (a .producer i)) (a .demand i) := by
      have prev := valid row present
      rw [w.property.1] at prev
      exact prev
    have relay (r : Demand) (accepts : Accepts CastTable.empty (a .producer i) r) :
        Accepts CastTable.empty (.arrow (w.val.subst a) (a .producer i)) r :=
      fun k q seen => edge k q (compatible i CastTable.empty k q (accepts k q seen))
    have full : Accepts CastTable.empty (a .producer i) pressure :=
      shared_output_closes original _ _ relay input
    have lessP : DemandContainment.Includes p (a .producer i) := smallest.2 _ full
    have lessD : DemandContainment.Includes d (a .demand i) :=
      fun c k q seen => compatible i c k q (lessP c k q ((least_has_exact_mirror _ _ _ _).mpr seen))
    refine ⟨a,compatible,?_⟩
    intro out seen
    obtain ⟨r,stays,rfl⟩ := List.mem_map.mp seen
    have old := valid r (List.mem_filter.mp stays).1
    apply (fixed_bound_holds _ _ _ _ _).mpr
    cases recursive : recursiveFormal i r with
    | none =>
      have guard : antitoneBound i r = true := (safe r stays).resolve_left (by simp [recursive])
      exact retreat_antitone_bound _ _ _ _ lessP lessD _ guard old
    | some form =>
      rw [form.property.1] at old ⊢
      apply (cyclic_offer_valid _ _ _ _ _).mpr
      let F (x : MonoTy) (y : Demand) := form.val.subst (fitSlot a i x y)
      have mono := fixed_formal_monotone a i form.val form.property.2
      apply (recursive_callable_closed_minimum original F mono).mp
      refine ⟨a .producer i,a .demand i,compatible i,input,?_⟩
      change Accepts CastTable.empty (.arrow (form.val.subst a) (a .producer i)) (a .demand i) at old
      simpa only [F,fit_at_identity] using old

/-- Saturate every closed output requirement along a cyclic return and
substitute its least paired inhabitant. The remaining rows go through the
same finite solver, not a candidate check for a source fixture. -/
def eliminateRecursivePort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  let rest := remainingPressures i rows
  if rows.any (fun row => (recursiveFormal i row).isSome) &&
      rest.all (fun row => (recursiveFormal i row).isSome || antitoneBound i row) then
    let pressure := returnPressureClosure (together (closedPressures i rows))
    some (rest.map (fixedBound i (canonicalLeast pressure) (mirrorLeast pressure)))
  else none

theorem eliminate_recursive_port_exact {n : Nat} (i : Fin n) (old out : List (Bound (Fin n)))
    (known : eliminateRecursivePort i old = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable old := by
  unfold eliminateRecursivePort at known
  dsimp only at known
  split at known
  · rename_i h
    cases known
    obtain ⟨seen,safe⟩ := Bool.and_eq_true_iff.mp h
    exact recursive_pressure_exact _ _ (List.any_eq_true.mp seen)
      (fun r used => Bool.or_eq_true_iff.mp (List.all_eq_true.mp safe r used))
  · contradiction

#print axioms eliminateRecursivePort
#print axioms eliminate_recursive_port_exact


private def isIdentityRelay {n : Nat} (i : Fin n) (r : Bound (Fin n)) : Bool :=
  (recursiveFormal i r).any (fun p =>
    match slotName p.val with
    | some j => Nat.beq j.val i.val
    | none => false)

private theorem identity_relay_written {n : Nat} (i : Fin n) (r : Bound (Fin n))
    (hit : isIdentityRelay i r = true) :
    r = .accepts (.arrow (.param i) (.param i)) (.param i) := by
  cases read : recursiveFormal i r with
  | none => simp [isIdentityRelay,read] at hit
  | some q =>
    have same : slotName q.val = some i := by
      cases named : slotName q.val with
      | none => simp [isIdentityRelay,read,named] at hit
      | some j =>
        have equal : j.val = i.val := by simpa [isIdentityRelay,read,named] using hit
        rw [Fin.ext equal]
    rw [q.property.1,slot_name_exact same]
    rfl

private def otherRelayRows {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :=
  rows.filter (fun r => !isIdentityRelay i r)

private def combineDemands {n : Nat} : List (Ty (Fin n) .demand) → Ty (Fin n) .demand
  | [] => .any
  | d::ds => .inter d (combineDemands ds)

private theorem combine_demands_scoped {n : Nat} (i : Fin n) (ds : List (Ty (Fin n) .demand))
    (safe : ∀ d ∈ ds, skipsSlot i d = true) : skipsSlot i (combineDemands ds) = true := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    change (skipsSlot i d && skipsSlot i (combineDemands ds)) = true
    exact Bool.and_eq_true_iff.mpr ⟨safe _ List.mem_cons_self,
      ih (fun q used => safe q (List.mem_cons_of_mem _ used))⟩

private theorem combined_demands_exact {n : Nat} (a : Assignment n)
    (ds : List (Ty (Fin n) .demand)) (p : MonoTy) :
    Accepts CastTable.empty p ((combineDemands ds).subst a) ↔
      ∀ d ∈ ds, Accepts CastTable.empty p (d.subst a) := by
  induction ds with
  | nil => simp [combineDemands,Ty.subst,FunctionOrder.acceptsAny]
  | cons d ds ih =>
    change Accepts CastTable.empty p (.inter (d.subst a) ((combineDemands ds).subst a)) ↔ _
    rw [Order.accepts_inter_iff,ih,List.forall_mem_cons]

private def rigidOutputGuard {n : Nat} : GuardedStep n → Bool
  | .field _ | .call .bottom | .call (.fixed _) => true
  | _ => false

private theorem output_guard_paired {n : Nat} (a : Assignment n) (f : OutputFormal n)
    (rigid : rigidOutputGuard (.call f) = true) (c : CastTable) (k : Nat) (q : Probe) :
    Probe.holdsAt c k (f.value a .producer) q ↔ Probe.holdsAt c k (f.value a .demand) q := by
  cases f with
  | bottom => cases k <;> cases q <;> rfl
  | fixed t => exact t.paired c k q
  | _ => contradiction

/-- The existing output context has only covariant leaves. In particular,
the input of an ancestor arrow is held fixed. -/
private theorem guarded_tail_includes {n : Nat} (a : Assignment n) (p : Polarity)
    (path : List (GuardedStep n)) {small large : Ty Empty p}
    (less : DemandContainment.Includes small large) :
    DemandContainment.Includes (buildGuarded a p path small) (buildGuarded a p path large) := by
  induction path with
  | nil => exact less
  | cons head rest ih =>
    intro c n q yes
    cases head with
    | field l =>
      cases q with
      | field label obs =>
        simp only [buildGuarded,CastExtension.holds_field,CastExtension.fieldAt] at yes ⊢
        by_cases key : l = label
        · simp [key] at yes ⊢
          exact ih c n obs yes
        · simp [key] at yes
      | _ => cases n <;> exact yes
    | call f =>
      cases q with
      | call arg obs =>
        cases n with
        | zero => exact ⟨yes.1,ih c 0 obs yes.2⟩
        | succ k => exact ⟨yes.1,ih c (k+1) obs yes.2⟩
      | _ => cases n <;> exact yes

private theorem rigid_guarded_pair {n : Nat} (a : Assignment n)
    (path : List (GuardedStep n)) (safe : path.all rigidOutputGuard = true)
    {p : MonoTy} {d : Demand}
    (paired : ∀ c k q, Probe.holdsAt c k p q ↔ Probe.holdsAt c k d q) :
    ∀ c k q, Probe.holdsAt c k (buildGuarded a .producer path p) q ↔
      Probe.holdsAt c k (buildGuarded a .demand path d) q := by
  induction path with
  | nil => exact paired
  | cons head rest ih =>
    obtain ⟨allowed,tailSafe⟩ := Bool.and_eq_true_iff.mp safe
    have tail := ih tailSafe
    intro c k q
    cases head with
    | field key =>
      cases q with
      | field l test =>
        simp only [buildGuarded,CastExtension.holds_field,CastExtension.fieldAt]
        by_cases eq : key = l <;> simp [eq,tail]
      | _ => cases k <;> rfl
    | call f =>
      cases q with
      | call arg test =>
        cases k with
        | zero => exact and_congr Iff.rfl (tail c 0 test)
        | succ k =>
          apply and_congr _ (tail c (k+1) test)
          constructor
          · intro next test h
            exact next test ((output_guard_paired a f allowed _ _ _).mp h)
          · intro next test h
            exact next test ((output_guard_paired a f allowed _ _ _).mpr h)
      | _ => cases k <;> rfl

private theorem guarded_mirror_accepts {n : Nat} (a : Assignment n) (p : MonoTy)
    (path : List (GuardedStep n)) (d : Demand) :
    Accepts CastTable.empty p (buildGuarded a .demand path (mirrorLeast d)) ↔
      Accepts CastTable.empty p (buildGuarded a .demand path d) := by
  rw [guarded_accepts_exact,guarded_accepts_exact]
  simp only [accepts_least_mirror]

private theorem guarded_canonical_subtype {n : Nat} (a : Assignment n) (p : MonoTy)
    (path : List (GuardedStep n)) (safe : path.all rigidOutputGuard = true) (d : Demand) :
    Subtype p (buildGuarded a .producer path (canonicalLeast d)) ↔
      Accepts CastTable.empty p (buildGuarded a .demand path d) := by
  have pair := rigid_guarded_pair a path safe (least_has_exact_mirror d)
  rw [← guarded_mirror_accepts]
  constructor
  · intro sub
    exact sub CastTable.empty _ (fun k q seen => (pair CastTable.empty k q).mpr seen)
  · exact paired_accepts_implies_subtype _ _ _ pair

#print axioms guarded_canonical_subtype

private theorem guarded_tail_scope {n : Nat} (i : Fin n) (p : Polarity)
    (path : List (GuardedStep n)) (d : Ty (Fin n) p)
    (guard : skipsSlot i (writeGuarded p path .any) = true)
    (leaf : skipsSlot i d = true) : skipsSlot i (writeGuarded p path d) = true := by
  induction path with
  | nil => exact leaf
  | cons head rest ih =>
    cases head with
    | field l =>
      have child : skipsSlot i (writeGuarded p rest .any) = true := by
        simpa [writeGuarded,skipsSlot,withoutViews,withoutRowViews] using guard
      simpa [writeGuarded,skipsSlot,withoutViews,withoutRowViews] using ih child
    | call f =>
      change (skipsSlot i _ && skipsSlot i (writeGuarded p rest .any)) = true at guard
      exact Bool.and_eq_true_iff.mpr ⟨(Bool.and_eq_true_iff.mp guard).1,ih (Bool.and_eq_true_iff.mp guard).2⟩

private def guardedTailHolds {n : Nat} (i : Fin n) (a : Assignment n) (mode : Bool)
    (src : Ty (Fin n) .producer) (path : List (GuardedStep n)) : Prop :=
  if mode then Accepts CastTable.empty (src.subst a) (buildGuarded a .demand path (a .demand i))
  else Subtype (src.subst a) (buildGuarded a .producer path (a .producer i))

private inductive OutputTailPiece {n : Nat} (i : Fin n) (b : Bound (Fin n)) where
  | untouched (away : skipsBoundSlot i b = true)
  | pressure (d : Ty (Fin n) .demand) (away : skipsSlot i d = true)
      (row : b = .accepts (.param i) d)
  | incoming (src : Ty (Fin n) .producer) (path : List (GuardedStep n)) (mode : Bool)
      (sourceAway : skipsSlot i src = true)
      (guardAway : skipsSlot i (writeGuarded .demand path .any) = true)
      (guardRigid : mode = false → path.all rigidOutputGuard = true)
      (meaning : ∀ a, Apply.Holds a b ↔ guardedTailHolds i a mode src path)

private inductive OutputTailPlan {n : Nat} (i : Fin n) : List (Bound (Fin n)) → Type where
  | nil : OutputTailPlan i []
  | cons {b bs} : OutputTailPiece i b → OutputTailPlan i bs → OutputTailPlan i (b::bs)

private def OutputTailPlan.needs {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))} :
    OutputTailPlan i rows → List (Ty (Fin n) .demand)
  | .nil => []
  | .cons (.pressure d _ _) tail => d :: tail.needs
  | .cons _ tail => tail.needs

private def OutputTailPlan.hasIncoming {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))} :
    OutputTailPlan i rows → Bool
  | .nil => false
  | .cons (.incoming ..) _ => true
  | .cons _ tail => tail.hasIncoming

private def OutputTailPlan.project {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))} :
    OutputTailPlan i rows → Ty (Fin n) .demand → List (Bound (Fin n))
  | .nil,_ => []
  | .cons (.pressure ..) tail,req => tail.project req
  | .cons (b := b) (.untouched _) tail,req => b :: tail.project req
  | .cons (.incoming src path ..) tail,req =>
    .accepts src (writeGuarded .demand path req) :: tail.project req

private theorem output_tail_needs_away {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) : ∀ d ∈ plan.needs, skipsSlot i d = true := by
  induction plan with
  | nil => simp [OutputTailPlan.needs]
  | cons part tail ih =>
    cases part with
    | pressure d clean _ =>
      intro target mem
      change target ∈ d :: tail.needs at mem
      rcases List.mem_cons.mp mem with rfl | there
      · exact clean
      · exact ih _ there
    | _ => exact ih

private theorem output_tail_needs_hold {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (a : Assignment n)
    (valid : ∀ r ∈ rows, Apply.Holds a r) :
    ∀ d ∈ plan.needs, Accepts CastTable.empty (a .producer i) (d.subst a) := by
  induction plan with
  | nil => simp [OutputTailPlan.needs]
  | @cons row rest part tail ih =>
    have back := ih (fun r used => valid r (List.mem_cons_of_mem _ used))
    cases part with
    | pressure d _ same =>
      intro target mem
      change target ∈ d :: tail.needs at mem
      rcases List.mem_cons.mp mem with rfl | there
      · have before := valid row List.mem_cons_self
        rw [same] at before
        exact before
      · exact back _ there
    | _ => exact back


private theorem project_guarded_tail {n : Nat} (i : Fin n) (a : Assignment n) (mode : Bool)
    (src : Ty (Fin n) .producer) (path : List (GuardedStep n)) (d : Demand)
    (glued : ObsCoherent (a .demand i) (a .producer i))
    (needed : Accepts CastTable.empty (a .producer i) d)
    (fixed : mode = false → path.all rigidOutputGuard = true)
    (attached : guardedTailHolds i a mode src path) :
    Accepts CastTable.empty (src.subst a) (buildGuarded a .demand path d) := by
  have pLess := (canonical_least d).2 _ needed
  cases mode with
  | false =>
    have newToOld : Subtype (buildGuarded a .producer path (a .producer i))
        (buildGuarded a .producer path (canonicalLeast d)) :=
      FunctionOrder.subtype_of_probes (guarded_tail_includes a .producer path pLess)
    exact (guarded_canonical_subtype a _ path (fixed rfl) d).mp (Order.subtype_trans attached newToOld)
  | true =>
    have dLess : DemandContainment.Includes (mirrorLeast d) (a .demand i) :=
      fun c k q h => glued c k q (pLess c k q ((least_has_exact_mirror d c k q).mpr h))
    have weak := guarded_tail_includes a .demand path dLess
    exact (guarded_mirror_accepts a _ path d).mp (fun k q obs => attached k q (weak CastTable.empty k q obs))

private theorem output_tail_project_holds {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (a : Assignment n) (req : Ty (Fin n) .demand)
    (glued : ObsCoherent (a .demand i) (a .producer i))
    (needed : Accepts CastTable.empty (a .producer i) (req.subst a))
    (valid : ∀ r ∈ rows, Apply.Holds a r) :
    ∀ r ∈ plan.project req, Apply.Holds a r := by
  induction plan with
  | nil => simp [OutputTailPlan.project]
  | @cons row rest part tail ih =>
    have known := valid row List.mem_cons_self
    have later := ih (fun r used => valid r (List.mem_cons_of_mem _ used))
    cases part with
    | pressure d away same => exact later
    | untouched safe =>
      intro r used
      change r ∈ row :: tail.project req at used
      rcases List.mem_cons.mp used with rfl | inside
      · exact known
      · exact later r inside
    | incoming src path mode sourceAway guardAway fixed exactRow =>
      intro r used
      change r ∈ .accepts src (writeGuarded .demand path req) :: tail.project req at used
      rcases List.mem_cons.mp used with rfl | inside
      · change Accepts CastTable.empty (src.subst a) ((writeGuarded .demand path req).subst a)
        rw [subst_guarded]
        exact project_guarded_tail i a mode src path _ glued needed fixed ((exactRow a).mp known)
      · exact later r inside

private theorem output_tail_reconstruct_holds {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (a : Assignment n) (req : Ty (Fin n) .demand)
    (reqAway : skipsSlot i req = true)
    (needs : ∀ d ∈ plan.needs,
      Accepts CastTable.empty (canonicalLeast (req.subst a)) (d.subst a))
    (valid : ∀ r ∈ plan.project req, Apply.Holds a r) :
    ∀ r ∈ rows, Apply.Holds (fitSlot a i (canonicalLeast (req.subst a)) (mirrorLeast (req.subst a))) r := by
  let p := canonicalLeast (req.subst a)
  let d := mirrorLeast (req.subst a)
  let new := fitSlot a i p d
  have reqSame := fit_slot_away a i p d req reqAway
  induction plan with
  | nil => simp
  | @cons row rest part tail ih =>
    intro r used
    rcases List.mem_cons.mp used with rfl | there
    · cases part with
      | pressure upper clean same =>
        rw [same]
        change Accepts CastTable.empty (new .producer i) (upper.subst new)
        rw [fit_slot_away a i p d upper clean]
        have good := needs upper (by exact List.mem_cons_self)
        simpa [new,fitSlot,p] using good
      | untouched safe =>
        exact (fit_slot_bound_away a i p d _ safe).mpr (valid _ List.mem_cons_self)
      | incoming src path mode sourceAway guardAway fixed exactRow =>
        apply (exactRow new).mpr
        let projected := Bound.accepts src (writeGuarded .demand path req)
        have away : skipsBoundSlot i projected = true :=
          Bool.and_eq_true_iff.mpr ⟨sourceAway,guarded_tail_scope i .demand path req guardAway reqAway⟩
        have holds := (fit_slot_bound_away a i p d projected away).mpr (valid projected List.mem_cons_self)
        change Accepts CastTable.empty (src.subst new) ((writeGuarded .demand path req).subst new) at holds
        rw [subst_guarded,reqSame] at holds
        cases mode with
        | false =>
          have strong := (guarded_canonical_subtype new _ path (fixed rfl) (req.subst a)).mpr holds
          simpa [guardedTailHolds,new,fitSlot,p] using strong
        | true =>
          have strong := (guarded_mirror_accepts new _ path (req.subst a)).mpr holds
          simpa [guardedTailHolds,new,fitSlot,d] using strong
    · cases part with
      | pressure upper clean same =>
        exact ih (fun d found => needs d (List.mem_cons_of_mem _ found)) valid r there
      | untouched safe =>
        exact ih needs (fun b found => valid b (List.mem_cons_of_mem _ found)) r there
      | incoming src path mode a b c exactRow =>
        exact ih needs (fun b found => valid b (List.mem_cons_of_mem _ found)) r there

private theorem open_tail_elimination {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) :
    RowsSatisfiable (plan.project (combineDemands plan.needs)) ↔ RowsSatisfiable rows := by
  let req := combineDemands plan.needs
  constructor
  · rintro ⟨a,glued,model⟩
    have (C : CastTable) (k : Nat) (q : Probe) :
        Probe.holdsAt C k (canonicalLeast (req.subst a)) q →
          Probe.holdsAt C k (mirrorLeast (req.subst a)) q :=
      (least_has_exact_mirror _ _ _ _).mp
    refine ⟨fitSlot a i (canonicalLeast (req.subst a)) (mirrorLeast (req.subst a)),fit_slot_good _ i _ _ glued this,?_⟩
    exact output_tail_reconstruct_holds plan a req
      (combine_demands_scoped i _ (output_tail_needs_away plan))
      ((combined_demands_exact a plan.needs _).mp (canonical_least _).1) model
  · rintro ⟨a,glued,model⟩
    refine ⟨a,glued,?_⟩
    exact output_tail_project_holds plan a req (glued i)
      ((combined_demands_exact a plan.needs _).mpr (output_tail_needs_hold plan a model)) model

/-- Runtime description of an incident row; quantified correctness
arguments are deliberately kept out of the executable. -/
private inductive WrittenTailPiece (n : Nat) where
  | untouched (row : Bound (Fin n))
  | pressure (need : Ty (Fin n) .demand)
  | incoming (source : Ty (Fin n) .producer) (path : List (GuardedStep n))

private def OutputTailPiece.erase {n : Nat} {i : Fin n} {row : Bound (Fin n)} :
    OutputTailPiece i row → WrittenTailPiece n
  | .untouched _ => .untouched row
  | .pressure d _ _ => .pressure d
  | .incoming src path .. => .incoming src path

private def readWrittenIncidentTail {n : Nat} (i : Fin n) : Bound (Fin n) → Option (WrittenTailPiece n)
  | .accepts p d => do
    if slotName p = some i ∧ skipsSlot i d = true then return .pressure d
    else
      let (path,j) ← readGuardedEnd d
      if j = i ∧ skipsSlot i p = true ∧
          skipsSlot i (writeGuarded .demand path .any) = true then
        some (.incoming p path)
      else none
  | .subtype p q => do
    let (path,j) ← readGuardedEnd q
    if j = i ∧ skipsSlot i p = true ∧ skipsSlot i (writeGuarded .demand path .any) = true ∧
        path.all rigidOutputGuard = true then some (.incoming p path)
    else none

private def readWrittenTail {n : Nat} (i : Fin n) (row : Bound (Fin n)) : Option (WrittenTailPiece n) :=
  if skipsBoundSlot i row then some (.untouched row) else readWrittenIncidentTail i row

private theorem decode_written_tail {n : Nat} (i : Fin n) (row : Bound (Fin n))
    (piece : WrittenTailPiece n) (read : readWrittenTail i row = some piece) :
    ∃ cert : OutputTailPiece i row, cert.erase = piece := by
  unfold readWrittenTail at read
  by_cases spare : skipsBoundSlot i row = true
  · simp [spare] at read
    subst piece
    exact ⟨.untouched spare,rfl⟩
  · rw [ite_eq_right spare] at read
    cases row with
    | accepts p d =>
      by_cases source : slotName p = some i ∧ skipsSlot i d = true
      · simp [readWrittenIncidentTail,source] at read
        subst piece
        exact ⟨.pressure d source.2 (by rw [slot_name_exact source.1]),rfl⟩
      · cases seen : readGuardedEnd d with
        | none => simp [readWrittenIncidentTail,source,seen] at read
        | some slot =>
          obtain ⟨path,j⟩ := slot
          by_cases usable : j = i ∧ skipsSlot i p = true ∧
              skipsSlot i (writeGuarded .demand path .any) = true
          · have eq : WrittenTailPiece.incoming p path = piece := by
              simpa [readWrittenIncidentTail,source,seen,usable] using read
            subst piece
            obtain ⟨rfl,away,guard⟩ := usable
            refine ⟨.incoming p path true away guard (by intro h; cases h) ?_,rfl⟩
            intro a
            change Accepts CastTable.empty (p.subst a) (d.subst a) ↔
              Accepts CastTable.empty (p.subst a) (buildGuarded a .demand path (a .demand j))
            exact forall_congr' fun depth => forall_congr' fun q =>
              imp_congr (read_guarded_end_exact a d path j seen _ _ _) Iff.rfl
          · simp [readWrittenIncidentTail,source,seen,usable] at read
    | subtype p q =>
      cases seen : readGuardedEnd q with
      | none => simp [readWrittenIncidentTail,seen] at read
      | some slot =>
        obtain ⟨path,j⟩ := slot
        have transition : (if j = i ∧ skipsSlot i p = true ∧
            skipsSlot i (writeGuarded .demand path .any) = true ∧ path.all rigidOutputGuard = true then
              some (WrittenTailPiece.incoming p path) else none) = some piece := by
          rw [readWrittenIncidentTail,seen] at read
          exact read
        by_cases usable : j = i ∧ skipsSlot i p = true ∧
            skipsSlot i (writeGuarded .demand path .any) = true ∧ path.all rigidOutputGuard = true
        · rw [ite_eq_left usable] at transition
          have eq := Option.some.inj transition
          subst piece
          obtain ⟨rfl,away,guard,rigid⟩ := usable
          refine ⟨.incoming p path false away guard (fun _ => rigid) ?_,rfl⟩
          intro a
          change Subtype (p.subst a) (q.subst a) ↔
            Subtype (p.subst a) (buildGuarded a .producer path (a .producer j))
          have same := read_guarded_end_exact a q path j seen
          constructor
          · intro sub c d holds
            exact sub c d (fun k obs need => (same c k obs).mpr (holds k obs need))
          · intro sub c d holds
            exact sub c d (fun k obs need => (same c k obs).mp (holds k obs need))
        · rw [ite_eq_right usable] at transition
          contradiction

private def OutputTailPlan.erase {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))} :
    OutputTailPlan i rows → List (WrittenTailPiece n)
  | .nil => []
  | .cons head tail => head.erase :: tail.erase

private theorem decode_tail_plan {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (found : List (WrittenTailPiece n)) (read : rows.mapM (readWrittenTail i) = some found) :
    ∃ plan : OutputTailPlan i rows, plan.erase = found := by
  induction rows generalizing found with
  | nil =>
    have eq : ([] : List (WrittenTailPiece n)) = found := Option.some.inj read
    subst found
    exact ⟨.nil,rfl⟩
  | cons row rest ih =>
    rw [List.mapM_cons] at read
    cases piece : readWrittenTail i row with
    | none => simp [piece] at read
    | some one =>
      cases others : rest.mapM (readWrittenTail i) with
      | none => simp [piece,others] at read
      | some tail =>
        have same : one :: tail = found := by simpa [piece,others] using read
        subst found
        obtain ⟨head,headEq⟩ := decode_written_tail i row one piece
        obtain ⟨tailPlan,tailEq⟩ := ih tail others
        exact ⟨.cons head tailPlan,by simp [OutputTailPlan.erase,headEq,tailEq]⟩

private def codedTailNeeds {n : Nat} (pieces : List (WrittenTailPiece n)) : List (Ty (Fin n) .demand) :=
  pieces.filterMap fun k => match k with | .pressure d => some d | _ => none

private def codedTailHasIncoming {n : Nat} (pieces : List (WrittenTailPiece n)) : Bool :=
  pieces.any fun k => match k with | .incoming .. => true | _ => false

private def codedTailProject {n : Nat} (pieces : List (WrittenTailPiece n))
    (req : Ty (Fin n) .demand) : List (Bound (Fin n)) :=
  pieces.filterMap fun k => match k with
  | .untouched row => some row
  | .incoming p path => some (.accepts p (writeGuarded .demand path req))
  | .pressure _ => none

private theorem erased_tail_operations {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (req : Ty (Fin n) .demand) :
    codedTailNeeds plan.erase = plan.needs ∧ codedTailHasIncoming plan.erase = plan.hasIncoming ∧
      codedTailProject plan.erase req = plan.project req := by
  induction plan with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons piece tail ih =>
    cases piece <;> simp only [OutputTailPlan.erase,OutputTailPiece.erase,codedTailNeeds,codedTailHasIncoming,
      codedTailProject,OutputTailPlan.needs,OutputTailPlan.hasIncoming,OutputTailPlan.project,
      List.filterMap_cons,List.any_cons,Bool.false_or,Bool.true_or] at *
    all_goals simp [ih.1,ih.2.1,ih.2.2]

/-- Move all open output pressures through existing guarded use sites,
forgetting just the selected coherent pair. No search over assignments
or source shape is used. -/
def eliminateOpenOutputPort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) := do
  let plan ← rows.mapM (readWrittenTail i)
  if codedTailHasIncoming plan then
    some (codedTailProject plan (combineDemands (codedTailNeeds plan)))
  else none

theorem eliminate_open_output_port_exact {n : Nat} (i : Fin n)
    (rows next : List (Bound (Fin n))) (read : eliminateOpenOutputPort i rows = some next) :
    RowsSatisfiable next ↔ RowsSatisfiable rows := by
  cases scan : rows.mapM (readWrittenTail i) with
  | none => simp [eliminateOpenOutputPort,scan] at read
  | some raw =>
    obtain ⟨plan,same⟩ := decode_tail_plan i rows raw scan
    have e := erased_tail_operations plan (combineDemands plan.needs)
    by_cases incident : plan.hasIncoming = true
    · have equal : plan.project (combineDemands plan.needs) = next := by
        simpa [eliminateOpenOutputPort,scan,← same,e.1,e.2.1,e.2.2,incident] using read
      rw [← equal]
      exact open_tail_elimination plan
    · simp [eliminateOpenOutputPort,scan,← same,e.2.1,incident] at read

#print axioms eliminateOpenOutputPort
#print axioms eliminate_open_output_port_exact

private theorem output_tail_project_scoped {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (req : Ty (Fin n) .demand) (reqAway : skipsSlot i req = true) :
    ∀ r ∈ plan.project req, skipsBoundSlot i r = true := by
  induction plan with
  | nil => simp [OutputTailPlan.project]
  | @cons row rest part tail ih =>
    cases part with
    | pressure d clean equal => exact ih
    | untouched safe =>
      intro r used
      change r ∈ row :: tail.project req at used
      rcases List.mem_cons.mp used with rfl | there
      · exact safe
      · exact ih _ there
    | incoming src path mode sourceAway guardAway fixed law =>
      intro r used
      change r ∈ .accepts src (writeGuarded .demand path req) :: tail.project req at used
      rcases List.mem_cons.mp used with rfl | there
      · exact Bool.and_eq_true_iff.mpr ⟨sourceAway,guarded_tail_scope i .demand path req guardAway reqAway⟩
      · exact ih _ there

private theorem open_tail_fibre_exact {n : Nat} {i : Fin n} {rows : List (Bound (Fin n))}
    (plan : OutputTailPlan i rows) (a : Assignment n) (compatible : Intro.Compatible a) :
    (∀ r ∈ plan.project (combineDemands plan.needs), Apply.Holds a r) ↔
      ∃ b : Assignment n, Intro.Compatible b ∧ (∀ (v : Polarity) (j : Fin n), j ≠ i → b v j = a v j) ∧
        ∀ r ∈ rows, Apply.Holds b r := by
  let req := combineDemands plan.needs
  have scopeOK : skipsSlot i req = true := combine_demands_scoped i _ (output_tail_needs_away plan)
  constructor
  · intro residual
    let p := canonicalLeast (req.subst a)
    let d := mirrorLeast (req.subst a)
    have co : ObsCoherent d p := fun c k q => (least_has_exact_mirror _ c k q).mp
    refine ⟨fitSlot a i p d,fit_slot_good _ _ _ _ compatible co,?_,?_⟩
    · intro v j other
      simp [fitSlot,other]
    · exact output_tail_reconstruct_holds plan a req scopeOK
        ((combined_demands_exact a _ _).mp (canonical_least _).1) residual
  · rintro ⟨b,good,agree,model⟩ r used
    have h := output_tail_project_holds plan b req (good i)
      ((combined_demands_exact b _ _).mpr (output_tail_needs_hold plan b model)) model r used
    have eq : fitSlot a i (b .producer i) (b .demand i) = b := by
      funext v j
      by_cases isLocal : j = i
      · subst j
        cases v <;> simp [fitSlot]
      · simp [fitSlot,isLocal,agree v j isLocal]
    rw [← eq] at h
    exact (fit_slot_bound_away _ _ _ _ _ (output_tail_project_scoped plan req scopeOK r used)).mp h

/-- Exact on each fixed exterior model, not just on the existence of some
whole-packet model. The original producer and demand remain separate. -/
theorem eliminate_open_output_port_preserves_fibre {n : Nat} (i : Fin n)
    (rows next : List (Bound (Fin n))) (read : eliminateOpenOutputPort i rows = some next)
    (a : Assignment n) (compatible : Intro.Compatible a) :
    (∀ r ∈ next, Apply.Holds a r) ↔
      ∃ b : Assignment n, Intro.Compatible b ∧ (∀ (v : Polarity) (j : Fin n), j ≠ i → b v j = a v j) ∧
        ∀ r ∈ rows, Apply.Holds b r := by
  cases scan : rows.mapM (readWrittenTail i) with
  | none => simp [eliminateOpenOutputPort,scan] at read
  | some raw =>
    obtain ⟨plan,same⟩ := decode_tail_plan i rows raw scan
    have e := erased_tail_operations plan (combineDemands plan.needs)
    by_cases incident : plan.hasIncoming = true
    · have equal : plan.project (combineDemands plan.needs) = next := by
        simpa [eliminateOpenOutputPort,scan,← same,e.1,e.2.1,e.2.2,incident] using read
      rw [← equal]
      exact open_tail_fibre_exact plan a compatible
    · simp [eliminateOpenOutputPort,scan,← same,e.2.1,incident] at read

#print axioms eliminate_open_output_port_preserves_fibre

/-- Reconstruct the eliminated pair from any model of the cofactor. Only
the selected component is written, and no witness is searched for. -/
def recoverOpenOutputModel {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (a : Assignment n) : Option (Assignment n) := do
  let plan ← rows.mapM (readWrittenTail i)
  if codedTailHasIncoming plan then
    let req := (combineDemands (codedTailNeeds plan)).subst a
    some (fitSlot a i (canonicalLeast req) (mirrorLeast req))
  else none

theorem recover_open_output_model_exact {n : Nat} (i : Fin n) {rows next : List (Bound (Fin n))}
    (cut : eliminateOpenOutputPort i rows = some next)
    (a : Assignment n) (good : Intro.Compatible a) (residual : ∀ r ∈ next, Apply.Holds a r) :
    ∃ b, recoverOpenOutputModel i rows a = some b ∧ Intro.Compatible b ∧
      (∀ (v : Polarity) (j : Fin n), j ≠ i → b v j = a v j) ∧
      ∀ r ∈ rows, Apply.Holds b r := by
  cases scan : rows.mapM (readWrittenTail i) with
  | none => simp [eliminateOpenOutputPort,scan] at cut
  | some raw =>
    obtain ⟨plan,same⟩ := decode_tail_plan i rows raw scan
    have e := erased_tail_operations plan (combineDemands plan.needs)
    by_cases incident : plan.hasIncoming = true
    · have equal : plan.project (combineDemands plan.needs) = next := by
        simpa [eliminateOpenOutputPort,scan,← same,e.1,e.2.1,e.2.2,incident] using cut
      let req := combineDemands plan.needs
      let d := req.subst a
      have co : ObsCoherent (mirrorLeast d) (canonicalLeast d) :=
        fun c k q => (least_has_exact_mirror _ c k q).mp
      refine ⟨fitSlot a i (canonicalLeast d) (mirrorLeast d),?_,fit_slot_good _ _ _ _ good co,?_,?_⟩
      · simp [recoverOpenOutputModel,scan,← same,e.1,e.2.1,incident,d,req]
      · intro v j other
        simp [fitSlot,other]
      · exact output_tail_reconstruct_holds plan a req
          (combine_demands_scoped i _ (output_tail_needs_away plan))
          ((combined_demands_exact a _ _).mp (canonical_least _).1)
          (equal.symm ▸ residual)
    · simp [eliminateOpenOutputPort,scan,← same,e.2.1,incident] at cut

#print axioms recoverOpenOutputModel
#print axioms recover_open_output_model_exact



private def relayPressureRows {n : Nat} (f : Frontier n) : List (Bound (Fin n)) :=
  let root := combineDemands f.d
  f.rest ++ (f.b ++ returnPressureInputs root).map (fun p => .accepts p (returnPressureClosure root))

private theorem relay_pressure_holds {n : Nat} (f : Frontier n)
    (surface : returnPressureSurface (combineDemands f.d) = true) (a : Assignment n) :
    (∀ row ∈ relayPressureRows f, Apply.Holds a row) ↔
      (∀ row ∈ f.rest, Apply.Holds a row) ∧
      ∀ p ∈ (f.b.map (fun t => t.subst a)) ++ returnPressureInputs ((combineDemands f.d).subst a),
        Accepts CastTable.empty p (returnPressureClosure ((combineDemands f.d).subst a)) := by
  obtain ⟨_,cl,args⟩ := open_pressure_subst a (combineDemands f.d) surface
  unfold relayPressureRows
  rw [List.forall_mem_append,forall_mapped,← args,← List.map_append,forall_mapped]
  simp only [Apply.Holds,cl]

private theorem open_return_cut_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (pieces : List (Piece n)) (got : allCutPieces i (otherRelayRows i rows) = some pieces)
    (someRelay : ∃ r ∈ rows, isIdentityRelay i r = true)
    (noLower : (summarize pieces).a = []) (noUpper : (summarize pieces).q = [])
    (surface : returnPressureSurface (combineDemands (summarize pieces).d) = true) :
    RowsSatisfiable (relayPressureRows (summarize pieces)) ↔ RowsSatisfiable rows := by
  let f := summarize pieces
  let ns := combineDemands f.d
  have scope : f.scoped i := summarize_scoped _ _ (cut_pieces_exact _ _ _ got).2
  have nsScope : skipsSlot i ns = true := combine_demands_scoped _ _ scope.2.2.2.2
  unfold RowsSatisfiable
  constructor
  · rintro ⟨a,coherent,residue⟩
    obtain ⟨keep,data⟩ := (relay_pressure_holds f surface a).mp residue
    have surfaceA := (open_pressure_subst a ns surface).1
    obtain ⟨p,d,pair,needs,cycle,args⟩ :=
      (open_recursive_argument_cut (ns.subst a) (f.b.map (fun t => t.subst a)) surfaceA).mpr data
    let fit := fitSlot a i p d
    have residualHolds : f.localValid i fit := by
      refine ⟨?_,?_,?_,?_,?_⟩
      · intro row used
        exact (fit_slot_bound_away _ _ _ _ _ (scope.1 row used)).mpr (keep row used)
      · intro x used
        exact False.elim (List.not_mem_nil (noLower ▸ used))
      · intro x used
        have proved := (forall_mapped _ _ _).mp args x used
        simpa [fit,fitSlot,fit_slot_away a i p d x (scope.2.2.1 x used)] using proved
      · intro x used
        exact False.elim (List.not_mem_nil (noUpper ▸ used))
      · intro x used
        have proved := (combined_demands_exact a f.d p).mp needs x used
        simpa [fit,fitSlot,fit_slot_away a i p d x (scope.2.2.2.2 x used)] using proved
    have regular := (cut_read_holds i (otherRelayRows i rows) pieces got fit).mpr residualHolds
    refine ⟨fit,fit_slot_good _ _ _ _ coherent pair,?_⟩
    intro r hr
    by_cases yes : isIdentityRelay i r = true
    · rw [identity_relay_written _ _ yes]
      apply (cyclic_offer_valid a i (.param i) p d).mpr
      have dAt : ((.param i : Ty (Fin n) .demand).subst fit) = d := by simp [fit,Ty.subst,fitSlot]
      rw [dAt]
      exact cycle
    · exact regular r (List.mem_filter.mpr ⟨hr,by simp [yes]⟩)
  · rintro ⟨a,coherent,old⟩
    obtain ⟨r,hr,yes⟩ := someRelay
    have cycle := old r hr
    rw [identity_relay_written _ _ yes] at cycle
    have base := (cut_read_holds i (otherRelayRows i rows) pieces got a).mp
      (fun row used => old row (List.mem_filter.mp used).1)
    have need := (combined_demands_exact a f.d (a .producer i)).mpr base.2.2.2.2
    have surfaceA := (open_pressure_subst a ns surface).1
    have after :=
      (open_recursive_argument_cut (ns.subst a) (f.b.map (fun t => t.subst a)) surfaceA).mp
        ⟨a .producer i,a .demand i,coherent i,need,cycle,(forall_mapped _ _ _).mpr base.2.2.1⟩
    exact ⟨a,coherent,(relay_pressure_holds f surface a).mpr ⟨base.1,after⟩⟩


/-- Eliminate an open recursive return port by its written finite test.
The executable result contains no proof of satisfiability. -/
def eliminateOpenRecursivePort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) := do
  if rows.any (isIdentityRelay i) then
    let parts ← allCutPieces i (otherRelayRows i rows)
    let f := summarize parts
    if f.a.isEmpty && f.q.isEmpty && returnPressureSurface (combineDemands f.d) then
      some (relayPressureRows f)
    else none
  else none

theorem eliminate_open_recursive_port_exact {n : Nat} (i : Fin n) (old out : List (Bound (Fin n)))
    (read : eliminateOpenRecursivePort i old = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable old := by
  cases has : old.any (isIdentityRelay i) with
  | false => simp [eliminateOpenRecursivePort,has] at read
  | true =>
    cases found : allCutPieces i (otherRelayRows i old) with
    | none => simp [eliminateOpenRecursivePort,has,found] at read
    | some parts =>
      simp only [eliminateOpenRecursivePort,has,ite_true,found] at read
      dsimp at read
      split at read
      · rename_i shape
        have eq := Option.some.inj read
        subst out
        obtain ⟨both,surface⟩ := Bool.and_eq_true_iff.mp shape
        obtain ⟨a,q⟩ := Bool.and_eq_true_iff.mp both
        exact open_return_cut_exact i old parts found (List.any_eq_true.mp has)
          (List.isEmpty_iff.mp a) (List.isEmpty_iff.mp q) surface
      · contradiction

#print axioms eliminateOpenRecursivePort
#print axioms eliminate_open_recursive_port_exact


private theorem antitone_pressure_exact {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (safe : ∀ row ∈ remainingPressures i rows, antitoneBound i row = true) :
    let req := together (closedPressures i rows)
    RowsSatisfiable ((remainingPressures i rows).map (fixedBound i (canonicalLeast req) (mirrorLeast req))) ↔
      RowsSatisfiable rows := by
  dsimp only
  let req := together (closedPressures i rows)
  let p := canonicalLeast req
  let d := mirrorLeast req
  have optimal := canonical_least req
  constructor
  · rintro ⟨a,coherent,valid⟩
    let fixed := fitSlot a i p d
    have pair : ObsCoherent d p := fun c k q => (least_has_exact_mirror _ _ _ _).mp
    refine ⟨fixed,fit_slot_good _ _ _ _ coherent pair,?_⟩
    intro row used
    cases pick : closedPressure i row with
    | none =>
      have retained : row ∈ remainingPressures i rows := List.mem_filter.mpr ⟨used,by simp [pick]⟩
      exact (fixed_bound_holds _ _ _ _ _).mp (valid _ (List.mem_map_of_mem retained))
    | some task =>
      have listed : task.val ∈ closedPressures i rows :=
        (member_pressure _ _ _).mpr ⟨row,used,task,pick,rfl⟩
      have holds := accepts_each_pressure p _ optimal.1 _ listed
      exact (task.property fixed).mpr (by simpa [fixed,fitSlot] using holds)
  · rintro ⟨a,coherent,valid⟩
    have less := optimal.2 _ (pressures_forced i rows a valid)
    have demandLess : DemandContainment.Includes d (a .demand i) :=
      fun c k q h => coherent i c k q (less c k q ((least_has_exact_mirror _ _ _ _).mpr h))
    refine ⟨a,coherent,?_⟩
    intro residual seen
    obtain ⟨row,eligible,rfl⟩ := List.mem_map.mp seen
    exact (fixed_bound_holds _ _ _ _ _).mpr
      (retreat_antitone_bound a i p d less demandLess row (safe row eligible)
        (valid row (List.mem_filter.mp eligible).1))

/-- Closed lower observation pressures pin a coherent pair whenever all
other constraints get easier as both views lose observations. In
particular this can ground an open codomain inside a full-cast target
without changing that target's cast policy. -/
def eliminateClosedPressurePort {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  let rest := remainingPressures i rows
  let needs := closedPressures i rows
  if !needs.isEmpty && rest.all (antitoneBound i) then
    let req := together needs
    some (rest.map (fixedBound i (canonicalLeast req) (mirrorLeast req)))
  else none

theorem eliminate_closed_pressure_port_exact {n : Nat} (i : Fin n) (old out : List (Bound (Fin n)))
    (read : eliminateClosedPressurePort i old = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable old := by
  unfold eliminateClosedPressurePort at read
  dsimp only at read
  split at read
  · rename_i h
    cases read
    exact antitone_pressure_exact _ _ (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2)
  · contradiction

#print axioms eliminateClosedPressurePort
#print axioms eliminate_closed_pressure_port_exact



private def plainCut {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  (eliminatePort i rows).orElse (fun _ =>
    (eliminateCovariantPort i rows).orElse (fun _ => eliminateCallOutputPort i rows))

private def laterCut {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  (eliminateOpenRecursivePort i rows).orElse (fun _ =>
    (eliminateRecursivePort i rows).orElse (fun _ =>
    (eliminateClosedPressurePort i rows).orElse (fun _ => eliminateUnpressuredPort i rows)))

private theorem either_exact {n : Nat} (rows : List (Bound (Fin n)))
    (first : Option (List (Bound (Fin n)))) (other : Unit → Option (List (Bound (Fin n))))
    (fexact : ∀ q, first = some q → (RowsSatisfiable q ↔ RowsSatisfiable rows))
    (oexact : ∀ q, other () = some q → (RowsSatisfiable q ↔ RowsSatisfiable rows))
    (out : List (Bound (Fin n))) (seen : first.orElse other = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable rows := by
  cases first with
  | none => exact oexact out seen
  | some q => exact fexact out seen

private theorem plain_cut_exact {n : Nat} (i : Fin n) (rows out : List (Bound (Fin n)))
    (hit : plainCut i rows = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable rows :=
  either_exact _ _ _ (eliminate_port_exact i rows)
    (either_exact _ _ _ (eliminate_covariant_port_exact i rows)
      (eliminate_call_output_port_exact i rows)) _ hit

private theorem later_cut_exact {n : Nat} (i : Fin n) (rows out : List (Bound (Fin n)))
    (hit : laterCut i rows = some out) :
    RowsSatisfiable out ↔ RowsSatisfiable rows :=
  either_exact _ _ _ (eliminate_open_recursive_port_exact i rows)
    (either_exact _ _ _ (eliminate_recursive_port_exact i rows)
      (either_exact _ _ _ (eliminate_closed_pressure_port_exact i rows)
        (eliminate_unpressured_port_exact i rows))) _ hit

private def sameSlot {n : Nat} (i j : Fin n) : Bool := Nat.beq i.val j.val

private theorem same_slot_exact {n : Nat} (i j : Fin n) :
    sameSlot i j = true ↔ i = j := by
  constructor
  · intro h
    exact Fin.ext (by simpa [sameSlot] using h)
  · rintro rfl
    simp [sameSlot]

private def slotActive {n : Nat} (i : Fin n) (active : List (Fin n)) : Bool :=
  active.any (sameSlot i)

private theorem slot_active_exact {n : Nat} (i : Fin n) (active : List (Fin n)) :
    slotActive i active = true ↔ i ∈ active := by
  simp only [slotActive,List.any_eq_true,same_slot_exact]
  exact ⟨fun ⟨j,mem,eq⟩ => eq.symm ▸ mem, fun mem => ⟨i,mem,rfl⟩⟩

private def pairedCut {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (active : List (Fin n)) : Option (Fin n × List (Bound (Fin n))) := do
  let cut ← certifiedSharedCallCut i rows
  if slotActive cut.val.1 active then some cut.val else none

/-- Return only the consumed slot and residual rows. Correctness,
including existence of coherent models, is a separate theorem below. -/
private def eliminationStep {n : Nat} (i : Fin n) (rows : List (Bound (Fin n)))
    (active : List (Fin n)) : Option (Fin n × List (Bound (Fin n))) :=
  if slotActive i active then
    ((plainCut i rows).map (fun next => (i,next))).orElse (fun _ =>
      (pairedCut i rows active).orElse (fun _ => (laterCut i rows).map (fun next => (i,next))))
  else none

private theorem elimination_step_exact {n : Nat} (i j : Fin n) (old new : List (Bound (Fin n)))
    (active : List (Fin n)) (hit : eliminationStep i old active = some (j,new)) :
    j ∈ active ∧ (RowsSatisfiable new ↔ RowsSatisfiable old) := by
  by_cases h : slotActive i active = true
  · have present := (slot_active_exact i active).mp h
    cases f : plainCut i old with
    | some q =>
      have same : i = j ∧ q = new := by simpa [eliminationStep,h,f] using hit
      exact ⟨same.1 ▸ present,same.2 ▸ plain_cut_exact i old q f⟩
    | none =>
      cases p : certifiedSharedCallCut i old with
      | none =>
        cases l : laterCut i old with
        | none => simp [eliminationStep,h,f,pairedCut,p,l] at hit
        | some q =>
          have same : i = j ∧ q = new := by simpa [eliminationStep,h,f,pairedCut,p,l] using hit
          exact ⟨same.1 ▸ present,same.2 ▸ later_cut_exact i old q l⟩
      | some pcut =>
        by_cases inList : slotActive pcut.val.1 active = true
        · have same : pcut.val = (j,new) := by simpa [eliminationStep,h,f,pairedCut,p,inList] using hit
          exact ⟨by simpa [same] using (slot_active_exact _ _).mp inList,by simpa [same] using pcut.property⟩
        · cases l : laterCut i old with
          | none => simp [eliminationStep,h,f,pairedCut,p,inList,l] at hit
          | some q =>
            have same : i = j ∧ q = new := by simpa [eliminationStep,h,f,pairedCut,p,inList,l] using hit
            exact ⟨same.1 ▸ present,same.2 ▸ later_cut_exact i old q l⟩
  · simp [eliminationStep,h] at hit

private def tautology {n : Nat} : Bound (Fin n) → Bool
  | .accepts _ .any | .subtype _ .any => true
  | _ => false

private theorem tautology_holds {n : Nat} (a : Assignment n) (r : Bound (Fin n))
    (sure : tautology r = true) : Apply.Holds a r := by
  cases r with
  | accepts p d =>
    cases d <;> simp [tautology] at sure
    exact FunctionOrder.acceptsAny _ _
  | subtype p q =>
    cases q <;> simp [tautology] at sure
    exact FunctionOrder.subtype_of_probes (any_included _)

private def pruneTrivial {n : Nat} (rows : List (Bound (Fin n))) : List (Bound (Fin n)) :=
  rows.filter (fun r => !tautology r)

private theorem prune_trivial_exact {n : Nat} (rows : List (Bound (Fin n))) :
    RowsSatisfiable (pruneTrivial rows) ↔ RowsSatisfiable rows := by
  unfold RowsSatisfiable
  apply exists_congr
  intro a
  apply and_congr_right
  intro _
  constructor
  · intro found r mem
    by_cases yes : tautology r = true
    · exact tautology_holds _ _ yes
    · exact found _ (List.mem_filter.mpr ⟨mem,by simp [yes]⟩)
  · intro before r mem
    exact before _ (List.mem_filter.mp mem).1

private def reshape {n : Nat} (rows : List (Bound (Fin n))) : List (Bound (Fin n)) :=
  pruneTrivial (factorClosedComparisons (GraphStructural.view ⟨n,rows,.unit⟩)).bounds

private theorem reshape_exact {n : Nat} (rows : List (Bound (Fin n))) :
    RowsSatisfiable (reshape rows) ↔ RowsSatisfiable rows := by
  let initial : Scheme := ⟨n,rows,.unit⟩
  let openRows := GraphStructural.view initial
  exact (prune_trivial_exact _).trans
    ((rows_satisfiable_exact (factorClosedComparisons openRows)).trans
      ((exists_congr (factor_closed_comparisons_exact openRows)).trans
        ((exists_congr (GraphStructural.same_instances initial)).trans
          (rows_satisfiable_exact initial).symm)))


private def takeAmong {n : Nat} (rows : List (Bound (Fin n))) (active : List (Fin n)) :
    List (Fin n) → Option (List (Fin n) × List (Bound (Fin n)))
  | [] => none
  | i::rest =>
    match eliminationStep i rows active with
    | some (spent,next) => some (active.eraseP (sameSlot spent),reshape next)
    | none => takeAmong rows active rest

private def takeOpenTailAmong {n : Nat} (rows : List (Bound (Fin n))) :
    List (Fin n) → Option (Fin n × List (Bound (Fin n)))
  | [] => none
  | i::rest =>
    match eliminateOpenOutputPort i rows with
    | some next => some (i,next)
    | none => takeOpenTailAmong rows rest

private theorem taken_open_tail_among {n : Nat} (rows : List (Bound (Fin n)))
    (choices : List (Fin n)) (i : Fin n) (next : List (Bound (Fin n)))
    (hit : takeOpenTailAmong rows choices = some (i,next)) :
    i ∈ choices ∧ (RowsSatisfiable next ↔ RowsSatisfiable rows) := by
  induction choices with
  | nil => simp [takeOpenTailAmong] at hit
  | cons j rest ih =>
    cases read : eliminateOpenOutputPort j rows with
    | none =>
      obtain ⟨active,exactRead⟩ := ih (by simpa [takeOpenTailAmong,read] using hit)
      exact ⟨List.mem_cons_of_mem _ active,exactRead⟩
    | some out =>
      have eq : (j,out) = (i,next) := by simpa [takeOpenTailAmong,read] using hit
      cases eq
      exact ⟨List.mem_cons_self,eliminate_open_output_port_exact _ _ _ read⟩

private def takeCut {n : Nat} (rows : List (Bound (Fin n))) (choices : List (Fin n)) :
    Option (List (Fin n) × List (Bound (Fin n))) :=
  (takeAmong rows choices choices).orElse (fun _ =>
    (takeOpenTailAmong rows choices).map fun (i,next) => (choices.eraseP (sameSlot i),reshape next))

private theorem taken_among {n : Nat} (rows : List (Bound (Fin n))) (active choices left : List (Fin n))
    (next : List (Bound (Fin n))) (seen : takeAmong rows active choices = some (left,next)) :
    left.length < active.length ∧ (RowsSatisfiable next ↔ RowsSatisfiable rows) := by
  induction choices with
  | nil => simp [takeAmong] at seen
  | cons i rest ih =>
    cases picked : eliminationStep i rows active with
    | none => exact ih (by simpa [takeAmong,picked] using seen)
    | some hit =>
      obtain ⟨spent,result⟩ := hit
      have eq : (active.eraseP (sameSlot spent),reshape result) = (left,next) :=
        by simpa [takeAmong,picked] using seen
      cases eq
      obtain ⟨mem,exactResult⟩ := elimination_step_exact _ _ _ _ _ picked
      have len := List.length_eraseP_of_mem mem ((same_slot_exact spent spent).mpr rfl)
      have pos : 0 < active.length := by
        cases active with
        | nil => simp at mem
        | cons x xs => simp
      exact ⟨by omega,(reshape_exact _).trans exactResult⟩

private theorem taken_cut {n : Nat} (rows : List (Bound (Fin n)))
    (choices left : List (Fin n)) (next : List (Bound (Fin n)))
    (seen : takeCut rows choices = some (left,next)) :
    left.length < choices.length ∧ (RowsSatisfiable next ↔ RowsSatisfiable rows) := by
  cases earlier : takeAmong rows choices choices with
  | some worked =>
    exact taken_among rows choices choices left next (by simpa [takeCut,earlier] using seen)
  | none =>
    cases fallback : takeOpenTailAmong rows choices with
    | none => simp [takeCut,earlier,fallback] at seen
    | some step =>
      obtain ⟨spent,remaining⟩ := step
      have eq : (choices.eraseP (sameSlot spent),reshape remaining) = (left,next) :=
        Option.some.inj (by simpa [takeCut,earlier,fallback] using seen)
      cases eq
      obtain ⟨mem,exactResult⟩ := taken_open_tail_among rows choices spent remaining fallback
      have len := List.length_eraseP_of_mem mem ((same_slot_exact spent spent).mpr rfl)
      have pos : 0 < choices.length := by
        cases choices with
        | nil => cases mem
        | cons => simp
      exact ⟨by omega,(reshape_exact _).trans exactResult⟩


/-- This pass changes only the problem sent to the common finite solver.
Its structural counter is the number of remaining slots; the terminal
theorem rules out stopping because an arbitrary work cap was hit. -/
private def normalize {n : Nat} : Nat → List (Fin n) → List (Bound (Fin n)) →
    List (Fin n) × List (Bound (Fin n))
  | 0,choices,rows => (choices,rows)
  | k+1,choices,rows =>
    if (readOutputRows rows).isSome then (choices,rows)
    else
      match takeCut rows choices with
      | none => (choices,rows)
      | some (left,next) => normalize k left next

private theorem normalize_exact {n : Nat} (k : Nat) (choices : List (Fin n))
    (rows : List (Bound (Fin n))) :
    RowsSatisfiable (normalize k choices rows).2 ↔ RowsSatisfiable rows := by
  induction k generalizing choices rows with
  | zero => rfl
  | succ k ih =>
    simp only [normalize]
    split
    · rfl
    · cases seen : takeCut rows choices with
      | none => rfl
      | some pack =>
        obtain ⟨left,next⟩ := pack
        exact (ih left next).trans (taken_cut rows choices left next seen).2

private theorem normalize_no_premature_stop {n : Nat} (k : Nat) (choices : List (Fin n))
    (rows : List (Bound (Fin n))) (enough : choices.length ≤ k) :
    let final := normalize k choices rows
    (readOutputRows final.2).isSome = true ∨ takeCut final.2 final.1 = none := by
  induction k generalizing choices rows with
  | zero =>
    cases choices with
    | nil => exact Or.inr rfl
    | cons i rest => simp at enough
  | succ k ih =>
    simp only [normalize]
    split
    · rename_i already
      exact Or.inl already
    · cases seen : takeCut rows choices with
      | none => exact Or.inr seen
      | some pack =>
        obtain ⟨left,next⟩ := pack
        have shorter := (taken_cut rows choices left next seen).1
        exact ih left next (by omega)

def prepare (s : Scheme) : Scheme :=
  ⟨s.parameters,(normalize s.parameters (List.finRange s.parameters) s.bounds).2,s.body⟩

theorem prepare_exists_exact (s : Scheme) :
    (∃ t, (prepare s).Instance t) ↔ ∃ t, s.Instance t :=
  (rows_satisfiable_exact (prepare s)).symm.trans
    ((normalize_exact _ _ _).trans (rows_satisfiable_exact s))

theorem prepare_reaches_cut_normal_form (s : Scheme) :
    let final := normalize s.parameters (List.finRange s.parameters) s.bounds
    (readOutputRows (prepare s).bounds).isSome = true ∨
      takeCut (prepare s).bounds final.1 = none := by
  have sz : (List.finRange s.parameters).length ≤ s.parameters := by simp
  exact @normalize_no_premature_stop s.parameters s.parameters (List.finRange s.parameters) s.bounds sz

#print axioms eliminatePort
#print axioms eliminate_port_exact
#print axioms prepare
#print axioms prepare_exists_exact
#print axioms prepare_reaches_cut_normal_form

end SignedCut

/-- Analysis may remove local or escaping slots for existence alone.
The inference certificate and principal result still use the original scheme. -/
def prepareOutputDecision (s : Scheme) : Scheme :=
  let base := prepareWrittenOutput s
  if (readOutputNetwork base).isSome then base
  else factorClosedOrigins (SignedCut.prepare (GraphStructural.view base))

theorem prepare_output_decision_keeps_readable (s : Scheme)
    (ready : (readOutputNetwork (prepareWrittenOutput s)).isSome = true) :
    prepareOutputDecision s = prepareWrittenOutput s := by
  simp only [prepareOutputDecision,ready,ite_true]

theorem prepare_output_decision_exact (s : Scheme) :
    (∃ t, (prepareOutputDecision s).Instance t) ↔ ∃ t, s.Instance t := by
  by_cases ready : (readOutputNetwork (prepareWrittenOutput s)).isSome = true
  · simpa only [prepareOutputDecision,ready,ite_true] using
      exists_congr (prepare_written_output_exact s)
  · simpa only [prepareOutputDecision,ready,Bool.false_eq_true,ite_false] using
      (exists_congr (factor_closed_origins_exact (SignedCut.prepare (GraphStructural.view (prepareWrittenOutput s))))).trans
        ((SignedCut.prepare_exists_exact _).trans
          ((exists_congr (GraphStructural.same_instances _)).trans (exists_congr (prepare_written_output_exact s))))


/-- A genuine edge followed by a return path gives a repeatable path.
Unlike an unqualified reachability self-pair, it contains a real edge. -/
private theorem repeat_directed_cycle {n : Nat} (E : Fin n → Fin n → Prop) (root start : Fin n)
    (first : E root start) (back : DirectReaches E start root) :
    ∃ p : Nat → Fin n, ∀ k, E (p k) (p (k+1)) := by
  let Nodes := {i : Fin n // DirectReaches E i root}
  have step (s : Nodes) : ∃ t : Nodes, E s.val t.val := by
    obtain ⟨i,has⟩ := s
    cases has with
    | reflexive => exact ⟨⟨start,back⟩,first⟩
    | step hit remaining => exact ⟨⟨_,remaining⟩,hit⟩
  let next (x : Nodes) : Nodes := Classical.choose (step x)
  let p : Nat → Nodes := Nat.rec ⟨root,.reflexive root⟩ (fun _ s => next s)
  exact ⟨fun k => (p k).val,fun k => Classical.choose_spec (step (p k))⟩

private structure WrittenRelay (n : Nat) where
  value : Ty (Fin n) .producer
  demand : Ty (Fin n) .demand
  returned : Ty (Fin n) .producer

private def selfRelayOn {n : Nat} (formal : Ty (Fin n) .demand)
    (out : Ty (Fin n) .producer) : Fact n → Option (WrittenRelay n)
  | .observes d p => if d = formal then some ⟨p,formal,out⟩ else none
  | _ => none

private def fromRelaySeed {n : Nat} (rows : List (Fact n)) : Fact n → List (WrittenRelay n)
  | .accepts (.arrow formal out) d =>
    if d = (show Ty (Fin n) .demand from formal)
    then rows.filterMap (selfRelayOn formal out) else []
  | _ => []

private def writtenRelays {n : Nat} (rows : List (Fact n)) : List (WrittenRelay n) :=
  rows.flatMap (fromRelaySeed rows)

private theorem vertex_rows {n : Nat} (rows : List (Fact n)) (node : WrittenRelay n)
    (used : node ∈ writtenRelays rows) :
    Fact.observes node.demand node.value ∈ rows ∧
      Fact.accepts (.arrow node.demand node.returned) node.demand ∈ rows := by
  obtain ⟨seed,hit,parsed⟩ := List.mem_flatMap.mp used
  unfold fromRelaySeed at parsed
  split at parsed
  · rename_i formal out d
    split at parsed
    · rename_i same
      obtain ⟨link,coherence,read⟩ := List.mem_filterMap.mp parsed
      cases link with
      | observes guard value =>
        by_cases eq : guard = formal
        · have sameNode : WrittenRelay.mk value formal out = node := by
            exact Option.some.inj (by simpa only [selfRelayOn,ite_eq_left eq] using read)
          subst node
          subst guard
          subst d
          exact ⟨coherence,hit⟩
        · simp [selfRelayOn,eq] at read
      | _ => simp [selfRelayOn] at read
    · simp at parsed
  · simp at parsed

private def relayEdge {n : Nat} (rows : List (Fact n)) (ws : List (WrittenRelay n))
    (i j : Fin ws.length) : Bool :=
  rows.contains (.callArgument (ws.get i).value (.arrow (ws.get j).demand (ws.get j).returned))

private def relayEdges {n : Nat} (rows : List (Fact n)) (ws : List (WrittenRelay n)) :
    List (Fin ws.length × Fin ws.length) :=
  (List.finRange ws.length).flatMap fun i =>
    ((List.finRange ws.length).filter (relayEdge rows ws i)).map fun j => (i,j)

private theorem relay_edge_sound {n : Nat} (rows : List (Fact n)) (ws : List (WrittenRelay n))
    (i j : Fin ws.length) (edge : (i,j) ∈ relayEdges rows ws) :
    Fact.callArgument (ws.get i).value (.arrow (ws.get j).demand (ws.get j).returned) ∈ rows := by
  obtain ⟨k,_,adj⟩ := List.mem_flatMap.mp edge
  obtain ⟨l,present,eq⟩ := List.mem_map.mp adj
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj eq
  exact List.contains_iff_mem.mp (List.mem_filter.mp present).2

private def relayMarkerPresent {n : Nat} (state : List (Fin n × Demand)) (j : Fin n) (key : Demand) : Bool :=
  state.any fun (v,m) => (decide (v.val = j.val)) && decide (m = key)

private theorem relay_marker_present_exact {n : Nat} (state : List (Fin n × Demand)) (j : Fin n) (key : Demand) :
    relayMarkerPresent state j key = true ↔ (j,key) ∈ state := by
  constructor
  · intro found
    obtain ⟨⟨v,m⟩,mem,ok⟩ := List.any_eq_true.mp found
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp ok
    have hv : v = j := Fin.ext (of_decide_eq_true left)
    have hm : m = key := of_decide_eq_true right
    simpa only [hv,hm] using mem
  · intro mem
    exact List.any_eq_true.mpr ⟨(j,key),mem,by simp⟩

/-- These are genuine call cycles, not propagation cycles. A vertex
must have rows proving its coherence and admission of its own offer. -/
private def relayCycle {n : Nat} (rows : List (Fact n)) : Bool :=
  let ws := writtenRelays rows
  let edges := relayEdges rows ws
  let state := directClosure edges (fun i => [.nominal i.val])
  edges.any fun (i,j) => relayMarkerPresent state j (.nominal i.val)

private theorem written_relay_cycle_impossible {n : Nat} (rows : List (Fact n))
    (a : Assignment n) (valid : Model rows a) (found : relayCycle rows = true) : False := by
  let ws := writtenRelays rows
  let edges := relayEdges rows ws
  let seeds : Fin ws.length → List Demand := fun i => [.nominal i.val]
  change (edges.any fun (i,j) => relayMarkerPresent (directClosure edges seeds) j (.nominal i.val)) = true at found
  obtain ⟨⟨i,j⟩,real,closed⟩ := List.any_eq_true.mp found
  have here : Ty.nominal i.val ∈ directNeeds edges seeds j := by
    apply List.mem_filterMap.mpr
    exact ⟨(j,.nominal i.val),(relay_marker_present_exact _ _ _).mp closed,by simp⟩
  obtain ⟨root,back,inSeed⟩ := (direct_needs_exact _ _ _ _).mp here
  have rootEq : i = root := Fin.ext (Ty.nominal.inj (List.mem_singleton.mp inSeed))
  subst root
  obtain ⟨path,next⟩ := repeat_directed_cycle _ i j real back
  let node := fun k => ws.get (path k)
  have carries (k : Nat) := vertex_rows rows (node k) (List.get_mem _ _)
  exact ProjectionGraph.SignedPaths.no_finite_diagonal_relay_chain
    (fun k => (node k).value.subst a) (fun k => (node k).returned.subst a)
    (fun k => (node k).demand.subst a)
    (fun k => (valid _ (carries k).1) CastTable.empty)
    (fun k => valid _ (carries k).2)
    (fun k => valid _ (relay_edge_sound rows ws _ _ (next k)))

/-- A contradiction in the native worklist is certified by a directed
cycle of coherent, self-admitting offers linked by genuine call obligations. -/
def detectsSaturatedFormalCycle (s : Scheme) : Bool :=
  if s.parameters = 0 then false else relayCycle (saturate s)

theorem detects_saturated_formal_cycle_sound (s : Scheme)
    (found : detectsSaturatedFormalCycle s = true) : ¬ ∃ t, s.Instance t := by
  rintro ⟨t,model⟩
  obtain ⟨a,clear,_⟩ := (saturate_instance_exact s t).mp model
  unfold detectsSaturatedFormalCycle at found
  split at found
  · contradiction
  · exact written_relay_cycle_impossible (saturate s) a clear found

#print axioms detectsSaturatedFormalCycle
#print axioms detects_saturated_formal_cycle_sound

/-- Compare the canonical closed representative at a signed slot
against its saturated full-cast upper bounds. The closed extraction
weakens other slots; a passing test is not a joint model. -/
def saturatedCutClash {n : Nat} (rows : List (Fact n)) (i : Fin n) : Bool :=
  let p := signedCutBridge (rows.filterMap (toDemandSlot i))
  (rows.filterMap (fromProducerSlot i)).any
    (fun q => !ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.checkFast p q)

private theorem saturated_upper_kept {n : Nat} (a : Assignment n) (i : Fin n)
    {f : Fact n} {q : MonoTy} (read : fromProducerSlot i f = some q) (seen : f.holds a) :
    Subtype (a .producer i) q := by
  unfold fromProducerSlot at read
  split at read
  · rename_i j t
    split at read
    · rename_i same
      cases read
      subst j
      exact Order.subtype_trans seen (FunctionOrder.subtype_of_probes (least_view a t))
    · contradiction
  · contradiction

theorem saturated_cut_clash_refutes {n : Nat} (rows : List (Fact n)) (a : Assignment n)
    (model : Model rows a) (consistent : Intro.Compatible a) (i : Fin n)
    (found : saturatedCutClash rows i = true) : False := by
  let supply := rows.filterMap (toDemandSlot i)
  have admits : ∀ p ∈ supply, Accepts CastTable.empty p (a .demand i) := by
    intro p inSupply
    obtain ⟨f,seen,read⟩ := List.mem_filterMap.mp inSupply
    exact to_slot_sound a i read (model f seen)
  obtain ⟨q,inUpper,fails⟩ := List.any_eq_true.mp found
  obtain ⟨f,used,read⟩ := List.mem_filterMap.mp inUpper
  have necessary := Order.subtype_trans (signed_cut_bridge_below supply _ _ admits (consistent i))
    (saturated_upper_kept a i read (model f used))
  have yes :=
    (ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.check_fast_exact _ _).mpr necessary
  change !ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.checkFast
    (signedCutBridge supply) q = true at fails
  rw [yes] at fails
  cases fails

/-- A single finite saturation serves both the cycle and the closed
cut checks. There is no per-expression rejection case or work budget. -/
def detectsSaturatedClash (s : Scheme) : Bool :=
  if s.parameters = 0 then false
  else
    let rows := saturate s
    relayCycle rows ||
      (List.finRange s.parameters).any (saturatedCutClash rows)

theorem detects_saturated_clash_sound (s : Scheme) (hit : detectsSaturatedClash s = true) :
    ¬ ∃ t, s.Instance t := by
  rintro ⟨t,witness⟩
  obtain ⟨a,valid,_⟩ := (saturate_instance_exact s t).mp witness
  have compatible := ((model_exact s a).mp ((saturate_model_exact s a).mp valid)).1
  unfold detectsSaturatedClash at hit
  split at hit
  · contradiction
  · simp only [Bool.or_eq_true] at hit
    rcases hit with cycle | bounds
    · exact written_relay_cycle_impossible (saturate s) a valid cycle
    · obtain ⟨i,_,clashes⟩ := List.any_eq_true.mp bounds
      exact saturated_cut_clash_refutes _ a valid compatible i clashes

theorem saturated_clash_keeps_cycle (s : Scheme) (hit : detectsSaturatedFormalCycle s = true) :
    detectsSaturatedClash s = true := by
  unfold detectsSaturatedFormalCycle at hit
  unfold detectsSaturatedClash
  split at hit
  · contradiction
  · rename_i active
    simp [active,hit]

#print axioms saturatedCutClash
#print axioms saturated_cut_clash_refutes
#print axioms detectsSaturatedClash
#print axioms detects_saturated_clash_sound

namespace SignedPressure

abbrev Port (n : Nat) := Fin (n+n)
def pos {n : Nat} (i : Fin n) : Port n := i.castAdd n
def neg {n : Nat} (i : Fin n) : Port n := i.natAdd n

/-- The labels retain the native judgments. Their shared reachability
direction is used solely for propagation of closed requirements. -/
inductive Link (n : Nat) where
  | below (i j : Fin n)
  | emptyBelow (i j : Fin n)
  | request (i j : Fin n)
  | cover (i j : Fin n)
  | domain (i j : Fin n)
  | emptyDomain (i j : Fin n)

def Link.fact {n : Nat} : Link n → Fact n
  | .below i j => .below (.param i) (.param j)
  | .emptyBelow i j => .emptyBelow (.param i) (.param j)
  | .request i j => .accepts (.param i) (.param j)
  | .cover i j => .observes (.param i) (.param j)
  | .domain i j => .domain (.param i) (.param j)
  | .emptyDomain i j => .emptyDomain (.param i) (.param j)

def Link.edge {n : Nat} : Link n → Port n × Port n
  | .below i j | .emptyBelow i j => (pos i,pos j)
  | .request i j => (pos i,neg j)
  | .cover i j => (neg i,pos j)
  | .domain i j | .emptyDomain i j => (neg j,neg i)

/-- At a positive port the value must accept the pressure. At a negative
port every actual argument fitting the demand must accept the pressure.
The latter is deliberately not inclusion of arbitrary individual probes. -/
def HasPressure {n : Nat} (a : Assignment n) (u : Port n) (d : Demand) : Prop :=
  Fin.addCases (fun i => Accepts CastTable.empty (a .producer i) d)
    (fun i => ∀ p : MonoTy, Accepts CastTable.empty p (a .demand i) →
      Accepts CastTable.empty p d) u

@[simp] theorem pos_pressure {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand) :
    HasPressure a (pos i) d = Accepts CastTable.empty (a .producer i) d := by
  simp [HasPressure,pos,Fin.addCases_left]

@[simp] theorem neg_pressure {n : Nat} (a : Assignment n) (i : Fin n) (d : Demand) :
    HasPressure a (neg i) d = (∀ p : MonoTy, Accepts CastTable.empty p (a .demand i) →
      Accepts CastTable.empty p d) := by
  unfold HasPressure neg
  rw [Fin.addCases_right]

theorem link_carries {n : Nat} (a : Assignment n) (e : Link n) (d : Demand)
    (valid : e.fact.holds a) (there : HasPressure a e.edge.2 d) :
    HasPressure a e.edge.1 d := by
  cases e with
  | below i j =>
    simp only [Link.edge,pos_pressure] at there ⊢
    exact valid CastTable.empty d there
  | emptyBelow i j =>
    simp only [Link.edge,pos_pressure] at there ⊢
    exact valid d there
  | request i j =>
    simp only [Link.edge,pos_pressure,neg_pressure] at there ⊢
    exact there _ valid
  | cover i j =>
    simp only [Link.edge,pos_pressure,neg_pressure] at there ⊢
    exact fun p fits k q need => fits k q (valid CastTable.empty k q (there k q need))
  | domain i j =>
    simp only [Link.edge,neg_pressure] at there ⊢
    exact fun p fits => there p (domain_into_accepted p valid fits)
  | emptyDomain i j =>
    simp only [Link.edge,neg_pressure] at there ⊢
    exact fun p fits => there p (valid p fits)

/-- Closed incoming producer caps retain native full-cast subtyping on
value ports, and native empty-table acceptance on demand ports. -/
def HasSupply {n : Nat} (a : Assignment n) (u : Port n) (p : MonoTy) : Prop :=
  Fin.addCases (fun i => Subtype p (a .producer i))
    (fun i => Accepts CastTable.empty p (a .demand i)) u

@[simp] theorem pos_supply {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) :
    HasSupply a (pos i) p = Subtype p (a .producer i) := by
  simp [HasSupply,pos,Fin.addCases_left]

@[simp] theorem neg_supply {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) :
    HasSupply a (neg i) p = Accepts CastTable.empty p (a .demand i) := by
  unfold HasSupply neg
  rw [Fin.addCases_right]

structure Network (n : Nat) where
  edges : List (Link n)
  seed : Port n → List Demand
  supply : Port n → List MonoTy

/-- Compatibility is included as an ordinary cover edge, not an equality
between the two slot views. -/
def links {n : Nat} (s : Network n) : List (Link n) :=
  s.edges ++ (List.finRange n).map (fun i => .cover i i)

def arcs {n : Nat} (s : Network n) : List (Port n × Port n) :=
  (links s).map Link.edge

structure Model {n : Nat} (s : Network n) (a : Assignment n) : Prop where
  valid : ∀ e ∈ links s, e.fact.holds a
  seeds : ∀ u d, d ∈ s.seed u → HasPressure a u d
  caps : ∀ u p, p ∈ s.supply u → HasSupply a u p

def reached {n : Nat} (s : Network n) (u : Port n) : List Demand :=
  directNeeds (arcs s) s.seed u

def pressure {n : Nat} (s : Network n) (u : Port n) : Demand :=
  together (reached s u)

def candidate {n : Nat} (s : Network n) (u : Port n) : MonoTy :=
  canonicalLeast (pressure s u)

def solve {n : Nat} (s : Network n) : Assignment n
  | .producer,i => candidate s (pos i)
  | .demand,i => mirrorLeast (pressure s (neg i))

private theorem candidate_admits {n : Nat} (s : Network n) (u : Port n) (d : Demand)
    (mem : d ∈ reached s u) : Accepts CastTable.empty (candidate s u) d :=
  fun k q needed => (canonical_least (pressure s u)).1 k q (together_observes mem needed)

private theorem arc_orders {n : Nat} (s : Network n) {u v : Port n}
    (arc : (u,v) ∈ arcs s) :
    DemandContainment.Includes (candidate s v) (candidate s u) := by
  apply (canonical_least (pressure s v)).2
  apply together_accepts
  intro d seen
  obtain ⟨node,path,hard⟩ := (direct_needs_exact _ _ _ _).mp seen
  exact candidate_admits s u d ((direct_needs_exact _ _ _ _).mpr ⟨node,.step arc path,hard⟩)

private theorem arc_mem {n : Nat} (s : Network n) (e : Link n) (seen : e ∈ links s) :
    e.edge ∈ arcs s := List.mem_map.mpr ⟨e,seen,rfl⟩

private theorem solve_satisfies_links {n : Nat} (s : Network n) (e : Link n) (seen : e ∈ links s) :
    e.fact.holds (solve s) := by
  have inc := arc_orders s (arc_mem s e seen)
  cases e with
  | below i j =>
    exact FunctionOrder.subtype_of_probes inc
  | emptyBelow i j =>
    exact (FunctionOrder.subtype_of_probes inc) CastTable.empty
  | request i j =>
    exact fun k q needed => inc CastTable.empty k q ((least_has_exact_mirror _ _ _ _).mpr needed)
  | cover i j =>
    exact fun c k q needed => (least_has_exact_mirror _ _ _ _).mp (inc c k q needed)
  | domain i j =>
    have demandOrder (k : Nat) (q : Probe) (h : q.holdsAt CastTable.empty k (solve s .demand i)) :
        q.holdsAt CastTable.empty k (solve s .demand j) :=
      (least_has_exact_mirror _ _ _ _).mp
        (inc CastTable.empty k q ((least_has_exact_mirror _ _ _ _).mpr h))
    exact (ArrowOrderExact.subtype_iff _ _ .unit .unit).mp
      (FunctionOrder.arrow_domain .unit demandOrder) |>.1
  | emptyDomain i j =>
    exact fun p fits k q needed => fits k q
      ((least_has_exact_mirror _ _ _ _).mp (inc CastTable.empty k q
        ((least_has_exact_mirror _ _ _ _).mpr needed)))

private theorem solve_satisfies_seeds {n : Nat} (s : Network n) (u : Port n) (d : Demand)
    (present : d ∈ s.seed u) : HasPressure (solve s) u d := by
  have all := candidate_admits s u d ((direct_needs_exact _ _ _ _).mpr ⟨u,.reflexive u,present⟩)
  induction u using Fin.addCases with
  | left i => simpa only [HasPressure,Fin.addCases_left,solve,pos] using all
  | right i =>
    simp only [HasPressure,Fin.addCases_right]
    intro p fits k q seen
    have covers : Accepts CastTable.empty p (pressure s (neg i)) :=
      fun a b h => fits a b ((least_has_exact_mirror _ _ _ _).mp
        ((canonical_least (pressure s (neg i))).1 a b h))
    exact (canonical_least (pressure s (neg i))).2 p covers CastTable.empty k q (all k q seen)

private theorem supply_covers {n : Nat} (a : Assignment n) (u : Port n) (p : MonoTy) (d : Demand)
    (supplied : HasSupply a u p) (needed : HasPressure a u d) :
    Accepts CastTable.empty p d := by
  induction u using Fin.addCases with
  | left i =>
    simp only [HasSupply,HasPressure,Fin.addCases_left] at supplied needed
    exact supplied CastTable.empty d needed
  | right i =>
    simp only [HasSupply,HasPressure,Fin.addCases_right] at supplied needed
    exact needed p supplied

private theorem existing_forces_pressure {n : Nat} {s : Network n} {a : Assignment n}
    (m : Model s a) (u : Port n) (d : Demand) (member : d ∈ reached s u) :
    HasPressure a u d := by
  have carried : ∀ {v w}, DirectReaches (fun x y => (x,y) ∈ arcs s) v w →
      ∀ r ∈ s.seed w, HasPressure a v r := by
    intro v w path
    induction path with
    | reflexive i => exact m.seeds i
    | step edge _ ih =>
      intro r hard
      obtain ⟨l,member,same⟩ := List.mem_map.mp edge
      have yes := link_carries a l r (m.valid l member) (by rw [same]; exact ih r hard)
      rw [same] at yes
      exact yes
  obtain ⟨j,path,origin⟩ := (direct_needs_exact _ _ _ _).mp member
  exact carried path d origin

/-- One Boolean checks the caps for both polarities of the graph. -/
def check {n : Nat} (s : Network n) : Bool :=
  let state := directClosure (arcs s) s.seed
  (List.finRange (n+n)).all fun u =>
    let d := together (state.filterMap fun (v,x) => if v=u then some x else none)
    (s.supply u).all fun p => GroundCheck.accepts p (mirrorLeast d)

theorem solve_checked {n : Nat} (s : Network n) (ok : check s = true) :
    Model s (solve s) := by
  change ((List.finRange (n+n)).all fun u => (s.supply u).all fun p =>
    GroundCheck.accepts p (mirrorLeast (pressure s u))) = true at ok
  refine ⟨solve_satisfies_links s,solve_satisfies_seeds s,?_⟩
  intro u p member
  have passed := (GroundCheck.accepts_iff _ _).mp
    (List.all_eq_true.mp (List.all_eq_true.mp ok u (List.mem_finRange u)) p member)
  induction u using Fin.addCases with
  | left i =>
    simp only [HasSupply,Fin.addCases_left]
    exact (canonical_target_exact _ _).mpr passed
  | right i =>
    simp only [HasSupply,Fin.addCases_right]
    exact passed

private theorem solve_domain_seed {n : Nat} (s : Network n) (i : Fin n) (d : Demand)
    (present : d ∈ s.seed (neg i)) :
    ArrowOrderExact.DomainOrder d (solve s .demand i) := by
  have gets : Accepts CastTable.empty (candidate s (neg i)) d :=
    candidate_admits s _ d ((direct_needs_exact _ _ _ _).mpr ⟨_,.reflexive _,present⟩)
  have inc (k : Nat) (q : Probe) (held : q.holdsAt CastTable.empty k d) :
      q.holdsAt CastTable.empty k (solve s .demand i) :=
    (least_has_exact_mirror _ _ _ _).mp (gets k q held)
  exact ((ArrowOrderExact.subtype_iff _ _ .unit .unit).mp
    (FunctionOrder.arrow_domain .unit inc)).1

theorem check_exact {n : Nat} (s : Network n) :
    check s = true ↔ ∃ a : Assignment n, Model s a := by
  refine ⟨fun yes => ⟨solve s,solve_checked s yes⟩,?_⟩
  change (∃ a : Assignment n, Model s a) →
    ((List.finRange (n+n)).all fun u => (s.supply u).all fun p =>
      GroundCheck.accepts p (mirrorLeast (pressure s u))) = true
  simp only [List.all_eq_true,List.mem_finRange,true_implies,GroundCheck.accepts_iff]
  rintro ⟨a,m⟩ u p member
  have pressureFit : Accepts CastTable.empty p (pressure s u) := by
    apply together_accepts
    intro d present
    exact supply_covers a u p d (m.caps u p member) (existing_forces_pressure m u d present)
  intro k q h
  exact (canonical_least (pressure s u)).2 p pressureFit CastTable.empty k q
    ((least_has_exact_mirror _ _ _ _).mpr h)

#print axioms solve
#print axioms check
#print axioms check_exact

namespace Lower

/-- A reached provider at a positive vertex is required to pass every
empty-table demand passed by the value. At a negative vertex it must
itself be admitted. This is weaker than all-cast lower subtyping. -/
def WeakSupply {n : Nat} (a : Assignment n) (u : Port n) (p : MonoTy) : Prop :=
  ∀ d, HasPressure a u d → Accepts CastTable.empty p d

private theorem negative_supply {n : Nat} (a : Assignment n) (i : Fin n) (p : MonoTy) :
    WeakSupply a (neg i) p ↔ Accepts CastTable.empty p (a .demand i) := by
  change (∀ d, HasPressure a (neg i) d → Accepts CastTable.empty p d) ↔ _
  simp only [neg_pressure]
  exact ⟨fun h => h _ (fun _ k => k),fun h _ means => means p h⟩

private theorem supply_is_weak {n : Nat} (a : Assignment n) (u : Port n) (p : MonoTy)
    (native : HasSupply a u p) : WeakSupply a u p := by
  induction u using Fin.addCases with
  | left i =>
    rw [← show pos i = i.castAdd n from rfl, pos_supply] at native
    intro d forced
    rw [← show pos i = i.castAdd n from rfl, pos_pressure] at forced
    exact native CastTable.empty d forced
  | right i =>
    apply (negative_supply a i p).mpr
    change HasSupply a (neg i) p at native
    rwa [neg_supply] at native

private def reverseArcs {n : Nat} (s : Network n) : List (Port n × Port n) :=
  (links s).map fun e => (e.edge.2,e.edge.1)

private def bareArcs {n : Nat} (s : Network n) : List (Fin n × Fin n) :=
  (links s).filterMap fun | .below i j => some (j,i) | _ => none

private theorem strict_arc {n : Nat} (s : Network n) {i j : Fin n} (used : (j,i) ∈ bareArcs s) :
    Link.below i j ∈ links s := by
  obtain ⟨e,seen,parse⟩ := List.mem_filterMap.mp used
  cases e <;> simp at parse
  obtain ⟨rfl,rfl⟩ := parse
  exact seen

private theorem lift_strict {n : Nat} (s : Network n) {u v : Fin n}
    (path : DirectReaches (fun x y => (x,y) ∈ bareArcs s) u v) :
    DirectReaches (fun x y => (x,y) ∈ reverseArcs s) (pos u) (pos v) := by
  induction path with
  | reflexive i => exact .reflexive (pos i)
  | @step i j k e _ ih =>
    exact .step (List.mem_map.mpr ⟨.below j i,strict_arc s e,rfl⟩) ih

private theorem concat_paths {n : Nat} {E : Fin n → Fin n → Prop} {i j k : Fin n}
    (first : DirectReaches E i j) (second : DirectReaches E j k) : DirectReaches E i k := by
  induction first with
  | reflexive _ => exact second
  | step edge _ ih => exact .step edge (ih second)

/-- Two reachability tables use the existing finite worklist. Nominals
are just indices in these tables, never observations of source values. -/
def indexTable {n : Nat} (edges : List (Fin n × Fin n)) : List (Fin n × Demand) :=
  directClosure edges (fun i => [.nominal i.val])

def retainIndices {n : Nat} (table : List (Fin n × Demand)) (i : Fin n) : List (Fin n) :=
  (List.finRange n).filter fun j => relayMarkerPresent table i (.nominal j.val)

private theorem indices_exact {n : Nat} (edges : List (Fin n × Fin n)) (i j : Fin n) :
    j ∈ retainIndices (indexTable edges) i ↔ DirectReaches (fun a b => (a,b) ∈ edges) i j := by
  rw [retainIndices,List.mem_filter,relay_marker_present_exact]
  simp only [List.mem_finRange,true_and]
  have move : (i,.nominal j.val) ∈ indexTable edges ↔
      Ty.nominal j.val ∈ directNeeds edges (fun k => [.nominal k.val]) i := by
    constructor
    · intro seen
      exact List.mem_filterMap.mpr ⟨(i,.nominal j.val),seen,by simp⟩
    · intro seen
      obtain ⟨⟨u,v⟩,used,eq⟩ := List.mem_filterMap.mp seen
      by_cases hit : u=i
      · subst u
        simp at eq
        subst v
        exact used
      · simp [hit] at eq
  rw [move,direct_needs_exact]
  constructor
  · rintro ⟨k,path,code⟩
    have eq : j = k := Fin.ext (Ty.nominal.inj (List.mem_singleton.mp code))
    rwa [eq]
  · intro path
    exact ⟨j,path,List.mem_singleton_self _⟩

def allLower {n : Nat} (s : Network n) (state : List (Port n × Demand))
    (u : Port n) : List MonoTy :=
  (retainIndices state u).flatMap s.supply

def strictLower {n : Nat} (s : Network n) (state : List (Fin n × Demand))
    (i : Fin n) : List MonoTy :=
  (retainIndices state i).flatMap fun j => s.supply (pos j)

def coverOrigins {n : Nat} (s : Network n) (j : Fin n) : List (Fin n) :=
  (links s).filterMap fun
    | .cover k i => if i=j then some k else none
    | _ => none

private theorem cover_origins_exact {n : Nat} (s : Network n) (j k : Fin n) :
    k ∈ coverOrigins s j ↔ Link.cover k j ∈ links s := by
  constructor
  · intro hit
    obtain ⟨e,seen,found⟩ := List.mem_filterMap.mp hit
    cases e <;> simp at found
    rename_i exactK exactJ
    by_cases eq : exactJ=j
    · subst exactJ
      simp at found
      subst exactK
      exact seen
    · simp [eq] at found
  · intro used
    exact List.mem_filterMap.mpr ⟨.cover k j,used,by simp⟩

def raisedAt {n : Nat} (s : Network n) (strict : List (Fin n × Demand)) (i : Fin n) :
    List (Fin n) :=
  (retainIndices strict i).flatMap (coverOrigins s)

def Components {n : Nat} (s : Network n) (raw : List (Port n × Demand))
    (strict : List (Fin n × Demand)) (i : Fin n) : List MonoTy :=
  strictLower s strict i ++ (raisedAt s strict i).map
    (fun j => signedCutBridge (allLower s raw (neg j)))

def destination {n : Nat} (s : Network n) (raw : List (Port n × Demand))
    (strict : List (Fin n × Demand)) : Assignment n
  | .producer,i => joinLower (Components s raw strict i)
  | .demand,i => signedCutDemand (allLower s raw (neg i))

def construct {n : Nat} (s : Network n) : Assignment n :=
  destination s (indexTable (reverseArcs s)) (indexTable (bareArcs s))

private theorem all_lower_exact {n : Nat} (s : Network n) (u : Port n) (p : MonoTy) :
    p ∈ allLower s (indexTable (reverseArcs s)) u ↔
      ∃ v, DirectReaches (fun x y => (x,y) ∈ reverseArcs s) u v ∧ p ∈ s.supply v := by
  exact (List.mem_flatMap).trans (exists_congr fun v => and_congr (indices_exact _ _ _) Iff.rfl)

private theorem strict_lower_exact {n : Nat} (s : Network n) (i : Fin n) (p : MonoTy) :
    p ∈ strictLower s (indexTable (bareArcs s)) i ↔
      ∃ j, DirectReaches (fun x y => (x,y) ∈ bareArcs s) i j ∧ p ∈ s.supply (pos j) := by
  exact (List.mem_flatMap).trans (exists_congr fun j => and_congr (indices_exact _ _ _) Iff.rfl)

private theorem raised_exact {n : Nat} (s : Network n) (i k : Fin n) :
    k ∈ raisedAt s (indexTable (bareArcs s)) i ↔
      ∃ j, DirectReaches (fun x y => (x,y) ∈ bareArcs s) i j ∧ Link.cover k j ∈ links s := by
  exact (List.mem_flatMap).trans (exists_congr fun j => and_congr (indices_exact _ _ _)
    (cover_origins_exact _ _ _))

private theorem raw_inclusion {n : Nat} (s : Network n) {u v : Port n}
    (path : DirectReaches (fun x y => (x,y) ∈ reverseArcs s) u v)
    {p : MonoTy} (member : p ∈ allLower s (indexTable (reverseArcs s)) v) :
    p ∈ allLower s (indexTable (reverseArcs s)) u := by
  obtain ⟨src,rest,seed⟩ := (all_lower_exact s _ _).mp member
  exact (all_lower_exact s _ _).mpr ⟨src,concat_paths path rest,seed⟩

private theorem direct_in_raw {n : Nat} (s : Network n) (i : Fin n) {p : MonoTy}
    (mem : p ∈ strictLower s (indexTable (bareArcs s)) i) :
    p ∈ allLower s (indexTable (reverseArcs s)) (pos i) := by
  obtain ⟨j,path,seed⟩ := (strict_lower_exact _ _ _).mp mem
  exact (all_lower_exact _ _ _).mpr ⟨pos j,lift_strict _ path,seed⟩

private theorem reflected_in_raw {n : Nat} (s : Network n) (i j : Fin n)
    (used : j ∈ raisedAt s (indexTable (bareArcs s)) i) :
    DirectReaches (fun a b => (a,b) ∈ reverseArcs s) (pos i) (neg j) := by
  obtain ⟨k,path,cover⟩ := (raised_exact _ _ _).mp used
  exact concat_paths (lift_strict _ path)
    (.step (List.mem_map.mpr ⟨.cover j k,cover,rfl⟩) (.reflexive _))

private theorem native_arc {n : Nat} (s : Network n) (e : Link n) (used : e ∈ links s) :
    (e.edge.2,e.edge.1) ∈ reverseArcs s := List.mem_map.mpr ⟨e,used,rfl⟩

private theorem raw_forced {n : Nat} {s : Network n} {a : Assignment n} (m : Model s a)
    (u : Port n) (p : MonoTy) (used : p ∈ allLower s (indexTable (reverseArcs s)) u) :
    WeakSupply a u p := by
  have path (v w : Port n) (walk : DirectReaches (fun x y => (x,y) ∈ reverseArcs s) v w) :
      WeakSupply a w p → WeakSupply a v p := by
    induction walk with
    | reflexive _ => exact id
    | @step i j k hit tail ih =>
      intro start d pressure
      obtain ⟨e,seen,read⟩ := List.mem_map.mp hit
      have toV : e.edge.2 = i := congrArg Prod.fst read
      have fromV : e.edge.1 = j := congrArg Prod.snd read
      have p2 : HasPressure a e.edge.2 d := by simpa only [toV] using pressure
      have p1 := link_carries a e d (m.valid e seen) p2
      exact ih start d (by simpa only [fromV] using p1)
  obtain ⟨v,walk,seed⟩ := (all_lower_exact _ _ _).mp used
  exact path u v walk (supply_is_weak _ _ _ (m.caps _ _ seed))


private theorem strict_forced {n : Nat} {s : Network n} {a : Assignment n} (m : Model s a)
    {i j : Fin n} (walk : DirectReaches (fun x y => (x,y) ∈ bareArcs s) i j) :
    Subtype (a .producer j) (a .producer i) := by
  induction walk with
  | reflexive _ => exact Order.subtype_refl _
  | step hit _ ih => exact Order.subtype_trans ih (m.valid _ (strict_arc _ hit))

private theorem least_builder {n : Nat} {s : Network n} {a : Assignment n} (m : Model s a)
    (i : Fin n) :
    Subtype (construct s .producer i) (a .producer i) := by
  apply (join_subtype_exact _ _).mpr
  intro p mem
  rcases List.mem_append.mp mem with direct | via
  · obtain ⟨j,walk,lower⟩ := (strict_lower_exact _ _ _).mp direct
    have cap := m.caps (pos j) p lower
    rw [pos_supply] at cap
    exact Order.subtype_trans cap (strict_forced m walk)
  · obtain ⟨k,used,rfl⟩ := List.mem_map.mp via
    obtain ⟨j,walk,cover⟩ := (raised_exact _ _ _).mp used
    have lowerBound := signed_cut_bridge_below
      (allLower s (indexTable (reverseArcs s)) (neg k)) (a .producer j) (a .demand k)
      (fun r seed => (negative_supply _ _ _).mp (raw_forced m _ _ seed))
      (m.valid _ cover)
    exact Order.subtype_trans lowerBound (strict_forced m walk)

private theorem greatest_demand {n : Nat} (s : Network n) (i : Fin n) (d : Demand)
    (all : ∀ p ∈ allLower s (indexTable (reverseArcs s)) (neg i),
      Accepts CastTable.empty p d) :
    ∀ c k q, Probe.holdsAt c k d q → Probe.holdsAt c k (construct s .demand i) q := by
  let xs := allLower s (indexTable (reverseArcs s)) (neg i)
  exact (canonical_greatest (joinLower xs)).2 d ((join_lower_exact xs d).mpr all)

theorem extremal {n : Nat} {s : Network n} {a : Assignment n} (m : Model s a) :
    (∀ i, Subtype (construct s .producer i) (a .producer i)) ∧
      (∀ i c k q, Probe.holdsAt c k (a .demand i) q → Probe.holdsAt c k (construct s .demand i) q) := by
  refine ⟨least_builder m,?_⟩
  intro i
  exact greatest_demand _ _ _ (fun p inSupply =>
    (negative_supply _ _ _).mp (raw_forced m _ _ inSupply))

private theorem every_to_join {xs : List MonoTy} {p : MonoTy} (has : p ∈ xs)
    (c : CastTable) (k : Nat) (q : Probe)
    (read : Probe.holdsAt c k (joinLower xs) q) : Probe.holdsAt c k p q := by
  induction xs with
  | nil => exact False.elim ((List.not_mem_nil has))
  | cons x rest ih =>
    have facts := (DemandContainment.union_probe c k q x (joinLower rest)).mp read
    rcases List.mem_cons.mp has with rfl | mem
    · exact facts.1
    · exact ih mem facts.2

private theorem admitted_seed {n : Nat} (s : Network n) (i : Fin n) (p : MonoTy)
    (mem : p ∈ allLower s (indexTable (reverseArcs s)) (neg i)) :
    Accepts CastTable.empty p (construct s .demand i) := by
  let xs := allLower s (indexTable (reverseArcs s)) (neg i)
  exact (join_lower_exact xs (signedCutDemand xs)).mp (canonical_greatest (joinLower xs)).1 p mem

/-- The lower producers reaching the demand slot; these are data from the
native finite worklist, not candidate assignments. -/
def domainSupplies {n : Nat} (s : Network n) (i : Fin n) : List MonoTy :=
  allLower s (indexTable (reverseArcs s)) (neg i)

theorem domain_construct_rewrite {n : Nat} (s : Network n) (i : Fin n) (d : Demand) :
    ArrowOrderExact.DomainOrder d (construct s .demand i) ↔
      ∀ p ∈ domainSupplies s i, Accepts CastTable.empty p d := by
  constructor
  · intro order p reached
    have compare : Subtype (.arrow d .unit) (.arrow (construct s .demand i) .unit) :=
      (ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨order,Order.subtype_refl _⟩
    exact FunctionOrder.sub_arrow_accepts_argument compare (admitted_seed s i p reached)
  · intro every
    have more := greatest_demand s i d every
    have mono : Subtype (.arrow d .unit) (.arrow (construct s .demand i) .unit) :=
      FunctionOrder.arrow_domain .unit (fun k q => more CastTable.empty k q)
    exact ((ArrowOrderExact.subtype_iff _ _ _ _).mp mono).1

theorem model_supplies_admitted {n : Nat} {s : Network n} {a : Assignment n}
    (m : Model s a) (i : Fin n) (p : MonoTy) (hit : p ∈ domainSupplies s i) :
    Accepts CastTable.empty p (a .demand i) :=
  (negative_supply _ _ _).mp (raw_forced m _ _ hit)

private theorem base_components {n : Nat} (s : Network n) (i : Fin n) {p : MonoTy}
    (mem : p ∈ strictLower s (indexTable (bareArcs s)) i) :
    p ∈ Components s (indexTable (reverseArcs s)) (indexTable (bareArcs s)) i :=
  List.mem_append_left _ mem

private theorem bridge_components {n : Nat} (s : Network n) (i j : Fin n)
    (via : j ∈ raisedAt s (indexTable (bareArcs s)) i) :
    signedCutBridge (allLower s (indexTable (reverseArcs s)) (neg j)) ∈
      Components s (indexTable (reverseArcs s)) (indexTable (bareArcs s)) i :=
  List.mem_append_right _ (List.mem_map.mpr ⟨j,via,rfl⟩)

private theorem strict_flows {n : Nat} (s : Network n) (i j : Fin n) (e : Link.below i j ∈ links s)
    {p : MonoTy} (old : p ∈ Components s (indexTable (reverseArcs s)) (indexTable (bareArcs s)) i) :
    p ∈ Components s (indexTable (reverseArcs s)) (indexTable (bareArcs s)) j := by
  have arc : (j,i) ∈ bareArcs s := List.mem_filterMap.mpr ⟨.below i j,e,rfl⟩
  rcases List.mem_append.mp old with direct | bridged
  · apply base_components s j
    obtain ⟨k,path,yes⟩ := (strict_lower_exact _ _ _).mp direct
    exact (strict_lower_exact _ _ _).mpr ⟨k,.step arc path,yes⟩
  · obtain ⟨d,inGroup,rfl⟩ := List.mem_map.mp bridged
    apply bridge_components s j d
    obtain ⟨k,path,cover⟩ := (raised_exact _ _ _).mp inGroup
    exact (raised_exact _ _ _).mpr ⟨k,.step arc path,cover⟩

private theorem forward_request {n : Nat} (s : Network n) (i j : Fin n) (e : Link.request i j ∈ links s) :
    Accepts CastTable.empty (construct s .producer i) (construct s .demand j) := by
  apply (join_lower_exact _ _).mpr
  intro p mem
  have forward : DirectReaches (fun x y => (x,y) ∈ reverseArcs s) (neg j) (pos i) :=
    .step (native_arc s _ e) (.reflexive _)
  rcases List.mem_append.mp mem with direct | via
  · exact admitted_seed s j _ (raw_inclusion s forward (direct_in_raw s i direct))
  · obtain ⟨k,used,rfl⟩ := List.mem_map.mp via
    apply (signed_cut_bridge_accepts _ _).mpr
    intro v source
    exact admitted_seed s j _ (raw_inclusion s (concat_paths forward (reflected_in_raw s i k used)) source)

private theorem forward_cover {n : Nat} (s : Network n) (i j : Fin n) (e : Link.cover i j ∈ links s) :
    ObsCoherent (construct s .demand i) (construct s .producer j) := by
  have reflected := bridge_components s j i ((raised_exact s j i).mpr ⟨j,.reflexive j,e⟩)
  exact fun c k q see =>
    (signed_cut_bridge_is_paired _ c k q).mp (every_to_join reflected c k q see)

private theorem forward_domain_observations {n : Nat} (s : Network n) (i j : Fin n)
    (edge : (neg i,neg j) ∈ reverseArcs s) :
    ∀ c k q, Probe.holdsAt c k (construct s .demand i) q →
      Probe.holdsAt c k (construct s .demand j) q := by
  exact greatest_demand s j _
    (fun p mem => admitted_seed s i p (raw_inclusion s (.step edge (.reflexive _)) mem))

def Link.nativeLower {n : Nat} : Link n → Bool
  | .emptyBelow _ _ => false
  | _ => true

private theorem native_row {n : Nat} (s : Network n) (e : Link n)
    (inLinks : e ∈ links s) (native : Link.nativeLower e = true) :
    e.fact.holds (construct s) := by
  cases e with
  | below i j =>
    apply (join_subtype_exact _ _).mpr
    intro p seen
    have inside := strict_flows s i j inLinks seen
    exact ((join_subtype_exact _ _).mp (Order.subtype_refl _)) p inside
  | emptyBelow i j => contradiction
  | request i j => exact forward_request s i j inLinks
  | cover i j => exact forward_cover s i j inLinks
  | domain i j =>
    exact ((ArrowOrderExact.subtype_iff _ _ .unit .unit).mp
      (FunctionOrder.arrow_domain .unit (forward_domain_observations s i j (native_arc s _ inLinks) CastTable.empty))).1
  | emptyDomain i j =>
    exact fun p fits k q needed =>
      fits k q (forward_domain_observations s i j (native_arc s _ inLinks) _ _ _ needed)

private theorem caps_constructed {n : Nat} (s : Network n) (u : Port n) (p : MonoTy)
    (has : p ∈ s.supply u) : HasSupply (construct s) u p := by
  induction u using Fin.addCases with
  | left i =>
    change HasSupply (construct s) (pos i) p
    rw [pos_supply]
    have base := base_components s i ((strict_lower_exact s i p).mpr ⟨i,.reflexive i,has⟩)
    exact ((join_subtype_exact _ _).mp (Order.subtype_refl _)) p base
  | right i =>
    change HasSupply (construct s) (neg i) p
    rw [neg_supply]
    exact admitted_seed s i p ((all_lower_exact s _ _).mpr ⟨neg i,.reflexive _,has⟩)

private theorem seeds_monotone {n : Nat} (s : Network n) (a : Assignment n)
    (small : ∀ i, Subtype (construct s .producer i) (a .producer i))
    (large : ∀ i c k q, Probe.holdsAt c k (a .demand i) q →
      Probe.holdsAt c k (construct s .demand i) q)
    (u : Port n) (d : Demand) (need : HasPressure a u d) :
    HasPressure (construct s) u d := by
  induction u using Fin.addCases with
  | left i =>
    change HasPressure a (pos i) d at need
    change HasPressure (construct s) (pos i) d
    rw [pos_pressure] at need ⊢
    exact small i CastTable.empty d need
  | right i =>
    change HasPressure a (neg i) d at need
    change HasPressure (construct s) (neg i) d
    rw [neg_pressure] at need ⊢
    exact fun p fits => need p (fun k q must => fits k q (large i _ _ _ must))

theorem construct_exact {n : Nat} (s : Network n)
    (native : ∀ e ∈ links s, Link.nativeLower e = true) :
    Model s (construct s) ↔ ∃ a : Assignment n, Model s a := by
  constructor
  · intro model
    exact ⟨_,model⟩
  · rintro ⟨a,model⟩
    have ⟨small,large⟩ := extremal model
    exact ⟨fun e seen => native_row s e seen (native e seen),
      fun u d seen => seeds_monotone s a small large u d (model.seeds u d seen),
      caps_constructed s⟩

#print axioms construct
#print axioms extremal
#print axioms construct_exact


/-- Closed-sided constraints monotone in the two extremal directions.
In particular a closed producer ceiling may contain arbitrary unions,
arrows and records rather than being representable by one demand. -/
inductive SideCondition (n : Nat) where
  | upper (i : Fin n) (target : MonoTy)
  | domain (source : Demand) (i : Fin n)
  | cover (i : Fin n) (source : MonoTy)

def SideCondition.holds {n : Nat} (a : Assignment n) : SideCondition n → Prop
  | .upper i q => Subtype (a .producer i) q
  | .domain d i => ArrowOrderExact.DomainOrder d (a .demand i)
  | .cover i p => ObsCoherent (a .demand i) p

private theorem side_monotone {n : Nat} (s : Network n) (a : Assignment n)
    (small : ∀ i, Subtype (construct s .producer i) (a .producer i))
    (large : ∀ i c k q, Probe.holdsAt c k (a .demand i) q →
      Probe.holdsAt c k (construct s .demand i) q)
    (f : SideCondition n) (known : f.holds a) :
    f.holds (construct s) := by
  cases f with
  | upper i q => exact Order.subtype_trans (small i) known
  | domain d i =>
    have first : Subtype (.arrow d .unit) (.arrow (a .demand i) .unit) :=
      (ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨known,Order.subtype_refl _⟩
    exact ((ArrowOrderExact.subtype_iff _ _ _ _).mp (Order.subtype_trans first
      (FunctionOrder.arrow_domain .unit (large i CastTable.empty)))).1
  | cover i p => exact fun c k q seen => large i c k q (known c k q seen)


def SideCondition.check {n : Nat} (a : Assignment n) : SideCondition n → Bool
  | .upper i q => Yulang.Goal.ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.checkFast (a .producer i) q
  | .domain d i => Yulang.Goal.ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.checkFast (.arrow d .unit) (.arrow (a .demand i) .unit)
  | .cover i p => FiniteTypeSyntax.ClosedPaired.check (a .demand i) p

private theorem side_check_exact {n : Nat} (a : Assignment n) (f : SideCondition n) :
    f.check a = true ↔ f.holds a := by
  cases f with
  | upper i q => exact Yulang.Goal.ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.check_fast_exact _ _
  | domain d i =>
    exact (Yulang.Goal.ProjectionGraph.SignedPaths.ClosedCastPlan.SparseSeparation.check_fast_exact _ _).trans ((ArrowOrderExact.subtype_iff _ _ _ _).trans
      ⟨And.left,fun h => ⟨h,Order.subtype_refl _⟩⟩)
  | cover i p => exact FiniteTypeSyntax.ClosedPaired.check_exact _ _

def checkPressure {n : Nat} (a : Assignment n) (u : Port n) (d : Demand) : Bool :=
  Fin.addCases (fun i => GroundCheck.accepts (a .producer i) d)
    (fun i => GroundCheck.accepts (canonicalLeast (a .demand i)) d) u

private theorem pressure_check_exact {n : Nat} (a : Assignment n) (u : Port n) (d : Demand) :
    checkPressure a u d = true ↔ HasPressure a u d := by
  unfold checkPressure HasPressure
  induction u using Fin.addCases with
  | left i => simpa only [Fin.addCases_left] using GroundCheck.accepts_iff (a .producer i) d
  | right i =>
    simp only [Fin.addCases_right,GroundCheck.accepts_iff]
    constructor
    · intro h p accepted k q need
      exact (canonical_least (a .demand i)).2 p accepted CastTable.empty k q (h k q need)
    · intro h
      exact h _ (canonical_least _).1

def nativeOnly {n : Nat} (s : Network n) : Bool :=
  (links s).all Link.nativeLower

theorem native_only_exact {n : Nat} (s : Network n) :
    nativeOnly s = true ↔ ∀ e ∈ links s, Link.nativeLower e = true :=
  List.all_eq_true

/-- Uniform checks of the extremal assignment are complete here, not a
search through candidate types. Every side condition transfers from
any old model to the uniquely constructed pair in the indicated orders. -/
def check {n : Nat} (s : Network n) (side : List (SideCondition n)) : Bool :=
  let a := construct s
  ((List.finRange (n+n)).all fun u => (s.seed u).all (checkPressure a u)) &&
    side.all (SideCondition.check a)

theorem check_exact {n : Nat} (s : Network n) (side : List (SideCondition n))
    (native : nativeOnly s = true) :
    check s side = true ↔ ∃ a : Assignment n, Model s a ∧ ∀ f ∈ side, f.holds a := by
  simp only [check,Bool.and_eq_true_iff,List.all_eq_true,List.mem_finRange,true_implies,
    pressure_check_exact,side_check_exact]
  constructor
  · rintro ⟨needs,others⟩
    exact ⟨construct s,⟨fun e seen => native_row s e seen ((native_only_exact _).mp native e seen),
      needs,caps_constructed s⟩,others⟩
  · rintro ⟨a,model,others⟩
    have ⟨small,large⟩ := extremal model
    exact ⟨fun u d seen => seeds_monotone s a small large u d (model.seeds u d seen),
      fun f seen => side_monotone s a small large f (others f seen)⟩

#print axioms check
#print axioms check_exact

end Lower

end SignedPressure

namespace SignedPressure

private inductive Clause (n : Nat) where
  | edge (e : Link n)
  | seed (u : Port n) (d : Demand)
  | domainSeed (i : Fin n) (d : Demand)
  | cap (u : Port n) (p : MonoTy)
  | fixed (answer : Bool)

private def Clause.holds {n : Nat} (a : Assignment n) : Clause n → Prop
  | .edge e => e.fact.holds a
  | .seed u d => HasPressure a u d
  | .domainSeed i d => ArrowOrderExact.DomainOrder d (a .demand i)
  | .cap u p => HasSupply a u p
  | .fixed b => b = true

private def initial {n : Nat} : Clause n → Option (Port n × Demand)
  | .seed u d => some (u,d)
  | .domainSeed i d => some (neg i,d)
  | _ => none

private def limiting {n : Nat} : Clause n → Option (Port n × MonoTy)
  | .cap u p => some (u,p)
  | _ => none

private def linking {n : Nat} : Clause n → Option (Link n)
  | .edge e => some e
  | _ => none

private def atPort {n : Nat} {α : Type} (rows : List (Clause n))
    (f : Clause n → Option (Port n × α)) (u : Port n) : List α :=
  rows.filterMap fun c => (f c).bind fun (v,x) => if v=u then some x else none

private theorem at_port_exact {n : Nat} {α : Type} (rows : List (Clause n))
    (f : Clause n → Option (Port n × α)) (u : Port n) (x : α) :
    x ∈ atPort rows f u ↔ ∃ c ∈ rows, f c = some (u,x) := by
  constructor
  · intro member
    obtain ⟨c,used,compiled⟩ := List.mem_filterMap.mp member
    cases read : f c with
    | none => simp [read] at compiled
    | some pair =>
      obtain ⟨v,y⟩ := pair
      by_cases same : v=u
      · subst v
        have matchVal : y=x := by simpa [read] using compiled
        subst y
        exact ⟨c,used,read⟩
      · simp [read,same] at compiled
  · rintro ⟨c,used,read⟩
    exact List.mem_filterMap.mpr ⟨c,used,by simp [read]⟩

private def network {n : Nat} (rows : List (Clause n)) : Network n :=
  ⟨rows.filterMap linking,atPort rows initial,atPort rows limiting⟩

private def fixedOkay {n : Nat} (rows : List (Clause n)) : Bool :=
  rows.all fun | .fixed b => b | _ => true

private theorem typed_network_forward {n : Nat} (rows : List (Clause n)) (a : Assignment n)
    (input : Intro.Compatible a ∧ ∀ g ∈ rows, g.holds a) :
    fixedOkay rows = true ∧ Model (network rows) a := by
  obtain ⟨coherent,valid⟩ := input
  refine ⟨?_,⟨?_,?_,?_⟩⟩
  · apply List.all_eq_true.mpr
    intro c seen
    cases c <;> first | rfl | exact valid _ seen
  · intro e seen
    rcases List.mem_append.mp seen with input | automatic
    · obtain ⟨c,mem,read⟩ := List.mem_filterMap.mp input
      cases c <;> simp [linking] at read
      subst e
      exact valid _ mem
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp automatic
      exact coherent i
  · intro u d mem
    obtain ⟨c,seen,read⟩ := (at_port_exact _ _ _ _).mp mem
    cases c <;> simp [initial] at read
    · obtain ⟨rfl,rfl⟩ := read
      exact valid _ seen
    · obtain ⟨rfl,rfl⟩ := read
      rw [neg_pressure]
      exact fun p fits => domain_into_accepted p (valid _ seen) fits
  · intro u p mem
    obtain ⟨c,seen,read⟩ := (at_port_exact _ _ _ _).mp mem
    cases c <;> simp [limiting] at read
    obtain ⟨rfl,rfl⟩ := read
    exact valid _ seen

/-- A native all-cast domain seed is reconstructed in the canonical
assignment by probe inclusion. Only its necessary acceptance consequence
is propagated in arbitrary assignments. -/
private theorem typed_network_solved {n : Nat} (rows : List (Clause n))
    (global : fixedOkay rows = true) (ok : check (network rows) = true) :
    Intro.Compatible (solve (network rows)) ∧ ∀ g ∈ rows, g.holds (solve (network rows)) := by
  have m := solve_checked _ ok
  refine ⟨?_,?_⟩
  · intro i
    exact m.valid (.cover i i) (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · intro c seen
    cases c with
    | fixed b => exact List.all_eq_true.mp global _ seen
    | edge e => exact m.valid e (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,seen,rfl⟩))
    | seed u d => exact m.seeds u d ((at_port_exact _ _ _ _).mpr ⟨_,seen,rfl⟩)
    | domainSeed i d => exact solve_domain_seed _ i d ((at_port_exact _ _ _ _).mpr ⟨_,seen,rfl⟩)
    | cap u p => exact m.caps u p ((at_port_exact _ _ _ _).mpr ⟨_,seen,rfl⟩)

private def adaptRead {n : Nat} : ReadClosedRow n → Option (Clause n)
  | .incoming i p => some (.cap (neg i) p)
  | .required i d => some (.seed (pos i) d)
  | .acceptsEdge i j => some (.edge (.request i j))
  | .orderEdge i j => some (.edge (.below i j))
  | .closedCheck b => some (.fixed b)
  | .atomUpper i t => (BoundlessLet.read t.ty).map (fun a => .seed (pos i) (a.toTy .demand))

private theorem adapt_read_exact {n : Nat} (a : Assignment n) (r : ReadClosedRow n)
    (c : Clause n) (read : adaptRead r = some c) : c.holds a ↔ r.holds a := by
  cases r with
  | incoming i p =>
    simp [adaptRead] at read
    subst c
    exact Iff.of_eq (neg_supply a i p)
  | required i d =>
    simp [adaptRead] at read
    subst c
    exact Iff.of_eq (pos_pressure a i d)
  | acceptsEdge i j => cases read; rfl
  | orderEdge i j => cases read; rfl
  | closedCheck b => cases read; rfl
  | atomUpper i t =>
    cases known : BoundlessLet.read t.ty with
    | none => simp [adaptRead,known] at read
    | some ann =>
      have eq : Clause.seed (pos i) (ann.toTy .demand) = c := by simpa [adaptRead,known] using read
      subst c
      change HasPressure a (pos i) (ann.toTy .demand) ↔ Subtype (a .producer i) t.ty
      rw [pos_pressure,← BoundlessLet.reads_exact _ _ known]
      exact (subtype_to_rigid_iff _ _).symm

private def additionalBound {n : Nat} : Bound (Fin n) → Option (Clause n)
  | .subtype p (.param i) => (CloseWrittenType.close p).map (Clause.cap (pos i))
  | _ => none

private theorem additional_bound_exact {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (c : Clause n) (read : additionalBound b = some c) : c.holds a ↔ Apply.Holds a b := by
  unfold additionalBound at read
  split at read
  · rename_i p i
    cases closed : CloseWrittenType.close p with
    | none => simp [closed] at read
    | some P =>
      have eq : Clause.cap (pos i) P = c := by simpa [closed] using read
      subst c
      change HasSupply a (pos i) P ↔ Subtype (p.subst a) (a .producer i)
      rw [pos_supply,CloseWrittenType.closed_subst _ _ closed a]
  · contradiction

private def readBound {n : Nat} (b : Bound (Fin n)) : Option (Clause n) :=
  match (readClosedRow b).bind adaptRead with
  | some c => some c
  | none => additionalBound b

private theorem read_bound_exact {n : Nat} (a : Assignment n) (b : Bound (Fin n))
    (c : Clause n) (read : readBound b = some c) : c.holds a ↔ Apply.Holds a b := by
  unfold readBound at read
  split at read
  · rename_i chosen decoded
    cases read
    cases found : readClosedRow b with
    | none => simp [found] at decoded
    | some row =>
      exact (adapt_read_exact a row _ (by simpa [found] using decoded)).trans
        (read_closed_row_exact a b row found)
  · exact additional_bound_exact a b c read

private def pairLink {n : Nat} {p q : Polarity}
    (l : Link n → Clause n) (make : Fin n → Fin n → Link n)
    (a : Ty (Fin n) p) (b : Ty (Fin n) q) : Option (Clause n) := do
  let i ← slotName a
  let j ← slotName b
  some (l (make i j))

private theorem pair_link_exact {n : Nat} {p q : Polarity}
    (make : Fin n → Fin n → Link n) (a : Ty (Fin n) p) (b : Ty (Fin n) q) (c : Clause n)
    (read : pairLink Clause.edge make a b = some c) :
    ∃ i j, a = .param i ∧ b = .param j ∧ c = .edge (make i j) := by
  cases left : slotName a <;> cases right : slotName b <;> simp [pairLink,left,right] at read
  exact ⟨_,_,slot_name_exact left,slot_name_exact right,read.symm⟩

private theorem domain_plan_exact {n : Nat} (a : Assignment n) (l r : Ty (Fin n) .demand)
    (rows : List (Bound (Fin n))) (read : GraphArrowDomain.requirements l r = some rows) :
    ArrowOrderExact.DomainOrder (l.subst a) (r.subst a) ↔ ∀ b ∈ rows, Apply.Holds a b := by
  have sub := GraphArrowDomain.split_exact a l r .unit .unit rows read
  constructor
  · intro h b used
    exact sub.mp ((ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨h,Order.subtype_refl _⟩)
      b (List.mem_cons_of_mem _ used)
  · intro all
    have h : Apply.Holds a (.subtype (.arrow l .unit) (.arrow r .unit)) := by
      apply sub.mpr
      intro row hit
      rcases List.mem_cons.mp hit with rfl | used
      · exact Order.subtype_refl _
      · exact all _ used
    exact ((ArrowOrderExact.subtype_iff _ _ _ _).mp h).1

private def readDomainPlan {n : Nat} (l r : Ty (Fin n) .demand) : Option (Clause n) := do
  let bounds ← GraphArrowDomain.requirements l r
  match bounds with
  | [] => some (.fixed true)
  | [b] => readBound b
  | _ => none

private theorem read_domain_plan_exact {n : Nat} (a : Assignment n) (l r : Ty (Fin n) .demand)
    (c : Clause n) (read : readDomainPlan l r = some c) :
    c.holds a ↔ ArrowOrderExact.DomainOrder (l.subst a) (r.subst a) := by
  cases got : GraphArrowDomain.requirements l r with
  | none => simp [readDomainPlan,got] at read
  | some rows =>
    rw [domain_plan_exact a l r rows got]
    cases rows with
    | nil =>
      simp [readDomainPlan,got] at read
      subst c
      simp [Clause.holds]
    | cons b bs =>
      cases bs with
      | nil =>
        have hit : readBound b = some c := by simpa [readDomainPlan,got] using read
        simpa using read_bound_exact a b c hit
      | cons e es => simp [readDomainPlan,got] at read

private def readDomainSeed {n : Nat} (l r : Ty (Fin n) .demand) : Option (Clause n) := do
  let i ← slotName r
  let d ← CloseWrittenType.close l
  some (.domainSeed i d)

private theorem read_domain_seed_exact {n : Nat} (a : Assignment n)
    (l r : Ty (Fin n) .demand) (c : Clause n) (read : readDomainSeed l r = some c) :
    c.holds a ↔ (Fact.domain l r).holds a := by
  cases slot : slotName r <;> cases fixed : CloseWrittenType.close l <;>
    simp [readDomainSeed,slot,fixed] at read
  subst c
  rw [slot_name_exact slot]
  change ArrowOrderExact.DomainOrder _ _ ↔ ArrowOrderExact.DomainOrder (l.subst a) _
  rw [CloseWrittenType.closed_subst _ _ fixed a]
  rfl

private def readDomain {n : Nat} (l r : Ty (Fin n) .demand) : Option (Clause n) :=
  (pairLink Clause.edge Link.domain l r).orElse (fun _ =>
    (readDomainSeed l r).orElse (fun _ => readDomainPlan l r))

private theorem read_domain_exact {n : Nat} (a : Assignment n) (l r : Ty (Fin n) .demand)
    (c : Clause n) (read : readDomain l r = some c) :
    c.holds a ↔ (Fact.domain l r).holds a := by
  cases first : pairLink Clause.edge Link.domain l r with
  | none =>
    cases second : readDomainSeed l r with
    | none => exact read_domain_plan_exact a l r c (by simpa [readDomain,first,second] using read)
    | some row =>
      exact read_domain_seed_exact a l r c (by simpa [readDomain,first,second] using read)
  | some edge =>
    have hit : pairLink Clause.edge Link.domain l r = some c := by simpa [readDomain,first] using read
    obtain ⟨i,j,rfl,rfl,rfl⟩ := pair_link_exact _ _ _ _ hit
    rfl

private def readNativeFact {n : Nat} : Fact n → Option (Clause n)
  | .below p q => readBound (.subtype p q)
  | .accepts p d => readBound (.accepts p d)
  | .emptyBelow p q => pairLink Clause.edge Link.emptyBelow p q
  | .observes d p => pairLink Clause.edge Link.cover d p
  | .domain d e => readDomain d e
  | .emptyDomain d e => pairLink Clause.edge Link.emptyDomain d e
  | .callArgument p arg => do
    let i ← slotName p
    let a ← CloseWrittenType.close arg
    some (.seed (pos i) (.arrow a .any))
  | _ => none

private theorem read_native_fact_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (read : readNativeFact f = some c) : c.holds a ↔ f.holds a := by
  cases f with
  | below p q => exact read_bound_exact a (.subtype p q) c read
  | accepts p d => exact read_bound_exact a (.accepts p d) c read
  | emptyBelow p q =>
    obtain ⟨i,j,rfl,rfl,rfl⟩ := pair_link_exact _ _ _ _ read
    rfl
  | observes d p =>
    obtain ⟨i,j,rfl,rfl,rfl⟩ := pair_link_exact _ _ _ _ read
    rfl
  | domain d e => exact read_domain_exact a d e c read
  | emptyDomain d e =>
    obtain ⟨i,j,rfl,rfl,rfl⟩ := pair_link_exact _ _ _ _ read
    rfl
  | callArgument p arg =>
    cases source : slotName p <;> cases actual : CloseWrittenType.close arg <;>
      simp [readNativeFact,source,actual] at read
    subst c
    rw [slot_name_exact source]
    change HasPressure a (pos _) (.arrow _ .any) ↔
      Accepts CastTable.empty (a .producer _) (.arrow (arg.subst a) .any)
    rw [pos_pressure,CloseWrittenType.closed_subst _ _ actual a]
  | _ => cases read

private def readRecordClash {n : Nat} : Fact n → Option (Clause n)
  | .below (.record p) (.record q) =>
    if missingVisible p q then some (.fixed false) else none
  | .emptyBelow (.record p) (.record q) =>
    if missingVisible p q then some (.fixed false) else none
  | .accepts (.record p) (.record q) =>
    if missingVisible p q then some (.fixed false) else none
  | _ => none

private theorem read_record_clash_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (read : readRecordClash f = some c) :
    c.holds a ↔ f.holds a := by
  unfold readRecordClash at read
  split at read
  all_goals try contradiction
  all_goals
    split at read
    · rename_i absent
      cases read
      first
      | rw [record_below_exact]
      | rw [record_empty_below_exact]
      | rw [record_accepts_exact]
      simp [Clause.holds,absent]
    · contradiction

/-- Closed bottom is vacuous even if the other endpoint of the native
comparison is still written with open slots. Normalization may expose
such a row after substituting the join of a closed provider family. -/
private def readBottomFact {n : Nat} : Fact n → Option (Clause n)
  | .below .never _ | .emptyBelow .never _ | .accepts .never _ => some (.fixed true)
  | _ => none

private theorem read_bottom_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (read : readBottomFact f = some c) : c.holds a ↔ f.holds a := by
  unfold readBottomFact at read
  split at read <;> cases read
  · exact ⟨fun _ => Order.never_is_bottom _,fun _ => rfl⟩
  · exact ⟨fun _ _ _ => Order.never_accepts_all_demands _ _,fun _ => rfl⟩
  · exact ⟨fun _ => Order.never_accepts_all_demands _ _,fun _ => rfl⟩

private def readWithoutHead {n : Nat} (f : Fact n) : Option (Clause n) :=
  (readBottomFact f).orElse (fun _ => (readNativeFact f).orElse (fun _ => readRecordClash f))

private theorem read_without_head_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (read : readWithoutHead f = some c) : c.holds a ↔ f.holds a := by
  cases bottom : readBottomFact f with
  | some _ => exact read_bottom_exact a f c (by simpa [readWithoutHead,bottom] using read)
  | none =>
    cases found : readNativeFact f with
    | none => exact read_record_clash_exact a f c (by simpa [readWithoutHead,bottom,found] using read)
    | some row => exact read_native_fact_exact a f c (by simpa [readWithoutHead,bottom,found] using read)

namespace RootProbe

inductive Test where
  | int | bool | unit | records | callable | nominal (f : Nat)
  deriving DecidableEq

def observation : Test → Probe
  | .int => .int
  | .bool => .bool
  | .unit => .unit
  | .records => .records
  | .callable => .call .never .trivial
  | .nominal f => .nominal f

/-- A successful answer is the truth of the chosen depth-zero observation,
independent of assignments to every open variable. -/
def constant {n : Nat} {p : Polarity} : Ty (Fin n) p → Test → Option Bool
  | .param _, _ => none
  | .never, _ => some true
  | .any, _ => some false
  | .int, q => some (decide (q = .int))
  | .bool, q => some (decide (q = .bool))
  | .unit, q => some (decide (q = .unit))
  | .record _, q => some (decide (q = .records))
  | .arrow _ _, q => some (decide (q = .callable))
  | .nominal f, q => some (decide (q = .nominal f))
  | .union s t, q => do
      let a ← constant s q
      let b ← constant t q
      some (a && b)
  | .inter s t, q => do
      let a ← constant s q
      let b ← constant t q
      some (a || b)
termination_by structural t _ => t

theorem constant_exact {n : Nat} {p : Polarity} (t : Ty (Fin n) p) (a : Assignment n)
    (test : Test) (b : Bool) (cert : constant t test = some b) :
    Probe.holdsAt CastTable.empty 0 (t.subst a) (observation test) ↔ b = true := by
  cases t with
  | param i => simp [constant] at cert
  | never =>
    have eq : true = b := by simpa [constant] using cert
    subst b
    exact ⟨fun _ => rfl,fun _ => FunctionOrder.neverProbe _ _ _⟩
  | any =>
    have eq : false = b := by simpa [constant] using cert
    subst b
    cases test <;> simp [observation,Ty.subst,Probe.holdsAt,Probe.step]
  | int =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step,CastTable.empty] at cert ⊢
    all_goals subst b
    all_goals simp
  | bool =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step,CastTable.empty] at cert ⊢
    all_goals subst b
    all_goals simp
  | unit =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step,CastTable.empty] at cert ⊢
    all_goals subst b
    all_goals simp
  | record fields =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step] at cert ⊢
    all_goals subst b
    all_goals simp
  | arrow dom cod =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step] at cert ⊢
    all_goals subst b
    all_goals simp
  | nominal f =>
    cases test <;> simp [constant,observation,Ty.subst,Probe.holdsAt,Probe.step,CastTable.empty] at cert ⊢
    all_goals subst b
    all_goals simp [eq_comm]
  | union x y =>
    cases left : constant x test <;> cases right : constant y test <;>
      simp [constant,left,right] at cert
    rename_i m v
    subst b
    have hx := constant_exact x a test m left
    have hy := constant_exact y a test v right
    cases test <;> simpa [observation,Probe.holdsAt,Probe.step,Ty.subst, Bool.and_eq_true] using and_congr hx hy
  | inter x y =>
    cases left : constant x test <;> cases right : constant y test <;>
      simp [constant,left,right] at cert
    rename_i m v
    subst b
    have hx := constant_exact x a test m left
    have hy := constant_exact y a test v right
    cases test <;> simpa [observation,Probe.holdsAt,Probe.step,Ty.subst, Bool.or_eq_true] using or_congr hx hy
termination_by structural t

private def names {n : Nat} {p : Polarity} : Ty (Fin n) p → List Test
  | .nominal f => [.nominal f]
  | .union l r => names l ++ names r
  | .inter l r => names l ++ names r
  | _ => []

def contradicts {n : Nat} (p : Ty (Fin n) .producer) (d : Ty (Fin n) .demand) : Bool :=
  (([.int,.bool,.unit,.records,.callable] : List Test) ++ names p ++ names d).any fun test =>
    (constant p test == some false) && (constant d test == some true)

theorem no_acceptance {n : Nat} (p : Ty (Fin n) .producer) (d : Ty (Fin n) .demand)
    (a : Assignment n) (clash : contradicts p d = true) :
    ¬ Accepts CastTable.empty (p.subst a) (d.subst a) := by
  intro typing
  obtain ⟨q,_,both⟩ := List.any_eq_true.mp clash
  obtain ⟨pNo,dYes⟩ := Bool.and_eq_true_iff.mp both
  have tested := (constant_exact d a q true (beq_iff_eq.mp dYes)).mpr rfl
  have failed := (constant_exact p a q false (beq_iff_eq.mp pNo)).mp (typing 0 _ tested)
  contradiction

end RootProbe


private def readRootClash {n : Nat} : Fact n → Option (Clause n)
  | .accepts p d => if RootProbe.contradicts p d then some (.fixed false) else none
  | _ => none

private theorem read_root_clash_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (found : readRootClash f = some c) : c.holds a ↔ f.holds a := by
  cases f <;> simp only [readRootClash] at found
  all_goals try contradiction
  case accepts p d =>
    split at found
    · rename_i yes
      cases found
      exact ⟨fun e => False.elim (Bool.false_ne_true e),
        fun e => False.elim (RootProbe.no_acceptance p d a yes e)⟩
    · contradiction

private def readFact {n : Nat} (f : Fact n) : Option (Clause n) :=
  (readWithoutHead f).orElse (fun _ => readRootClash f)

private theorem read_fact_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (c : Clause n) (read : readFact f = some c) : c.holds a ↔ f.holds a := by
  cases seen : readWithoutHead f with
  | none => exact read_root_clash_exact a f c (by simpa [readFact,seen] using read)
  | some answer => exact read_without_head_exact a f c (by simpa [readFact,seen] using read)

open SharedRecordCertificate (readField)

mutual
  private def writtenWeight {n : Nat} {p : Polarity} (t : Ty (Fin n) p) : Nat :=
    match t with
    | .arrow i o => writtenWeight i + writtenWeight o + 1
    | .union p q => writtenWeight p + writtenWeight q + 1
    | .inter p q => writtenWeight p + writtenWeight q + 1
    | .record fields => writtenFields fields + 1
    | _ => 1
  termination_by structural t

  private def writtenFields {n : Nat} {p : Polarity} (r : RecordTy (Fin n) p) : Nat :=
    match r with
    | .nil => 0
    | .cons _ x xs => writtenWeight x + writtenFields xs + 1
  termination_by structural r
end

private def factSize {n : Nat} : Fact n → Nat
  | .below p q | .emptyBelow p q | .atomicFrom p q | .callArgument p q | .callOutput p q =>
      writtenWeight p + writtenWeight q + 1
  | .accepts p d => writtenWeight p + writtenWeight d + 1
  | .observes d p => writtenWeight d + writtenWeight p + 1
  | .domain d e | .emptyDomain d e => writtenWeight d + writtenWeight e + 1

private theorem split_lt {n : Nat} {f g : Fact n} {children : List (Fact n)}
    (seen : split f = some children) (used : g ∈ children) : factSize g < factSize f := by
  unfold split at seen
  split at seen <;> cases seen
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp [factSize,writtenWeight,Polarity.flip] <;> omega

private theorem field_smaller {n : Nat} {p : Polarity} (r : RecordTy (Fin n) p)
    (l : Nat) (x : Ty (Fin n) p) (found : readField r l = some x) :
    writtenWeight x < writtenFields r := by
  revert x found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun k fs => ∀ t : Ty (Fin n) k,
      readField fs l = some t → writtenWeight t < writtenFields fs) (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro q t bad; simp [readField] at bad
  case cons =>
    intro q k t rest _ inductionStep x seen
    by_cases same : k = l
    · have eq : t = x := by simpa [readField,same] using seen
      subst x
      simp [writtenFields] <;> omega
    · have step := inductionStep x (by simpa [readField,same] using seen)
      simp only [writtenFields]
      omega


private def splitRecord {n : Nat} : Fact n → Option (List (Fact n))
  | .below (.record p) (.record q) =>
    if missingVisible p q then none else some (projection (.below (.record p) (.record q)))
  | .emptyBelow (.record p) (.record q) =>
    if missingVisible p q then none else some (projection (.emptyBelow (.record p) (.record q)))
  | .accepts (.record p) (.record q) =>
    if missingVisible p q then none else some (projection (.accepts (.record p) (.record q)))
  | _ => none

private theorem split_record_exact {n : Nat} (a : Assignment n) (f : Fact n) (rows : List (Fact n))
    (got : splitRecord f = some rows) : f.holds a ↔ ConstraintLanguage.Model rows a := by
  unfold splitRecord at got
  split at got
  all_goals try contradiction
  all_goals
    split at got
    · contradiction
    · rename_i clear
      cases got
      first
      | rw [record_below_exact]
      | rw [record_empty_below_exact]
      | rw [record_accepts_exact]
      have no : _ = false := Bool.eq_false_iff.mpr clear
      simp only [no,true_and]


private theorem split_record_smaller {n : Nat} {f g : Fact n} {rows : List (Fact n)}
    (got : splitRecord f = some rows) (use : g ∈ rows) : factSize g < factSize f := by
  unfold splitRecord at got
  split at got
  all_goals try contradiction
  all_goals
    split at got
    · contradiction
    · cases got
      simp only [projection] at use
      obtain ⟨⟨s,t⟩,used,rfl⟩ := List.mem_map.mp use
      obtain ⟨l,left,right⟩ := (fieldPairs_mem _ _ s t).mp used
      have h := field_smaller _ l s left
      have k := field_smaller _ l t right
      simp [factSize,writtenWeight]
      omega

private def structuralSplit {n : Nat} (f : Fact n) : Option (List (Fact n)) :=
  (split f).orElse (fun _ => splitRecord f)

private theorem structural_smaller {n : Nat} {f g : Fact n} {rows : List (Fact n)}
    (got : structuralSplit f = some rows) (use : g ∈ rows) : factSize g < factSize f := by
  cases seen : split f with
  | some children => exact split_lt (by simpa [structuralSplit,seen] using got) use
  | none => exact split_record_smaller (by simpa [structuralSplit,seen] using got) use

private theorem structural_exact {n : Nat} (a : Assignment n) {f : Fact n} {rows : List (Fact n)}
    (got : structuralSplit f = some rows) : f.holds a ↔ ConstraintLanguage.Model rows a := by
  cases seen : split f with
  | some children => exact split_exact a (by simpa [structuralSplit,seen] using got)
  | none => exact split_record_exact a _ _ (by simpa [structuralSplit,seen] using got)

private def splitUnread {n : Nat} (f : Fact n) :=
  if (readFact f).isSome then none else structuralSplit f

private theorem split_unread {n : Nat} {f : Fact n} {rows : List (Fact n)}
    (expanded : splitUnread f = some rows) : structuralSplit f = some rows := by
  unfold splitUnread at expanded
  split at expanded
  · contradiction
  · exact expanded

/-- Normalize native structural comparisons to their exact conjuncts.
The measure is written term size, not a run-time fuel budget. -/
def expand {n : Nat} (f : Fact n) : List (Fact n) :=
  match _h : splitUnread f with
  | none => [f]
  | some children => children.attach.flatMap fun g => expand g.val
termination_by factSize f
decreasing_by exact structural_smaller (split_unread _h) g.property

theorem expand_exact {n : Nat} (a : Assignment n) (f : Fact n) :
    ConstraintLanguage.Model (expand f) a ↔ f.holds a := by
  rw [expand]
  split
  · simp [ConstraintLanguage.Model]
  · rename_i children h
    rw [structural_exact a (split_unread h)]
    constructor
    · intro all child used
      apply (expand_exact a child).mp
      intro y fresh
      exact all y (List.mem_flatMap.mpr ⟨⟨child,used⟩,by simp,fresh⟩)
    · intro all y mem
      obtain ⟨g,_,found⟩ := List.mem_flatMap.mp mem
      exact (expand_exact a g.val).mpr (all _ g.property) y found
termination_by factSize f
decreasing_by
  · apply structural_smaller (split_unread (by assumption)); assumption
  · exact structural_smaller (split_unread (by assumption)) (Subtype.property _)

theorem expand_rows_exact {n : Nat} (a : Assignment n) (rows : List (Fact n)) :
    ConstraintLanguage.Model (rows.flatMap expand) a ↔ ConstraintLanguage.Model rows a := by
  constructor
  · intro all f used
    apply (expand_exact a f).mp
    intro h mem
    exact all h (List.mem_flatMap.mpr ⟨f,used,mem⟩)
  · intro all h mem
    obtain ⟨f,used,derived⟩ := List.mem_flatMap.mp mem
    exact (expand_exact a f).mpr (all f used) h derived


private inductive LowerRow (n : Nat) where
  | native (c : Clause n)
  | side (f : Lower.SideCondition n)

private def LowerRow.holds {n : Nat} (a : Assignment n) : LowerRow n → Prop
  | .native c => c.holds a
  | .side f => f.holds a

private def lowerBase {n : Nat} (rows : List (LowerRow n)) : List (Clause n) :=
  rows.filterMap fun | .native c => some c | .side _ => none

private def lowerSide {n : Nat} : LowerRow n → Option (Lower.SideCondition n)
  | .native (.domainSeed i d) => some (.domain d i)
  | .side f => some f
  | _ => none

private theorem lower_base_mem {n : Nat} (rows : List (LowerRow n)) (c : Clause n) :
    c ∈ lowerBase rows ↔ LowerRow.native c ∈ rows := by
  constructor
  · intro member
    obtain ⟨r,used,read⟩ := List.mem_filterMap.mp member
    cases r <;> simp at read
    subst c
    exact used
  · intro used
    exact List.mem_filterMap.mpr ⟨.native c,used,rfl⟩

private theorem lower_rows_forward {n : Nat} (rows : List (LowerRow n)) (a : Assignment n)
    (input : Intro.Compatible a ∧ ∀ r ∈ rows, r.holds a) :
    fixedOkay (lowerBase rows) = true ∧ Model (network (lowerBase rows)) a ∧
      ∀ f ∈ rows.filterMap lowerSide, f.holds a := by
  obtain ⟨coherent,valid⟩ := input
  have ⟨fixed,model⟩ := typed_network_forward (lowerBase rows) a
    ⟨coherent,fun c seen => valid (.native c) ((lower_base_mem _ _).mp seen)⟩
  refine ⟨fixed,model,?_⟩
  intro f seen
  obtain ⟨r,used,read⟩ := List.mem_filterMap.mp seen
  cases r with
  | side g => cases read; exact valid _ used
  | native c =>
    cases c <;> simp [lowerSide] at read
    subst f
    exact valid _ used

private theorem lower_rows_backward {n : Nat} (rows : List (LowerRow n)) (a : Assignment n)
    (fixed : fixedOkay (lowerBase rows) = true)
    (m : Model (network (lowerBase rows)) a)
    (sides : ∀ f ∈ rows.filterMap lowerSide, f.holds a) :
    Intro.Compatible a ∧ ∀ r ∈ rows, r.holds a := by
  refine ⟨?_,?_⟩
  · intro i
    exact m.valid (.cover i i) (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_finRange _,rfl⟩))
  · intro row read
    cases row with
    | side f => exact sides f (List.mem_filterMap.mpr ⟨_,read,rfl⟩)
    | native c =>
      have seen : c ∈ lowerBase rows := (lower_base_mem _ _).mpr read
      cases c with
      | fixed b => exact List.all_eq_true.mp fixed _ seen
      | edge e => exact m.valid e (List.mem_append_left _ (List.mem_filterMap.mpr ⟨_,seen,rfl⟩))
      | seed u d => exact m.seeds u d ((at_port_exact _ _ _ _).mpr ⟨_,seen,rfl⟩)
      | domainSeed i d =>
        exact sides (.domain d i) (List.mem_filterMap.mpr ⟨_,read,rfl⟩)
      | cap u p => exact m.caps u p ((at_port_exact _ _ _ _).mpr ⟨_,seen,rfl⟩)

private def readClosedSide {n : Nat} : Fact n → Option (Lower.SideCondition n)
  | .below (.param i) upper => (CloseWrittenType.close upper).map (Lower.SideCondition.upper i)
  | .observes (.param i) exposed => (CloseWrittenType.close exposed).map (Lower.SideCondition.cover i)
  | _ => none

private theorem closed_side_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (g : Lower.SideCondition n) (read : readClosedSide f = some g) :
    g.holds a ↔ f.holds a := by
  unfold readClosedSide at read
  split at read
  · rename_i i upper
    cases fixed : CloseWrittenType.close upper with
    | none => simp [fixed] at read
    | some ty =>
      have eq : Lower.SideCondition.upper i ty = g := by simpa [fixed] using read
      subst g
      change Subtype (a .producer i) ty ↔ Subtype (Ty.subst a (.param i)) (upper.subst a)
      rw [CloseWrittenType.closed_subst _ _ fixed a]
      rfl
  · rename_i i exposed
    cases fixed : CloseWrittenType.close exposed with
    | none => simp [fixed] at read
    | some ty =>
      have eq : Lower.SideCondition.cover i ty = g := by simpa [fixed] using read
      subst g
      change ObsCoherent (a .demand i) ty ↔ ObsCoherent (Ty.subst a (.param i)) (exposed.subst a)
      rw [CloseWrittenType.closed_subst _ _ fixed a]
      rfl
  · contradiction

private def readLowerFact {n : Nat} (f : Fact n) : Option (LowerRow n) :=
  ((readFact f).map LowerRow.native).orElse (fun _ => (readClosedSide f).map LowerRow.side)

private theorem read_lower_fact_exact {n : Nat} (a : Assignment n) (f : Fact n)
    (r : LowerRow n) (read : readLowerFact f = some r) : r.holds a ↔ f.holds a := by
  cases known : readFact f with
  | some old =>
    have same : LowerRow.native old = r := by simpa [readLowerFact,known] using read
    subst r
    exact read_fact_exact a f old known
  | none =>
    cases side : readClosedSide f with
    | none => simp [readLowerFact,known,side] at read
    | some fix =>
      have same : LowerRow.side fix = r := by simpa [readLowerFact,known,side] using read
      subst r
      exact closed_side_exact a f fix side

private def readLowerRows {n : Nat} : List (Fact n) → Option (List (LowerRow n))
  | [] => some []
  | f::fs => do
    let g ← readLowerFact f
    let gs ← readLowerRows fs
    some (g::gs)

private theorem read_lower_rows_exact {n : Nat} (a : Assignment n) (fs : List (Fact n))
    (rows : List (LowerRow n)) (read : readLowerRows fs = some rows) :
    (∀ c ∈ rows, c.holds a) ↔ ConstraintLanguage.Model fs a := by
  induction fs generalizing rows with
  | nil =>
    cases read
    simp [ConstraintLanguage.Model]
  | cons f fs ih =>
    cases head : readLowerFact f <;> cases tail : readLowerRows fs <;>
      simp [readLowerRows,head,tail] at read
    subst rows
    exact (List.forall_mem_cons).trans
      ((and_congr (read_lower_fact_exact a f _ head) (ih _ tail)).trans (List.forall_mem_cons).symm)

def decideLowerFacts {n : Nat} (fs : List (Fact n)) : Option Bool := do
  let rows ← readLowerRows fs
  let base := lowerBase rows
  let net := network base
  if Lower.nativeOnly net then
    some (fixedOkay base && Lower.check net (rows.filterMap lowerSide))
  else none

theorem decide_lower_facts_exact {n : Nat} (fs : List (Fact n)) (answer : Bool)
    (read : decideLowerFacts fs = some answer) :
    answer = true ↔ ∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases got : readLowerRows fs with
  | none => simp [decideLowerFacts,got] at read
  | some rows =>
    by_cases native : Lower.nativeOnly (network (lowerBase rows)) = true
    · have same : (fixedOkay (lowerBase rows) &&
          Lower.check (network (lowerBase rows)) (rows.filterMap lowerSide)) = answer := by
        simpa [decideLowerFacts,got,native] using read
      subst answer
      rw [Bool.and_eq_true_iff,Lower.check_exact _ _ native]
      constructor
      · rintro ⟨fixed,a,model,others⟩
        have ⟨coherent,valid⟩ := lower_rows_backward rows a fixed model others
        exact ⟨a,coherent,(read_lower_rows_exact a _ _ got).mp valid⟩
      · rintro ⟨a,coherent,input⟩
        obtain ⟨fixed,model,others⟩ := lower_rows_forward rows a
          ⟨coherent,(read_lower_rows_exact a _ _ got).mpr input⟩
        exact ⟨fixed,a,model,others⟩
    · simp [decideLowerFacts,got,native] at read

#print axioms decideLowerFacts
#print axioms decide_lower_facts_exact

private def readFacts {n : Nat} : List (Fact n) → Option (List (Clause n))
  | [] => some []
  | b::bs => do
    let x ← readFact b
    let xs ← readFacts bs
    some (x::xs)

private theorem read_facts_exact {n : Nat} (a : Assignment n) (fs : List (Fact n))
    (rows : List (Clause n)) (read : readFacts fs = some rows) :
    (∀ c ∈ rows, c.holds a) ↔ ConstraintLanguage.Model fs a := by
  induction fs generalizing rows with
  | nil =>
    cases read
    simp [ConstraintLanguage.Model]
  | cons f fs ih =>
    cases head : readFact f <;> cases tail : readFacts fs <;>
      simp [readFacts,head,tail] at read
    subst rows
    exact (List.forall_mem_cons).trans
      ((and_congr (read_fact_exact a f _ head) (ih _ tail)).trans (List.forall_mem_cons).symm)

/-- One signed graph solver consumes a packet of native written facts.
Unrecognized dynamic endpoints remain undecided, never discarded. -/
def decideFacts {n : Nat} (fs : List (Fact n)) : Option Bool :=
  (readFacts fs).map (fun rows => fixedOkay rows && check (network rows))

theorem decide_facts_exact {n : Nat} (fs : List (Fact n)) (answer : Bool)
    (read : decideFacts fs = some answer) :
    answer = true ↔ ∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases found : readFacts fs with
  | none => simp [decideFacts,found] at read
  | some rows =>
    have eq : (fixedOkay rows && check (network rows)) = answer := by
      simpa [decideFacts,found] using read
    subst answer
    rw [Bool.and_eq_true_iff]
    constructor
    · rintro ⟨fixed,valid⟩
      have ⟨cohere,semantic⟩ := typed_network_solved rows fixed valid
      exact ⟨_,cohere,(read_facts_exact _ _ _ found).mp semantic⟩
    · rintro ⟨a,cohere,valid⟩
      have ⟨ok,solves⟩ := typed_network_forward rows a
        ⟨cohere,(read_facts_exact a _ _ found).mpr valid⟩
      exact ⟨ok,(check_exact _).mpr ⟨a,solves⟩⟩

namespace ProducerCut

private def writtenKeys {n : Nat} : Fact n → List Nat
  | .below l r | .emptyBelow l r | .atomicFrom l r | .callArgument l r | .callOutput l r =>
    Yulang.Goal.GraphFreeDemand.keys l ++ Yulang.Goal.GraphFreeDemand.keys r
  | .accepts l r => Yulang.Goal.GraphFreeDemand.keys l ++ Yulang.Goal.GraphFreeDemand.keys r
  | .observes l r => Yulang.Goal.GraphFreeDemand.keys l ++ Yulang.Goal.GraphFreeDemand.keys r
  | .domain l r | .emptyDomain l r => Yulang.Goal.GraphFreeDemand.keys l ++ Yulang.Goal.GraphFreeDemand.keys r

private theorem agrees {n : Nat} (f : Fact n) (a b : Assignment n)
    (same : ∀ i : Fin n, i.val ∈ writtenKeys f → ∀ q, a q i = b q i) :
    f.holds a ↔ f.holds b := by
  cases f
  all_goals
    rename_i l r
    have left := Yulang.Goal.GraphFreeDemand.subs_agree l a b (fun i mem => same i (List.mem_append_left _ mem))
    have right := Yulang.Goal.GraphFreeDemand.subs_agree r a b (fun i mem => same i (List.mem_append_right _ mem))
    simp only [Fact.holds,left,right]

private def openUpper {n : Nat} : Fact n → Option (Fin n × Ty (Fin n) .producer)
  | .below (.param i) target => some (i,target)
  | _ => none

private theorem upper_written {n : Nat} (f : Fact n) (i : Fin n) (target : Ty (Fin n) .producer)
    (read : openUpper f = some (i,target)) : f = .below (.param i) target := by
  unfold openUpper at read
  split at read
  · cases read
    rfl
  · contradiction

private def residualKeys {n : Nat} (f : Fact n) : List Nat :=
  (openUpper f).elim (writtenKeys f) fun (_,t) => Yulang.Goal.GraphFreeDemand.keys t

private def startsBlocked {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n)) (i : Fin n) : Bool :=
  fs.any fun f => !ready f && (keys f).contains i.val

private def tied {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n))
    (i j : Fin n) : Bool :=
  fs.any fun f => ready f && ((writtenKeys f).contains i.val && (writtenKeys f).contains j.val)

private def blockArcs {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n)) : List (Fin n × Fin n) :=
  (List.finRange n).flatMap fun i =>
    ((List.finRange n).filter (tied ready fs i)).map fun j => (i,j)

private def initialMarks {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n))
    (i : Fin n) : List Demand :=
  if startsBlocked keys ready fs i then [.int] else []

/-- Vertices connected by a native row share a cut decision, but their
signed types are never identified. An unresolved row blocks every
variable it reads except an eligible bare producer on the left of <: . -/
def blockedWith {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n)) : Fin n → Bool :=
  let table := directClosure (blockArcs ready fs) (initialMarks keys ready fs)
  fun i => relayMarkerPresent table i .int

def blocked {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n)) : Fin n → Bool :=
  blockedWith residualKeys ready fs

private theorem blocked_with_exact {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n)) (i : Fin n) :
    blockedWith keys ready fs i = true ↔
      ∃ j, DirectReaches (fun u v => (u,v) ∈ blockArcs ready fs) i j ∧ startsBlocked keys ready fs j = true := by
  rw [blockedWith,relay_marker_present_exact]
  have move : (i,.int) ∈ directClosure (blockArcs ready fs) (initialMarks keys ready fs) ↔
      Ty.int ∈ directNeeds (blockArcs ready fs) (initialMarks keys ready fs) i := by
    constructor
    · intro seen
      exact List.mem_filterMap.mpr ⟨(i,.int),seen,by simp⟩
    · intro seen
      obtain ⟨⟨u,v⟩,used,eq⟩ := List.mem_filterMap.mp seen
      by_cases hit : u=i
      · subst u
        simp at eq
        subst v
        exact used
      · simp [hit] at eq
  rw [move,direct_needs_exact]
  constructor
  · rintro ⟨j,walk,mark⟩
    refine ⟨j,walk,?_⟩
    by_cases initial : startsBlocked keys ready fs j = true
    · exact initial
    · simp [initialMarks,initial] at mark
  · rintro ⟨j,walk,initial⟩
    exact ⟨j,walk,by simp [initialMarks,initial]⟩

theorem residual_blocked_with {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n))
    (f : Fact n) (seen : f ∈ fs) (unread : ready f = false)
    (i : Fin n) (key : i.val ∈ keys f) :
    blockedWith keys ready fs i = true := by
  apply (blocked_with_exact keys ready fs _).mpr
  refine ⟨i,.reflexive i,List.any_eq_true.mpr ⟨f,seen,?_⟩⟩
  simpa [unread] using key

private theorem tied_blocked_with {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n))
    (f : Fact n) (seen : f ∈ fs) (read : ready f = true)
    (i j : Fin n) (atI : i.val ∈ writtenKeys f) (atJ : j.val ∈ writtenKeys f)
    (atBlock : blockedWith keys ready fs j = true) :
    blockedWith keys ready fs i = true := by
  have hit : (i,j) ∈ blockArcs ready fs := by
    apply List.mem_flatMap.mpr
    refine ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨j,?_ ,rfl⟩⟩
    refine List.mem_filter.mpr ⟨List.mem_finRange j,List.any_eq_true.mpr ⟨f,seen,?_⟩⟩
    simpa [read] using And.intro atI atJ
  obtain ⟨origin,walk,initial⟩ := (blocked_with_exact keys ready fs _).mp atBlock
  exact (blocked_with_exact keys ready fs _).mpr ⟨origin,.step hit walk,initial⟩

def reassign {n : Nat} (mark : Fin n → Bool) (localValue oldValue : Assignment n) : Assignment n :=
  fun p i => if mark i then oldValue p i else localValue p i

theorem reassign_compatible {n : Nat} (mark : Fin n → Bool) (localValue oldValue : Assignment n)
    (localOK : Intro.Compatible localValue) (oldOK : Intro.Compatible oldValue) :
    Intro.Compatible (reassign mark localValue oldValue) := by
  intro i c k q incoming
  cases keep : mark i
  · exact by simpa [reassign,keep] using localOK i c k q (by simpa [reassign,keep] using incoming)
  · exact by simpa [reassign,keep] using oldOK i c k q (by simpa [reassign,keep] using incoming)

theorem reassign_native_with {n : Nat} (keys : Fact n → List Nat) (ready : Fact n → Bool) (fs : List (Fact n))
    (localValue oldValue : Assignment n) (f : Fact n) (seen : f ∈ fs) (read : ready f = true)
    (old : f.holds oldValue) (inside : f.holds localValue) :
    f.holds (reassign (blockedWith keys ready fs) localValue oldValue) := by
  by_cases someInside : ∃ i : Fin n, i.val ∈ writtenKeys f ∧ blockedWith keys ready fs i = false
  · obtain ⟨i,key,inValue⟩ := someInside
    apply (agrees f _ localValue ?_).mpr inside
    intro j mem q
    cases state : blockedWith keys ready fs j
    · simp [reassign,state]
    · have blockI := tied_blocked_with keys ready fs f seen read i j key mem state
      simp [inValue] at blockI
  · apply (agrees f _ oldValue ?_).mpr old
    intro j mem q
    cases state : blockedWith keys ready fs j
    · exact False.elim (someInside ⟨j,mem,state⟩)
    · simp [reassign,state]

private theorem residual_blocked {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n))
    (f : Fact n) (seen : f ∈ fs) (unread : ready f = false)
    (i : Fin n) (key : i.val ∈ residualKeys f) : blocked ready fs i = true :=
  residual_blocked_with residualKeys ready fs f seen unread i key

private theorem reassign_native {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n))
    (localValue oldValue : Assignment n) (f : Fact n) (seen : f ∈ fs) (read : ready f = true)
    (old : f.holds oldValue) (inside : f.holds localValue) :
    f.holds (reassign (blocked ready fs) localValue oldValue) :=
  reassign_native_with residualKeys ready fs localValue oldValue f seen read old inside

def rewriteRow {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (f : Fact n) : Fact n :=
  if ready f then f else
  match openUpper f with
  | none => f
  | some (i,target) =>
    if mark i then f else .below (MonomorphicCtor.liftClosed (a .producer i)) target

private theorem supported_unchanged {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (f : Fact n) (yes : ready f = true) : rewriteRow ready mark a f = f := by
  simp [rewriteRow,yes]

private theorem weaken_row {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (localValue oldValue : Assignment n) (f : Fact n)
    (minimum : ∀ i, Subtype (localValue .producer i) (oldValue .producer i))
    (has : f.holds oldValue) :
    (rewriteRow ready mark localValue f).holds oldValue := by
  by_cases read : ready f = true
  · simpa [rewriteRow,read] using has
  · cases head : openUpper f with
    | none => simpa [rewriteRow,read,head] using has
    | some x =>
      obtain ⟨i,q⟩ := x
      by_cases keep : mark i = true
      · simpa [rewriteRow,read,head,keep] using has
      · have would : Subtype (oldValue .producer i) (q.subst oldValue) := by
          rw [upper_written _ _ _ head] at has
          exact has
        have out : Subtype (localValue .producer i) (q.subst oldValue) :=
          Order.subtype_trans (minimum i) would
        simpa [rewriteRow,read,head,keep,Fact.holds,MonomorphicCtor.subst_lift_closed] using out

private theorem rebuild_row {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n))
    (localValue oldValue : Assignment n) (f : Fact n) (seen : f ∈ fs)
    (localOK : ∀ g ∈ fs, ready g = true → g.holds localValue)
    (has : (rewriteRow ready (blocked ready fs) localValue f).holds oldValue) :
    f.holds (reassign (blocked ready fs) localValue oldValue) := by
  cases read : ready f with
  | true =>
    have original : f.holds oldValue := by simpa [rewriteRow,read] using has
    exact reassign_native _ _ _ _ _ seen read original (localOK f seen read)
  | false =>
    cases head : openUpper f with
    | none =>
      have original : f.holds oldValue := by simpa [rewriteRow,read,head] using has
      apply (agrees f _ oldValue ?_).mpr original
      intro i mem p
      have mark := residual_blocked ready fs f seen read i (by simpa [residualKeys,head] using mem)
      simp [reassign,mark]
    | some x =>
      obtain ⟨i,target⟩ := x
      cases kept : blocked ready fs i with
      | true =>
        have original : f.holds oldValue := by simpa [rewriteRow,read,head,kept] using has
        apply (agrees f _ oldValue ?_).mpr original
        intro j mem p
        rw [upper_written _ _ _ head] at mem
        have choices : j.val = i.val ∨ j.val ∈ Yulang.Goal.GraphFreeDemand.keys target := by simpa [writtenKeys,Yulang.Goal.GraphFreeDemand.keys] using mem
        rcases choices with eq | dep
        · have same : j = i := Fin.ext eq
          subst j
          simp [reassign,kept]
        · have mark := residual_blocked ready fs f seen read j (by simpa [residualKeys,head] using dep)
          simp [reassign,mark]
      | false =>
        have reduced : Subtype (localValue .producer i) (target.subst oldValue) := by
          simpa [rewriteRow,read,head,kept,Fact.holds,MonomorphicCtor.subst_lift_closed] using has
        have fixed : target.subst (reassign (blocked ready fs) localValue oldValue) =
            target.subst oldValue := by
          apply Yulang.Goal.GraphFreeDemand.subs_agree
          intro j dep p
          have mark := residual_blocked ready fs f seen read j (by simpa [residualKeys,head] using dep)
          simp [reassign,mark]
        rw [upper_written _ _ _ head]
        change Subtype (reassign (blocked ready fs) localValue oldValue .producer i)
          (target.subst (reassign (blocked ready fs) localValue oldValue))
        simpa [reassign,kept,fixed] using reduced

/-- Simultaneous cut across all components not read by an opaque row
except at its producer entrance. The native assignment is constructed,
not guessed. This statement preserves the actual exterior assignment in
the reverse direction. -/
theorem cut_exact {n : Nat} (ready : Fact n → Bool) (fs : List (Fact n))
    (localValue : Assignment n) (compatible : Intro.Compatible localValue)
    (native : ∀ f ∈ fs, ready f = true → f.holds localValue)
    (minimum : ∀ a : Assignment n, Intro.Compatible a → ConstraintLanguage.Model fs a →
      ∀ i, Subtype (localValue .producer i) (a .producer i)) :
    (∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model fs a) ↔
    (∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model
      (fs.map (rewriteRow ready (blocked ready fs) localValue)) a) := by
  constructor
  · rintro ⟨a,coherent,input⟩
    refine ⟨a,coherent,?_⟩
    intro f mem
    obtain ⟨g,seen,rfl⟩ := List.mem_map.mp mem
    exact weaken_row _ _ _ _ g (minimum a coherent input) (input g seen)
  · rintro ⟨a,coherent,input⟩
    refine ⟨reassign (blocked ready fs) localValue a,
      reassign_compatible _ _ _ compatible coherent,?_⟩
    intro f seen
    exact rebuild_row _ _ _ _ _ seen native (input _ (List.mem_map.mpr ⟨f,seen,rfl⟩))

#print axioms blocked
#print axioms rewriteRow
#print axioms cut_exact

end ProducerCut


private def cutReady {n : Nat} (f : Fact n) : Bool := (readLowerFact f).isSome

private theorem projected_input_exact {n : Nat} (a : Assignment n) (fs : List (Fact n)) :
    (∀ row ∈ fs.filterMap readLowerFact, row.holds a) ↔
      ∀ f ∈ fs, cutReady f = true → f.holds a := by
  constructor
  · intro before f seen ready
    obtain ⟨r,read⟩ := Option.isSome_iff_exists.mp ready
    exact (read_lower_fact_exact a f _ read).mp
      (before r (List.mem_filterMap.mpr ⟨f,seen,read⟩))
  · intro before r seen
    obtain ⟨f,used,read⟩ := List.mem_filterMap.mp seen
    exact (read_lower_fact_exact a f _ read).mpr (before f used (by simp [cutReady,read]))

inductive LowerProjection (n : Nat) where
  | contradiction
  | projected (facts : List (Fact n))

abbrev WrittenSatisfiable {n : Nat} (fs : List (Fact n)) :=
  ∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model fs a

def LowerProjection.Satisfiable {n : Nat} : LowerProjection n → Prop
  | .contradiction => False
  | .projected fs => WrittenSatisfiable fs

def projectLowerFacts {n : Nat} (fs : List (Fact n)) : Option (LowerProjection n) :=
  let rows := fs.filterMap readLowerFact
  let base := lowerBase rows
  let net := network base
  if Lower.nativeOnly net then
    if fixedOkay base && Lower.check net (rows.filterMap lowerSide) then
      let a := Lower.construct net
      let mark := ProducerCut.blocked cutReady fs
      some (.projected (fs.map (ProducerCut.rewriteRow cutReady mark a)))
    else some .contradiction
  else none

theorem project_lower_facts_exact {n : Nat} (fs : List (Fact n)) (out : LowerProjection n)
    (read : projectLowerFacts fs = some out) :
    out.Satisfiable ↔ WrittenSatisfiable fs := by
  let rows := fs.filterMap readLowerFact
  let base := lowerBase rows
  let net := network base
  let caps := rows.filterMap lowerSide
  change (if Lower.nativeOnly net then
    if fixedOkay base && Lower.check net caps then
      some (.projected (fs.map (ProducerCut.rewriteRow cutReady
        (ProducerCut.blocked cutReady fs) (Lower.construct net))))
    else some .contradiction
    else none) = some out at read
  by_cases native : Lower.nativeOnly net = true
  · by_cases works : (fixedOkay base && Lower.check net caps) = true
    · have same : LowerProjection.projected
          (fs.map (ProducerCut.rewriteRow cutReady (ProducerCut.blocked cutReady fs)
            (Lower.construct net))) = out := by
        simpa only [native,ite_true,works,Option.some.injEq] using read
      subst out
      obtain ⟨fixed,checked⟩ := Bool.and_eq_true_iff.mp works
      obtain ⟨a,model,conditions⟩ := (Lower.check_exact net caps native).mp checked
      have constructed : Model net (Lower.construct net) :=
        (Lower.construct_exact net ((Lower.native_only_exact net).mp native)).mpr ⟨a,model⟩
      have ⟨small,large⟩ := Lower.extremal model
      have upheld : ∀ f ∈ caps, f.holds (Lower.construct net) :=
        fun f seen => Lower.side_monotone net a small large f (conditions f seen)
      have ⟨compatible,holds⟩ := lower_rows_backward rows (Lower.construct net) fixed constructed upheld
      change WrittenSatisfiable (fs.map _) ↔ WrittenSatisfiable fs
      apply (ProducerCut.cut_exact cutReady fs (Lower.construct net) compatible
        ((projected_input_exact _ _).mp holds) ?_).symm
      intro old coherent valid
      have readyProof : ∀ r ∈ rows, r.holds old :=
        (projected_input_exact _ _).mpr (fun f used _ => valid f used)
      have oldmodel := (lower_rows_forward rows old ⟨coherent,readyProof⟩).2.1
      exact (Lower.extremal oldmodel).1
    · have same : LowerProjection.contradiction = out := by
        simpa [native,works] using read
      subst out
      change False ↔ WrittenSatisfiable fs
      refine ⟨False.elim,?_⟩
      rintro ⟨a,coherent,valid⟩
      have readyProof : ∀ r ∈ rows, r.holds a :=
        (projected_input_exact _ _).mpr (fun f used _ => valid f used)
      obtain ⟨fixed,model,conditions⟩ := lower_rows_forward rows a ⟨coherent,readyProof⟩
      exact works (Bool.and_eq_true_iff.mpr ⟨fixed,(Lower.check_exact net caps native).mpr
        ⟨a,model,conditions⟩⟩)
  · simp [native] at read

#print axioms projectLowerFacts
#print axioms project_lower_facts_exact

private def decideFlat {n : Nat} (fs : List (Fact n)) : Option Bool :=
  (decideLowerFacts fs).orElse (fun _ => decideFacts fs)

private theorem decide_flat_exact {n : Nat} (fs : List (Fact n)) (answer : Bool)
    (read : decideFlat fs = some answer) :
    answer = true ↔ WrittenSatisfiable fs := by
  cases first : decideLowerFacts fs with
  | none => exact decide_facts_exact _ _ (by simpa [decideFlat,first] using read)
  | some v => exact decide_lower_facts_exact _ _ (by simpa [decideFlat,first] using read)

private theorem flatten_satisfiable {n : Nat} (fs : List (Fact n)) :
    WrittenSatisfiable (fs.flatMap expand) ↔ WrittenSatisfiable fs :=
  exists_congr fun a => and_congr Iff.rfl (expand_rows_exact a fs)


/-- Only a bare producer on the left of a full-cast bound can be an
opaque producer entrance. A rewritten entrance has a closed left
endpoint, even when its target is still open. -/
private def closedProducerLeft {n : Nat} : Fact n → Prop
  | .below p _ => withoutViews (fun _ _ => true) p = true
  | _ => True

private theorem simple_split_closed_left {n : Nat} {f child : Fact n} {rows : List (Fact n)}
    (splitRow : split f = some rows) (closed : closedProducerLeft f) (used : child ∈ rows) :
    closedProducerLeft child := by
  unfold split at splitRow
  split at splitRow <;> cases splitRow
  all_goals
    simp only [List.mem_cons,List.not_mem_nil,or_false] at used
    rcases used with rfl | rfl <;> simp_all [closedProducerLeft,withoutViews]

private theorem field_is_closed {n : Nat} {p : Polarity} (r : RecordTy (Fin n) p)
    (l : Nat) (t : Ty (Fin n) p) (closed : withoutRowViews (fun _ _ => true) r = true)
    (found : Yulang.Goal.SharedRecordCertificate.readField r l = some t) :
    withoutViews (fun _ _ => true) t = true := by
  revert t closed found
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun k fs => ∀ v : Ty (Fin n) k,
      withoutRowViews (fun _ _ => true) fs = true →
      Yulang.Goal.SharedRecordCertificate.readField fs l = some v →
      withoutViews (fun _ _ => true) v = true) (t := r)
  all_goals try (intros; exact True.intro)
  case nil => intro q x _ bad; simp [Yulang.Goal.SharedRecordCertificate.readField] at bad
  case cons =>
    intro q k x rest _ inductionStep v guard see
    obtain ⟨h,t⟩ := Bool.and_eq_true_iff.mp guard
    by_cases same : k=l
    · have equal : x=v := by simpa [Yulang.Goal.SharedRecordCertificate.readField,same] using see
      simpa [equal] using h
    · exact inductionStep v t
        (by simpa [Yulang.Goal.SharedRecordCertificate.readField,same] using see)

private theorem record_split_closed_left {n : Nat} {f child : Fact n} {rows : List (Fact n)}
    (splitRow : splitRecord f = some rows) (closed : closedProducerLeft f) (used : child ∈ rows) :
    closedProducerLeft child := by
  unfold splitRecord at splitRow
  split at splitRow
  all_goals try contradiction
  all_goals
    split at splitRow
    · contradiction
    · cases splitRow
      simp only [projection] at used
      obtain ⟨⟨p,q⟩,fields,rfl⟩ := List.mem_map.mp used
      first
      | exact True.intro
      | obtain ⟨label,left,_⟩ := (fieldPairs_mem _ _ p q).mp fields
        exact field_is_closed _ label p closed left

private theorem structural_split_closed_left {n : Nat} {f child : Fact n} {rows : List (Fact n)}
    (read : structuralSplit f = some rows) (closed : closedProducerLeft f)
    (used : child ∈ rows) : closedProducerLeft child := by
  cases h : split f with
  | none => exact record_split_closed_left (by simpa [structuralSplit,h] using read) closed used
  | some c => exact simple_split_closed_left (by simpa [structuralSplit,h] using read) closed used

private theorem expanded_closed_left {n : Nat} (f : Fact n) (closed : closedProducerLeft f)
    (child : Fact n) (used : child ∈ expand f) : closedProducerLeft child := by
  rw [expand] at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    exact closed
  · rename_i rows read
    obtain ⟨g,_,found⟩ := List.mem_flatMap.mp used
    exact expanded_closed_left g.val
      (structural_split_closed_left (split_unread read) closed g.property) child found
termination_by factSize f
decreasing_by exact structural_smaller (split_unread (by assumption)) g.property

private theorem expanded_irreducible {n : Nat} (f child : Fact n) (used : child ∈ expand f) :
    splitUnread child = none := by
  rw [expand] at used
  split at used
  · obtain rfl := List.mem_singleton.mp used
    assumption
  · rename_i rows read
    obtain ⟨g,_,found⟩ := List.mem_flatMap.mp used
    exact expanded_irreducible g.val child found
termination_by factSize f
decreasing_by exact structural_smaller (split_unread (by assumption)) g.property

private def anchor {n : Nat} : Fact n → Nat
  | .below (.param _) _ => 1
  | _ => 0

def anchorDebt {n : Nat} (rows : List (Fact n)) : Nat :=
  (rows.map anchor).sum

private theorem no_anchor_if_closed {n : Nat} (f : Fact n) (guard : closedProducerLeft f) :
    anchor f = 0 := by
  unfold anchor
  split
  · simp [closedProducerLeft,withoutViews] at guard
  · rfl

private theorem debt_zero {n : Nat} (rows : List (Fact n)) (all : ∀ f ∈ rows, anchor f = 0) :
    anchorDebt rows = 0 := by
  induction rows with
  | nil => rfl
  | cons x xs ih =>
    simp [anchorDebt,all x List.mem_cons_self,
      (show (xs.map anchor).sum = 0 from ih
        (fun r seen => all r (List.mem_cons_of_mem _ seen)))]

private theorem source_rewrite_two_cases {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (f : Fact n) :
    ProducerCut.rewriteRow ready mark a f = f ∨
      (anchor f = 1 ∧ closedProducerLeft (ProducerCut.rewriteRow ready mark a f)) := by
  by_cases read : ready f = true
  · exact .inl (by simp [ProducerCut.rewriteRow,read])
  · cases head : ProducerCut.openUpper f with
    | none => exact .inl (by simp [ProducerCut.rewriteRow,read,head])
    | some entry =>
      obtain ⟨i,t⟩ := entry
      by_cases kept : mark i = true
      · exact .inl (by simp [ProducerCut.rewriteRow,read,head,kept])
      · refine .inr ⟨?_,?_⟩
        · rw [ProducerCut.upper_written _ _ _ head]
          rfl
        · simp only [ProducerCut.rewriteRow,read,head,kept,closedProducerLeft]
          exact lifted_closed_has_no_views _ _

private theorem replacement_cost {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (f : Fact n) (normal : splitUnread f = none) :
    anchorDebt (expand (ProducerCut.rewriteRow ready mark a f)) ≤ anchor f := by
  rcases source_rewrite_two_cases ready mark a f with equal | ⟨one,closed⟩
  · rw [equal,expand,normal]
    simp [anchorDebt]
  · rw [debt_zero _ (fun child used => no_anchor_if_closed child (expanded_closed_left _ closed _ used))]
    exact Nat.zero_le _

private theorem honest_replacement_decreases {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (f : Fact n) (changed : ProducerCut.rewriteRow ready mark a f ≠ f) :
    anchorDebt (expand (ProducerCut.rewriteRow ready mark a f)) < anchor f := by
  rcases source_rewrite_two_cases ready mark a f with equal | ⟨one,closed⟩
  · exact False.elim (changed equal)
  · rw [debt_zero _ (fun child used => no_anchor_if_closed child (expanded_closed_left _ closed _ used)),one]
    decide

/-- Each real replacement removes an original entrance. Decomposing a
closed left endpoint cannot create another bare producer entrance. -/
theorem projection_strictly_reduces {n : Nat} (ready : Fact n → Bool) (mark : Fin n → Bool)
    (a : Assignment n) (rows : List (Fact n))
    (normal : ∀ f ∈ rows, splitUnread f = none)
    (changed : ∃ f ∈ rows, ProducerCut.rewriteRow ready mark a f ≠ f) :
    anchorDebt ((rows.map (ProducerCut.rewriteRow ready mark a)).flatMap expand) <
      anchorDebt rows := by
  let rewrite := ProducerCut.rewriteRow ready mark a
  have append (xs ys : List (Fact n)) : anchorDebt (xs++ys) = anchorDebt xs + anchorDebt ys := by
    simp [anchorDebt]
  have notMore (xs : List (Fact n)) (nf : ∀ f ∈ xs, splitUnread f = none) :
      anchorDebt ((xs.map rewrite).flatMap expand) ≤ anchorDebt xs := by
    induction xs with
    | nil => exact Nat.le_refl _
    | cons x xs ih =>
      simp only [List.map_cons,List.flatMap_cons,append]
      change anchorDebt (expand (rewrite x)) + anchorDebt (List.flatMap expand (List.map rewrite xs)) ≤
        anchor x + anchorDebt xs
      exact Nat.add_le_add (replacement_cost _ _ _ _ (nf _ List.mem_cons_self))
        (ih (fun f used => nf f (List.mem_cons_of_mem _ used)))
  induction rows with
  | nil => obtain ⟨_,hit,_⟩ := changed; exact False.elim (List.not_mem_nil hit)
  | cons x xs ih =>
    have nf : ∀ f ∈ xs, splitUnread f = none := fun f used => normal f (List.mem_cons_of_mem _ used)
    obtain ⟨f,seen,new⟩ := changed
    simp only [List.map_cons,List.flatMap_cons,append]
    change anchorDebt (expand (rewrite x)) + anchorDebt (List.flatMap expand (List.map rewrite xs)) <
      anchor x + anchorDebt xs
    rcases List.mem_cons.mp seen with rfl | tail
    · exact Nat.add_lt_add_of_lt_of_le (honest_replacement_decreases _ _ _ _ new) (notMore xs nf)
    · exact Nat.add_lt_add_of_le_of_lt (replacement_cost _ _ _ _ (normal _ List.mem_cons_self))
        (ih nf ⟨f,tail,new⟩)

private theorem flatten_normal {n : Nat} (fs : List (Fact n)) :
    ∀ f ∈ fs.flatMap expand, splitUnread f = none := by
  intro f used
  obtain ⟨g,_,found⟩ := List.mem_flatMap.mp used
  exact expanded_irreducible g f found

#print axioms anchorDebt
#print axioms projection_strictly_reduces


theorem project_decreases {n : Nat} (rows out : List (Fact n))
    (normal : ∀ f ∈ rows, splitUnread f = none)
    (read : projectLowerFacts rows = some (.projected out))
    (changed : out ≠ rows) :
    anchorDebt (out.flatMap expand) < anchorDebt rows := by
  simp only [projectLowerFacts] at read
  split at read
  · split at read
    · cases read
      by_cases witness : ∃ f ∈ rows, ProducerCut.rewriteRow cutReady
          (ProducerCut.blocked cutReady rows)
          (Lower.construct (network (lowerBase (rows.filterMap readLowerFact)))) f ≠ f
      · exact projection_strictly_reduces _ _ _ _ normal witness
      · have same : (rows.map (ProducerCut.rewriteRow cutReady
              (ProducerCut.blocked cutReady rows)
              (Lower.construct (network (lowerBase (rows.filterMap readLowerFact)))))) = rows := by
          have perRow : ∀ f ∈ rows, ProducerCut.rewriteRow cutReady
              (ProducerCut.blocked cutReady rows)
              (Lower.construct (network (lowerBase (rows.filterMap readLowerFact)))) f = f :=
            fun f used => Classical.byContradiction (fun different => witness ⟨f,used,different⟩)
          have identity : rows.map (fun x : Fact n => x) = rows := by
            induction rows <;> simp_all
          exact (List.map_congr_left perRow).trans identity
        exact False.elim (changed same)
    · cases read
  · cases read

/-- Repeat the same exact cut and structural normalization to a
fixed point. Recursion is justified by the count of remaining bare
producer entrances, not a candidate or time budget. -/
def decideLoop {n : Nat} (rows : List (Fact n)) : Option Bool :=
  match decideFlat rows with
  | some answer => some answer
  | none =>
    match projectLowerFacts rows with
    | none => none
    | some .contradiction => some false
    | some (.projected out) =>
      let next := out.flatMap expand
      if _h : anchorDebt next < anchorDebt rows then decideLoop next else none
termination_by anchorDebt rows

theorem decide_loop_exact {n : Nat} (rows : List (Fact n)) (answer : Bool)
    (read : decideLoop rows = some answer) :
    answer = true ↔ WrittenSatisfiable rows := by
  rw [decideLoop] at read
  cases first : decideFlat rows with
  | some seen =>
    exact decide_flat_exact rows answer (by simpa [first] using read)
  | none =>
    cases project : projectLowerFacts rows with
    | none => simp [first,project] at read
    | some result =>
      have equivalent := project_lower_facts_exact rows result project
      cases result with
      | contradiction =>
        have fix : answer = false := by simpa [first,project] using read.symm
        subst answer
        exact ⟨fun error => False.elim (Bool.false_ne_true error),
          fun valid => False.elim (equivalent.mpr valid)⟩
      | projected out =>
        by_cases less : anchorDebt (out.flatMap expand) < anchorDebt rows
        · have next : decideLoop (out.flatMap expand) = some answer :=
            by simpa [first,project,less] using read
          exact (decide_loop_exact _ _ next).trans ((flatten_satisfiable out).trans equivalent)
        · simp [first,project,less] at read
termination_by anchorDebt rows
decreasing_by assumption

#print axioms decideLoop
#print axioms decide_loop_exact

private theorem lower_constructed_rows {n : Nat} (rows : List (LowerRow n))
    (native : Lower.nativeOnly (network (lowerBase rows)) = true)
    (fixed : fixedOkay (lowerBase rows) = true)
    (checked : Lower.check (network (lowerBase rows)) (rows.filterMap lowerSide) = true) :
    Intro.Compatible (Lower.construct (network (lowerBase rows))) ∧
      ∀ r ∈ rows, r.holds (Lower.construct (network (lowerBase rows))) := by
  let net := network (lowerBase rows)
  let side := rows.filterMap lowerSide
  obtain ⟨a,well,tests⟩ := (Lower.check_exact net side native).mp checked
  have constructed := (Lower.construct_exact net ((Lower.native_only_exact net).mp native)).mpr
    ⟨a,well⟩
  have ⟨min,max⟩ := Lower.extremal well
  have sides : ∀ f ∈ side, f.holds (Lower.construct net) :=
    fun f used => Lower.side_monotone net a min max f (tests f used)
  exact lower_rows_backward rows _ fixed constructed sides

namespace DomainCut

private def endpoint {n : Nat} : Fact n → Option (Fin n × Ty (Fin n) .demand)
  | .domain d (.param i) => some (i,d)
  | _ => none

private theorem endpoint_eq {n : Nat} (f : Fact n) (i : Fin n) (d : Ty (Fin n) .demand)
    (got : endpoint f = some (i,d)) : f = .domain d (.param i) := by
  unfold endpoint at got
  split at got
  · cases got
    rfl
  · contradiction

private def keys {n : Nat} (f : Fact n) : List Nat :=
  (endpoint f).elim (ProducerCut.writtenKeys f) fun (_,d) => GraphFreeDemand.keys d

private def mark {n : Nat} (fs : List (Fact n)) : Fin n → Bool :=
  ProducerCut.blockedWith keys cutReady fs

private def demands {n : Nat} (s : Network n) (i : Fin n) (d : Ty (Fin n) .demand) :
    List (Fact n) :=
  (Lower.domainSupplies s i).map fun p => .accepts (MonomorphicCtor.liftClosed p) d

private theorem demands_iff {n : Nat} (s : Network n) (i : Fin n) (d : Ty (Fin n) .demand)
    (a : Assignment n) :
    ConstraintLanguage.Model (demands s i d) a ↔
      ∀ p ∈ Lower.domainSupplies s i, Accepts CastTable.empty p (d.subst a) := by
  unfold demands ConstraintLanguage.Model
  rw [List.forall_mem_map]
  simp only [Fact.holds,MonomorphicCtor.subst_lift_closed]

private def rewrite {n : Nat} (s : Network n) (fs : List (Fact n)) (f : Fact n) :
    List (Fact n) :=
  if cutReady f then [f] else
  match endpoint f with
  | none => [f]
  | some (i,d) => if mark fs i then [f] else demands s i d

private theorem forward_row {n : Nat} (s : Network n) (fs : List (Fact n)) (a : Assignment n)
    (admitted : Model s a) (f : Fact n) (original : f.holds a) :
    ConstraintLanguage.Model (rewrite s fs f) a := by
  cases read : cutReady f with
  | true => simpa [rewrite,read,ConstraintLanguage.Model] using original
  | false =>
    cases hit : endpoint f with
    | none => simpa [rewrite,read,hit,ConstraintLanguage.Model] using original
    | some info =>
      obtain ⟨i,d⟩ := info
      cases stay : mark fs i with
      | true => simpa [rewrite,read,hit,stay,ConstraintLanguage.Model] using original
      | false =>
        have more : ArrowOrderExact.DomainOrder (d.subst a) (a .demand i) := by
          rw [endpoint_eq _ _ _ hit] at original
          exact original
        have compare : Subtype (.arrow (d.subst a) .unit) (.arrow (a .demand i) .unit) :=
          (ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨more,Order.subtype_refl _⟩
        have implied : ConstraintLanguage.Model (demands s i d) a :=
          (demands_iff _ _ _ _).mpr
            (fun p present => FunctionOrder.sub_arrow_accepts_argument compare
              (Lower.model_supplies_admitted admitted i p present))
        simpa [rewrite,read,hit,stay] using implied

private theorem keys_kept {n : Nat} (fs : List (Fact n)) (f : Fact n) (seen : f ∈ fs)
    (read : cutReady f = false) (i : Fin n) (h : i.val ∈ keys f) : mark fs i = true :=
  ProducerCut.residual_blocked_with keys cutReady fs f seen read i h

private theorem backward_row {n : Nat} (s : Network n) (fs : List (Fact n))
    (outside : Assignment n) (f : Fact n) (seen : f ∈ fs)
    (native : ∀ g ∈ fs, cutReady g = true → g.holds (Lower.construct s))
    (projected : ConstraintLanguage.Model (rewrite s fs f) outside) :
    f.holds (ProducerCut.reassign (mark fs) (Lower.construct s) outside) := by
  cases read : cutReady f with
  | true =>
    have unchanged : f.holds outside := by simpa [rewrite,read,ConstraintLanguage.Model] using projected
    exact ProducerCut.reassign_native_with keys cutReady _ _ _ _ seen read unchanged (native f seen read)
  | false =>
    cases hit : endpoint f with
    | none =>
      have unchanged : f.holds outside := by simpa [rewrite,read,hit,ConstraintLanguage.Model] using projected
      apply (ProducerCut.agrees f _ outside ?_).mpr unchanged
      intro j h p
      have stable := keys_kept fs f seen read j (by simpa [keys,hit] using h)
      simp [ProducerCut.reassign,stable]
    | some info =>
      obtain ⟨i,d⟩ := info
      cases stay : mark fs i with
      | true =>
        have unchanged : f.holds outside := by
          simpa [rewrite,read,hit,stay,ConstraintLanguage.Model] using projected
        apply (ProducerCut.agrees f _ outside ?_).mpr unchanged
        intro j h p
        rw [endpoint_eq _ _ _ hit] at h
        have split : j.val ∈ GraphFreeDemand.keys d ∨ j.val = i.val := by
          simpa [ProducerCut.writtenKeys,GraphFreeDemand.keys] using h
        rcases split with dep | same
        · have stable := keys_kept fs f seen read j (by simpa [keys,hit] using dep)
          simp [ProducerCut.reassign,stable]
        · have ji := Fin.ext same
          subst j
          simp [ProducerCut.reassign,stay]
      | false =>
        have remains : ConstraintLanguage.Model (demands s i d) outside := by
          simpa [rewrite,read,hit,stay] using projected
        have enough := (Lower.domain_construct_rewrite s i (d.subst outside)).mpr
          ((demands_iff _ _ _ _).mp remains)
        rw [endpoint_eq _ _ _ hit]
        change ArrowOrderExact.DomainOrder
          (d.subst (ProducerCut.reassign (mark fs) (Lower.construct s) outside))
          (ProducerCut.reassign (mark fs) (Lower.construct s) outside .demand i)
        have fixed : d.subst (ProducerCut.reassign (mark fs) (Lower.construct s) outside) =
            d.subst outside := by
          apply GraphFreeDemand.subs_agree
          intro j dep p
          have stable := keys_kept fs f seen read j (by simpa [keys,hit] using dep)
          simp [ProducerCut.reassign,stable]
        simpa [fixed,ProducerCut.reassign,stay] using enough

def project {n : Nat} (fs : List (Fact n)) : Option (List (Fact n) × Assignment n) :=
  if fs.any (fun f => !cutReady f && (endpoint f).any (fun (i,_) => !mark fs i)) then
    let work := fs.filterMap readLowerFact
    let base := lowerBase work
    let net := network base
    if Lower.nativeOnly net && (fixedOkay base && Lower.check net (work.filterMap lowerSide)) then
      some (fs.flatMap (rewrite net fs), Lower.construct net)
    else none
  else none

def restore {n : Nat} (fs : List (Fact n)) (localValue outside : Assignment n) : Assignment n :=
  ProducerCut.reassign (mark fs) localValue outside

private theorem project_triangle {n : Nat} (fs out : List (Fact n)) (localValue : Assignment n)
    (read : project fs = some (out,localValue)) :
    (∀ a : Assignment n, Intro.Compatible a → ConstraintLanguage.Model fs a →
      ConstraintLanguage.Model out a) ∧
    (∀ a : Assignment n, Intro.Compatible a → ConstraintLanguage.Model out a →
      Intro.Compatible (restore fs localValue a) ∧ ConstraintLanguage.Model fs (restore fs localValue a)) := by
  simp only [project] at read
  split at read
  · split at read
    · rename_i passes
      cases read
      obtain ⟨native,ready⟩ := Bool.and_eq_true_iff.mp passes
      obtain ⟨fixed,checked⟩ := Bool.and_eq_true_iff.mp ready
      refine ⟨?_,?_⟩
      · intro a ok model g belongs
        have held := (projected_input_exact _ _).mpr (fun f h _ => model f h)
        have localModel := (lower_rows_forward _ a ⟨ok,held⟩).2.1
        obtain ⟨f,seen,mem⟩ := List.mem_flatMap.mp belongs
        exact forward_row _ _ _ localModel _ (model f seen) g mem
      · intro a ok model
        have ⟨localCompatible,localHolds⟩ := lower_constructed_rows _ native fixed checked
        have localRows := (projected_input_exact _ _).mp localHolds
        refine ⟨ProducerCut.reassign_compatible _ _ _ localCompatible ok,?_⟩
        intro f seen
        exact backward_row _ _ _ _ seen localRows (fun g mem => model g
          (List.mem_flatMap.mpr ⟨f,seen,mem⟩))
    · contradiction
  · contradiction

theorem model_restore {n : Nat} (fs out : List (Fact n)) (localValue exterior : Assignment n)
    (read : project fs = some (out,localValue))
    (ok : Intro.Compatible exterior) (model : ConstraintLanguage.Model out exterior) :
    Intro.Compatible (restore fs localValue exterior) ∧
      ConstraintLanguage.Model fs (restore fs localValue exterior) :=
  (project_triangle _ _ _ read).2 exterior ok model

theorem project_exact {n : Nat} (fs out : List (Fact n)) (localValue : Assignment n)
    (read : project fs = some (out,localValue)) : WrittenSatisfiable out ↔ WrittenSatisfiable fs := by
  constructor
  · rintro ⟨a,ok,holds⟩
    exact ⟨restore fs localValue a,model_restore _ _ _ _ read ok holds⟩
  · rintro ⟨a,ok,holds⟩
    exact ⟨a,ok,(project_triangle _ _ _ read).1 a ok holds⟩

private def entranceCost {n : Nat} (f : Fact n) : Nat :=
  if (endpoint f).isSome then 1 else 0

/-- Number of written domain continuations, not an external work budget. -/
def debt {n : Nat} (rows : List (Fact n)) : Nat :=
  (rows.map entranceCost).sum

private def IsAcceptance {n : Nat} (f : Fact n) : Prop :=
  ∃ p d, f = .accepts p d

private theorem structural_acceptance {n : Nat} {f child : Fact n} {out : List (Fact n)}
    (prior : IsAcceptance f) (row : structuralSplit f = some out) (used : child ∈ out) :
    IsAcceptance child := by
  obtain ⟨p,d,rfl⟩ := prior
  cases first : split (.accepts p d) with
  | some leaves =>
    have same : leaves = out := by simpa [structuralSplit,first] using row
    subst out
    unfold split at first
    split at first <;> cases first
    all_goals try contradiction
    all_goals
      simp only [List.mem_cons,List.not_mem_nil,or_false] at used
      rcases used with rfl | rfl <;> exact ⟨_,_,rfl⟩
  | none =>
    have second : splitRecord (.accepts p d) = some out := by
      simpa [structuralSplit,first] using row
    unfold splitRecord at second
    split at second <;> try contradiction
    split at second
    · contradiction
    · cases second
      simp only [projection] at used
      obtain ⟨⟨l,r⟩,_,rfl⟩ := List.mem_map.mp used
      exact ⟨l,r,rfl⟩

private theorem expanded_acceptance {n : Nat} (f : Fact n) (prior : IsAcceptance f)
    (g : Fact n) (member : g ∈ expand f) : IsAcceptance g := by
  rw [expand] at member
  split at member
  · obtain rfl := List.mem_singleton.mp member
    exact prior
  · rename_i rows read
    obtain ⟨child,_,found⟩ := List.mem_flatMap.mp member
    exact expanded_acceptance child.val
      (structural_acceptance prior (split_unread read) child.property) g found
termination_by factSize f
decreasing_by exact structural_smaller (split_unread (by assumption)) child.property

private theorem debt_zero_of {n : Nat} (rows : List (Fact n))
    (empty : ∀ f ∈ rows, entranceCost f = 0) : debt rows = 0 := by
  induction rows with
  | nil => rfl
  | cons f tail ih =>
    have lower := ih (fun g h => empty g (List.mem_cons_of_mem _ h))
    simp only [debt,List.map_cons,List.sum_cons]
    rw [empty f List.mem_cons_self, show (tail.map entranceCost).sum = 0 from lower]

private theorem acceptance_debt_zero {n : Nat} (s : Network n) (i : Fin n) (d : Ty (Fin n) .demand) :
    debt ((demands s i d).flatMap expand) = 0 := by
  apply debt_zero_of
  intro child member
  obtain ⟨f,used,hit⟩ := List.mem_flatMap.mp member
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
  obtain ⟨q,e,rfl⟩ := expanded_acceptance (.accepts (MonomorphicCtor.liftClosed p) d) ⟨_,_,rfl⟩ child hit
  rfl

private theorem replacement_cost {n : Nat} (s : Network n) (scope : List (Fact n)) (f : Fact n)
    (normal : splitUnread f = none) :
    debt ((rewrite s scope f).flatMap expand) ≤ entranceCost f := by
  have alone : expand f = [f] := by rw [expand,normal]
  cases known : cutReady f with
  | true => simp [rewrite,known,alone,debt]
  | false =>
    cases found : endpoint f with
    | none => simp [rewrite,known,found,alone,debt]
    | some val =>
      obtain ⟨i,d⟩ := val
      cases saved : mark scope i with
      | true => simp [rewrite,known,found,saved,alone,debt]
      | false => simp [rewrite,known,found,saved,acceptance_debt_zero]

private theorem debt_render {n : Nat} {α : Type} (rows : List α) (g : α → List (Fact n)) :
    debt (rows.flatMap g) = (rows.map fun x => debt (g x)).sum := by
  induction rows with
  | nil => rfl
  | cons h t ih =>
    simp only [List.flatMap_cons,List.map_cons,List.sum_cons]
    have append : debt (g h ++ t.flatMap g) = debt (g h) + debt (t.flatMap g) := by
      simp only [debt,List.map_append,List.sum_append]
    rw [append,ih]

private theorem finite_sum_strict {α : Type} (rows : List α) (l r : α → Nat)
    (le : ∀ f ∈ rows, l f ≤ r f) (lt : ∃ f ∈ rows, l f < r f) :
    (rows.map l).sum < (rows.map r).sum := by
  induction rows with
  | nil => obtain ⟨_,impossible,_⟩ := lt; contradiction
  | cons p ps ih =>
    simp only [List.map_cons,List.sum_cons]
    have allTail : ∀ f ∈ ps, l f ≤ r f := fun f h => le f (List.mem_cons_of_mem _ h)
    have nonstrict : (ps.map l).sum ≤ (ps.map r).sum := by
      clear lt ih le
      induction ps with
      | nil => exact Nat.le_refl _
      | cons q qs goal =>
        simp only [List.map_cons,List.sum_cons]
        exact Nat.add_le_add (allTail q List.mem_cons_self)
          (goal (fun f h => allTail f (List.mem_cons_of_mem _ h)))
    obtain ⟨g,w,t⟩ := lt
    rcases List.mem_cons.mp w with rfl | tail
    · exact Nat.add_lt_add_of_lt_of_le t nonstrict
    · exact Nat.add_lt_add_of_le_of_lt (le p List.mem_cons_self) (ih allTail ⟨g,tail,t⟩)

theorem project_strictly_decreases {n : Nat} (fs out : List (Fact n)) (localValue : Assignment n)
    (read : project fs = some (out,localValue)) (normal : ∀ f ∈ fs, splitUnread f = none) :
    debt (out.flatMap expand) < debt fs := by
  simp only [project] at read
  split at read
  · rename_i selected
    split at read
    · cases read
      simp only [List.flatMap_assoc]
      rw [debt_render]
      apply finite_sum_strict
      · intro f seen
        exact replacement_cost _ _ _ (normal f seen)
      · obtain ⟨f,inGraph,cut⟩ := List.any_eq_true.mp selected
        obtain ⟨notReady,leave⟩ := Bool.and_eq_true_iff.mp cut
        have readNo : cutReady f = false := by simpa using notReady
        cases hit : endpoint f with
        | none => simp [hit] at leave
        | some site =>
          obtain ⟨i,d⟩ := site
          have openPort : mark fs i = false := by simpa [hit] using leave
          refine ⟨f,inGraph,?_⟩
          simp [rewrite,readNo,hit,openPort,entranceCost,acceptance_debt_zero]
    · contradiction
  · contradiction

end DomainCut

namespace DomainSaturation

private def rowsNative {n : Nat} (fs : List (Fact n)) : List (LowerRow n) :=
  fs.filterMap readLowerFact

private def graph {n : Nat} (fs : List (Fact n)) : Network n :=
  network (lowerBase (rowsNative fs))

private def offer {n : Nat} (net : Network n) (f : Fact n) : List (Fact n) :=
  if cutReady f then [] else
  match DomainCut.endpoint f with
  | none => []
  | some (i,d) => (DomainCut.demands net i d).flatMap expand

def step {n : Nat} (fs : List (Fact n)) : List (Fact n) :=
  let net := graph fs
  fs.flatMap (offer net)

private theorem step_sound {n : Nat} (fs : List (Fact n)) (a : Assignment n)
    (ok : Intro.Compatible a) (valid : ConstraintLanguage.Model fs a) :
    ConstraintLanguage.Model (step fs) a := by
  have ready := (projected_input_exact _ _).mpr (fun f h _ => valid f h)
  have native : Model (graph fs) a := (lower_rows_forward (rowsNative fs) a ⟨ok,ready⟩).2.1
  intro g generated
  obtain ⟨f,seen,produced⟩ := List.mem_flatMap.mp generated
  unfold offer at produced
  split at produced
  · contradiction
  · split at produced
    · contradiction
    · rename_i i d known
      have order : ArrowOrderExact.DomainOrder (d.subst a) (a .demand i) := by
        have original := valid f seen
        rw [DomainCut.endpoint_eq _ _ _ known] at original
        exact original
      have compatible : Subtype (.arrow (d.subst a) .unit) (.arrow (a .demand i) .unit) :=
        (ArrowOrderExact.subtype_iff _ _ _ _).mpr ⟨order,Order.subtype_refl _⟩
      exact (expand_rows_exact _ _).mpr ((DomainCut.demands_iff _ _ _ _).mpr
        (fun p used => FunctionOrder.sub_arrow_accepts_argument compatible
          (Lower.model_supplies_admitted native i p used))) _ produced

private def termPool {n : Nat} (fs : List (Fact n)) : List (Part n) :=
  (fs.flatMap fun f => f.left.subterms ++ f.right.subterms) ++
    ((List.finRange (n+n)).flatMap (graph fs).supply).flatMap fun p =>
      (Part.pos (MonomorphicCtor.liftClosed p)).subterms

private def rowPool {n : Nat} (fs : List (Fact n)) : List (Fact n) :=
  let parts := (termPool fs).eraseDups
  let pos := parts.filterMap fun | .pos t => some t | _ => none
  let neg := parts.filterMap fun | .neg t => some t | _ => none
  pos.flatMap fun p => neg.map (.accepts p)

private def shape {n : Nat} (f : Fact n) : Bool :=
  cutReady f || (DomainCut.endpoint f).isSome

def prepare {n : Nat} (fs : List (Fact n)) : Option (List (Fact n)) :=
  if fs.any (fun f => !cutReady f && (DomainCut.endpoint f).isSome) && fs.all shape then
    let done := ConstraintWorklist.close step (rowPool fs) fs
    if done.all shape && (step done).all (done.contains ·) then some done else none
  else none

private theorem prepared {n : Nat} (fs done : List (Fact n)) (read : prepare fs = some done) :
    (∀ a : Assignment n, Intro.Compatible a →
      (ConstraintLanguage.Model done a ↔ ConstraintLanguage.Model fs a)) ∧
    (∀ f ∈ done, shape f = true) ∧ (step done ⊆ done) := by
  simp only [prepare] at read
  split at read
  · split at read
    · rename_i finished
      cases read
      obtain ⟨wellFormed,closed⟩ := Bool.and_eq_true_iff.mp finished
      refine ⟨?_,List.all_eq_true.mp wellFormed,?_⟩
      · intro a ok
        constructor
        · intro doing f original
          exact doing f ((ConstraintWorklist.closed step (rowPool fs) fs).1 original)
        · intro original
          exact ConstraintWorklist.preserves step (rowPool fs) fs (fun f => f.holds a)
            original (fun set model => step_sound set a ok model)
      · intro f got
        exact List.contains_iff_mem.mp (List.all_eq_true.mp closed f got)
    · contradiction
  · contradiction

private theorem offer_is_acceptance {n : Nat} (net : Network n) (f child : Fact n)
    (hit : child ∈ offer net f) : DomainCut.IsAcceptance child := by
  unfold offer at hit
  split at hit
  · contradiction
  · split at hit
    · contradiction
    · obtain ⟨first,used,more⟩ := List.mem_flatMap.mp hit
      obtain ⟨p,_,rfl⟩ := List.mem_map.mp used
      exact DomainCut.expanded_acceptance _ ⟨_,_,rfl⟩ _ more

private theorem saturated_model {n : Nat} (done : List (Fact n))
    (native : Lower.nativeOnly (graph done) = true)
    (fixed : fixedOkay (lowerBase (rowsNative done)) = true)
    (side : Lower.check (graph done) ((rowsNative done).filterMap lowerSide) = true)
    (all : ∀ f ∈ done, shape f = true) (closed : step done ⊆ done) :
    Intro.Compatible (Lower.construct (graph done)) ∧
      ConstraintLanguage.Model done (Lower.construct (graph done)) := by
  let a := Lower.construct (graph done)
  obtain ⟨ok,fromNative⟩ := lower_constructed_rows (rowsNative done) native fixed side
  have ready := (projected_input_exact _ _).mp fromNative
  refine ⟨ok,?_⟩
  intro f seen
  cases nativeRow : cutReady f with
  | true => exact ready f seen nativeRow
  | false =>
    have detected : (DomainCut.endpoint f).isSome = true := by simpa [shape,nativeRow] using all f seen
    obtain ⟨⟨i,d⟩,hit⟩ := Option.isSome_iff_exists.mp detected
    have constraints : ConstraintLanguage.Model ((DomainCut.demands (graph done) i d).flatMap expand) a := by
      intro g derived
      have reached : g ∈ offer (graph done) f := by simpa [offer,nativeRow,hit] using derived
      have inside : g ∈ done := closed (List.mem_flatMap.mpr ⟨f,seen,reached⟩)
      obtain ⟨p,q,acceptance⟩ := offer_is_acceptance _ _ _ reached
      exact ready g inside (by simpa [shape,acceptance,DomainCut.endpoint] using all g inside)
    have admitted := (DomainCut.demands_iff _ _ _ _).mp ((expand_rows_exact _ _).mp constraints)
    rw [DomainCut.endpoint_eq _ _ _ hit]
    exact (Lower.domain_construct_rewrite _ _ _).mpr admitted

/-- A syntactically closed worklist returns one canonical assignment or
a certified native contradiction. If the finite pool failed to cover a
derived row, or non-domain residue remains, it is still visibly unknown. -/
def outcome {n : Nat} (fs : List (Fact n)) : Option (Option (Assignment n)) := do
  let done ← prepare fs
  let native := rowsNative done
  let base := lowerBase native
  let net := graph done
  if Lower.nativeOnly net then
    if fixedOkay base && Lower.check net (native.filterMap lowerSide)
    then some (some (Lower.construct net)) else some none
  else none

theorem outcome_spec {n : Nat} (fs : List (Fact n)) (answer : Option (Assignment n))
    (read : outcome fs = some answer) :
    match answer with
    | none => ¬ WrittenSatisfiable fs
    | some a => Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases finish : prepare fs with
  | none => simp [outcome,finish] at read
  | some done =>
    obtain ⟨models,all,closed⟩ := prepared _ _ finish
    let nativeRows := rowsNative done
    let net := graph done
    have arrived : (if Lower.nativeOnly net then
        if fixedOkay (lowerBase nativeRows) && Lower.check net (nativeRows.filterMap lowerSide)
        then some (some (Lower.construct net)) else some none
        else none) = some answer := by
      unfold outcome at read
      rw [finish] at read
      exact read
    by_cases native : Lower.nativeOnly net = true
    · rw [ite_eq_left native] at arrived
      by_cases ok : (fixedOkay (lowerBase nativeRows) && Lower.check net (nativeRows.filterMap lowerSide)) = true
      · rw [ite_eq_left ok] at arrived
        have same : some (Lower.construct net) = answer := Option.some.inj arrived
        subst answer
        obtain ⟨fixed,side⟩ := Bool.and_eq_true_iff.mp ok
        obtain ⟨compatible,valid⟩ := saturated_model done native fixed side all closed
        exact ⟨compatible,(models _ compatible).mp valid⟩
      · rw [ite_eq_right ok] at arrived
        have same : none = answer := Option.some.inj arrived
        subst answer
        rintro ⟨a,compatible,valid⟩
        have old := (models a compatible).mpr valid
        have localRows := (projected_input_exact _ _).mpr (fun f seen _ => old f seen)
        obtain ⟨fixed,model,conditions⟩ := lower_rows_forward nativeRows a ⟨compatible,localRows⟩
        exact ok (Bool.and_eq_true_iff.mpr ⟨fixed,(Lower.check_exact net _ native).mpr ⟨a,model,conditions⟩⟩)
    · rw [ite_eq_right native] at arrived
      contradiction

end DomainSaturation



namespace BottomCut

/-- For every native comparison form, recognize only an endpoint whose
bottom assignment makes the whole comparison automatic. This does not
inspect the other written type, regardless of its structure or variables. -/
def anchor {n : Nat} : Fact n → Option (Fin n)
  | .below (.param i) _ | .emptyBelow (.param i) _ | .accepts (.param i) _
  | .observes (.param i) _ | .domain _ (.param i) | .emptyDomain _ (.param i)
  | .callArgument (.param i) _ | .callOutput (.param i) _ => some i
  | _ => none

theorem anchor_sound {n : Nat} (f : Fact n) (i : Fin n) (a : Assignment n)
    (found : anchor f = some i) (bottom : ∀ p, a p i = .never) : f.holds a := by
  have P := bottom .producer
  have D := bottom .demand
  cases f <;> simp only [anchor] at found
  case below l r =>
    cases l <;> cases found
    change Subtype (a .producer i) (r.subst a)
    rw [P]
    exact Order.never_is_bottom _
  case emptyBelow l r =>
    cases l <;> cases found
    change ∀ d, Accepts CastTable.empty (r.subst a) d → Accepts CastTable.empty (a .producer i) d
    rw [P]
    exact fun d _ => Order.never_accepts_all_demands _ d
  case atomicFrom => contradiction
  case accepts l r =>
    cases l <;> cases found
    change Accepts CastTable.empty (a .producer i) (r.subst a)
    rw [P]
    exact Order.never_accepts_all_demands _ _
  case observes l r =>
    cases l <;> cases found
    change ∀ c k q, Probe.holdsAt c k (r.subst a) q → Probe.holdsAt c k (a .demand i) q
    rw [D]
    exact fun c k q _ => FunctionOrder.neverProbe c k q
  case domain l r =>
    cases r <;> cases found
    change ArrowOrderExact.DomainOrder (l.subst a) (a .demand i)
    rw [D]
    exact ((ArrowOrderExact.subtype_iff (l.subst a) .never .unit .unit).mp
      (FunctionOrder.arrow_domain .unit fun k q _ => FunctionOrder.neverProbe _ k q)).1
  case emptyDomain l r =>
    cases r <;> cases found
    change ∀ v, Accepts CastTable.empty v (a .demand i) → Accepts CastTable.empty v (l.subst a)
    rw [D]
    exact fun v accepts k q _ => accepts k q (FunctionOrder.neverProbe _ k q)
  case callArgument l r =>
    cases l <;> cases found
    change Accepts CastTable.empty (a .producer i) (.arrow (r.subst a) .any)
    rw [P]
    exact Order.never_accepts_all_demands _ _
  case callOutput l r =>
    cases l <;> cases found
    change ∀ k q, Probe.holdsAt CastTable.empty k (r.subst a) q →
      Probe.holdsAt CastTable.empty k (a .producer i) (.call .never q)
    rw [P]
    exact fun k q _ => FunctionOrder.neverProbe _ k _

private def init {n : Nat} (rows : List (Fact n)) (i : Fin n) : Bool :=
  rows.any fun f => (anchor f).isNone && (ProducerCut.writtenKeys f).contains i.val

/-- Read edges backwards: a variable is protected whenever permitting
bottom would change a retained row; a retained anchored row propagates
protection from its anchor to each variable used by the row. -/
private def arcs {n : Nat} (rows : List (Fact n)) : List (Fin n × Fin n) :=
  rows.flatMap fun f =>
    match anchor f with
    | none => []
    | some i => ((List.finRange n).filter fun j => (ProducerCut.writtenKeys f).contains j.val).map fun j => (j,i)

private def seed {n : Nat} (rows : List (Fact n)) (i : Fin n) : List Demand :=
  if init rows i then [.int] else []

def blockedSlots {n : Nat} (rows : List (Fact n)) : Fin n → Bool :=
  let table := directClosure (arcs rows) (seed rows)
  fun i => relayMarkerPresent table i .int

private theorem protected_exact {n : Nat} (rows : List (Fact n)) (i : Fin n) :
    blockedSlots rows i = true ↔
      ∃ j, DirectReaches (fun u v => (u,v) ∈ arcs rows) i j ∧ init rows j = true := by
  rw [blockedSlots,relay_marker_present_exact]
  have move : (i,.int) ∈ directClosure (arcs rows) (seed rows) ↔
      Ty.int ∈ directNeeds (arcs rows) (seed rows) i := by
    constructor
    · intro seen
      exact List.mem_filterMap.mpr ⟨(i,.int),seen,by simp⟩
    · intro seen
      obtain ⟨⟨u,v⟩,used,eq⟩ := List.mem_filterMap.mp seen
      by_cases hit : u=i
      · subst u
        simp at eq
        subst v
        exact used
      · simp [hit] at eq
  rw [move,direct_needs_exact]
  constructor
  · rintro ⟨j,walk,mark⟩
    refine ⟨j,walk,?_⟩
    by_cases live : init rows j = true
    · exact live
    · simp [seed,live] at mark
  · rintro ⟨j,walk,initial⟩
    exact ⟨j,walk,by simp [seed,initial]⟩

def kept {n : Nat} (rows : List (Fact n)) : List (Fact n) :=
  rows.filter fun f => (anchor f).elim true (blockedSlots rows)

private theorem still_protected {n : Nat} (rows : List (Fact n)) (f : Fact n)
    (keep : f ∈ kept rows) (j : Fin n) (reads : j.val ∈ ProducerCut.writtenKeys f) :
    blockedSlots rows j = true := by
  obtain ⟨given,rule⟩ := List.mem_filter.mp keep
  cases holds : anchor f with
  | none =>
    apply (protected_exact rows j).mpr
    exact ⟨j,.reflexive j,List.any_eq_true.mpr ⟨f,given,by simp [holds,reads]⟩⟩
  | some i =>
    have touch : (j,i) ∈ arcs rows := by
      apply List.mem_flatMap.mpr
      exact ⟨f,given,by simp [holds,reads]⟩
    have h : blockedSlots rows i = true := by simpa [holds] using rule
    obtain ⟨finish,walk,start⟩ := (protected_exact rows i).mp h
    exact (protected_exact rows j).mpr ⟨finish,.step touch walk,start⟩

def restore {n : Nat} (rows : List (Fact n)) (a : Assignment n) : Assignment n :=
  ProducerCut.reassign (blockedSlots rows) (fun _ _ => .never) a

theorem restore_model {n : Nat} (rows : List (Fact n)) (a : Assignment n)
    (compatible : Intro.Compatible a) (validated : ConstraintLanguage.Model (kept rows) a) :
    Intro.Compatible (restore rows a) ∧ ConstraintLanguage.Model rows (restore rows a) := by
  refine ⟨ProducerCut.reassign_compatible _ _ _ (fun _ c k q _ => FunctionOrder.neverProbe c k q) compatible,?_⟩
  intro f inRows
  by_cases remain : f ∈ kept rows
  · apply (ProducerCut.agrees f a _ ?_).mp (validated f remain)
    intro i read p
    simp [restore,ProducerCut.reassign,still_protected rows f remain i read]
  · cases hit : anchor f with
    | none => exact False.elim (remain (List.mem_filter.mpr ⟨inRows,by simp [hit]⟩))
    | some i =>
      have away : blockedSlots rows i = false := by
        cases result : blockedSlots rows i
        · rfl
        · exact False.elim (remain (List.mem_filter.mpr ⟨inRows,by simp [hit,result]⟩))
      exact anchor_sound f i _ hit (fun p => by simp [restore,ProducerCut.reassign,away])

theorem satisfiable_iff {n : Nat} (rows : List (Fact n)) :
    WrittenSatisfiable (kept rows) ↔ WrittenSatisfiable rows := by
  constructor
  · rintro ⟨a,ok,valid⟩
    exact ⟨restore rows a,restore_model rows a ok valid⟩
  · rintro ⟨a,ok,valid⟩
    exact ⟨a,ok,fun f h => valid f (List.mem_filter.mp h).1⟩

end BottomCut

/-- Reapply the same signed-domain cut only while the number of
written domain entrances strictly decreases. Unsupported residuals
stay unknown rather than being rejected by a fixed search budget. -/
def solveDomains {n : Nat} (rows : List (Fact n)) : Option Bool :=
  match decideLoop rows with
  | some answer => some answer
  | none =>
    match DomainCut.project rows with
    | none => none
    | some (out,_) =>
      let next := out.flatMap expand
      if _h : DomainCut.debt next < DomainCut.debt rows then solveDomains next else none
termination_by DomainCut.debt rows

theorem solve_domains_exact {n : Nat} (rows : List (Fact n)) (answer : Bool)
    (read : solveDomains rows = some answer) : answer = true ↔ WrittenSatisfiable rows := by
  rw [solveDomains] at read
  cases prior : decideLoop rows with
  | some v => exact decide_loop_exact _ _ (by simpa [prior] using read)
  | none =>
    cases hit : DomainCut.project rows with
    | none => simp [prior,hit] at read
    | some form =>
      obtain ⟨out,localValue⟩ := form
      by_cases smaller : DomainCut.debt (out.flatMap expand) < DomainCut.debt rows
      · have checked : solveDomains (out.flatMap expand) = some answer :=
          by simpa [prior,hit,smaller] using read
        exact (solve_domains_exact _ _ checked).trans
          ((flatten_satisfiable out).trans (DomainCut.project_exact _ _ _ hit))
      · simp [prior,hit,smaller] at read
termination_by DomainCut.debt rows
decreasing_by assumption

/-- Keep proven cut results and use finite simultaneous lower saturation
when opaque endpoints are mutually dependent. -/
private def decidePreparedDomains {n : Nat} (rows : List (Fact n)) : Option Bool :=
  (solveDomains rows).orElse fun _ => (DomainSaturation.outcome rows).map Option.isSome

private theorem decide_prepared_domains_exact {n : Nat} (rows : List (Fact n)) (answer : Bool)
    (read : decidePreparedDomains rows = some answer) :
    answer = true ↔ WrittenSatisfiable rows := by
  cases prev : solveDomains rows with
  | some v => exact solve_domains_exact _ _ (by simpa [decidePreparedDomains,prev] using read)
  | none =>
    cases result : DomainSaturation.outcome rows with
    | none => simp [decidePreparedDomains,prev,result] at read
    | some resultValue =>
      have known := DomainSaturation.outcome_spec rows resultValue result
      cases resultValue with
      | none =>
        have no : answer = false := by simpa [decidePreparedDomains,prev,result] using read.symm
        subst answer
        exact ⟨fun e => False.elim (Bool.false_ne_true e),fun ex => False.elim (known ex)⟩
      | some model =>
        have yes : answer = true := by simpa [decidePreparedDomains,prev,result] using read.symm
        subst answer
        exact ⟨fun _ => ⟨model,known⟩,fun _ => rfl⟩

def decideNormalizedFacts {n : Nat} (fs : List (Fact n)) : Option Bool :=
  decidePreparedDomains (BottomCut.kept (fs.flatMap expand))

theorem decide_normalized_facts_exact {n : Nat} (fs : List (Fact n)) (answer : Bool)
    (read : decideNormalizedFacts fs = some answer) :
    answer = true ↔ ∃ a : Assignment n, Intro.Compatible a ∧ ConstraintLanguage.Model fs a :=
  (decide_prepared_domains_exact _ _ read).trans ((BottomCut.satisfiable_iff _).trans (flatten_satisfiable fs))

private def nativeWitness {n : Nat} (fs : List (Fact n)) : Option (Assignment n) := do
  let rows ← readLowerRows fs
  let base := lowerBase rows
  let net := network base
  if Lower.nativeOnly net && fixedOkay base && Lower.check net (rows.filterMap lowerSide)
  then some (Lower.construct net) else none

private theorem native_witness_sound {n : Nat} (fs : List (Fact n)) (a : Assignment n)
    (read : nativeWitness fs = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases got : readLowerRows fs with
  | none => simp [nativeWitness,got] at read
  | some rows =>
    have guards : ((Lower.nativeOnly (network (lowerBase rows)) = true ∧
        fixedOkay (lowerBase rows) = true) ∧
        Lower.check (network (lowerBase rows)) (rows.filterMap lowerSide) = true) ∧
        Lower.construct (network (lowerBase rows)) = a := by
      simpa [nativeWitness,got] using read
    obtain ⟨⟨⟨native,fixed⟩,checked⟩,same⟩ := guards
    subst a
    obtain ⟨coherent,rowsOK⟩ := lower_constructed_rows rows native fixed checked
    exact ⟨coherent,(read_lower_rows_exact _ _ _ got).mp rowsOK⟩

private theorem native_witness_present {n : Nat} (fs : List (Fact n))
    (read : decideLowerFacts fs = some true) : (nativeWitness fs).isSome = true := by
  cases got : readLowerRows fs with
  | none => simp [decideLowerFacts,got] at read
  | some rows =>
    let base := lowerBase rows
    let net := network base
    by_cases native : Lower.nativeOnly net = true
    · have good : (fixedOkay base && Lower.check net (rows.filterMap lowerSide)) = true := by
        simpa [decideLowerFacts,got,base,net,native] using read
      obtain ⟨fixed,check⟩ := Bool.and_eq_true_iff.mp good
      simp [nativeWitness,got,base,net,native,fixed,check]
    · simp [decideLowerFacts,got,base,net,native] at read

private def pressureWitness {n : Nat} (fs : List (Fact n)) : Option (Assignment n) := do
  let rows ← readFacts fs
  if fixedOkay rows && check (network rows)
  then some (solve (network rows)) else none

private theorem pressure_witness_sound {n : Nat} (fs : List (Fact n)) (a : Assignment n)
    (read : pressureWitness fs = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases got : readFacts fs with
  | none => simp [pressureWitness,got] at read
  | some rows =>
    have guards : (fixedOkay rows = true ∧ check (network rows) = true) ∧
        solve (network rows) = a := by simpa [pressureWitness,got] using read
    obtain ⟨⟨fixed,verified⟩,same⟩ := guards
    subst a
    have ⟨coherent,rowsOK⟩ := typed_network_solved rows fixed verified
    exact ⟨coherent,(read_facts_exact _ _ _ got).mp rowsOK⟩

private theorem pressure_witness_present {n : Nat} (fs : List (Fact n))
    (read : decideFacts fs = some true) : (pressureWitness fs).isSome = true := by
  cases got : readFacts fs with
  | none => simp [decideFacts,got] at read
  | some rows =>
    have ok : (fixedOkay rows && check (network rows)) = true := by
      simpa [decideFacts,got] using read
    obtain ⟨fixed,verified⟩ := Bool.and_eq_true_iff.mp ok
    simp [pressureWitness,got,fixed,verified]

private def flatWitness {n : Nat} (fs : List (Fact n)) : Option (Assignment n) :=
  (nativeWitness fs).orElse (fun _ => pressureWitness fs)

private theorem flat_witness_sound {n : Nat} (fs : List (Fact n)) (a : Assignment n)
    (read : flatWitness fs = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  cases first : nativeWitness fs with
  | none => exact pressure_witness_sound _ _ (by simpa [flatWitness,first] using read)
  | some w => exact native_witness_sound _ _ (by simpa [flatWitness,first] using read)

private theorem flat_witness_present {n : Nat} (fs : List (Fact n))
    (read : decideFlat fs = some true) : (flatWitness fs).isSome = true := by
  cases attempt : nativeWitness fs with
  | some w => simp [flatWitness,attempt]
  | none =>
    cases route : decideLowerFacts fs with
    | none =>
      have got : decideFacts fs = some true := by simpa [decideFlat,route] using read
      simpa [flatWitness,attempt] using pressure_witness_present fs got
    | some yes =>
      have only : yes = true := by simpa [decideFlat,route] using read
      subst yes
      have impossible := native_witness_present _ route
      simp [attempt] at impossible

/-- The image of a cut is solved in the same exterior coordinates.
Restore the original signed variables, using the one canonical
assignment of the native subnetwork at the replaced entrances. -/
def restoreLowerFacts {n : Nat} (fs : List (Fact n)) (a : Assignment n) : Assignment n :=
  let work := fs.filterMap readLowerFact
  let localValue := Lower.construct (network (lowerBase work))
  ProducerCut.reassign (ProducerCut.blocked cutReady fs) localValue a

theorem restore_lower_facts_sound {n : Nat} (fs out : List (Fact n)) (a : Assignment n)
    (read : projectLowerFacts fs = some (.projected out))
    (coherent : Intro.Compatible a) (valid : ConstraintLanguage.Model out a) :
    Intro.Compatible (restoreLowerFacts fs a) ∧
      ConstraintLanguage.Model fs (restoreLowerFacts fs a) := by
  simp only [projectLowerFacts] at read
  split at read
  · rename_i native
    split at read
    · rename_i works
      cases read
      obtain ⟨fixed,checked⟩ := Bool.and_eq_true_iff.mp works
      have ⟨localOK,localRows⟩ := lower_constructed_rows (fs.filterMap readLowerFact) native fixed checked
      refine ⟨ProducerCut.reassign_compatible _ _ _ localOK coherent,?_⟩
      intro f seen
      exact ProducerCut.rebuild_row _ _ _ _ _ seen ((projected_input_exact _ _).mp localRows)
        (valid _ (List.mem_map.mpr ⟨f,seen,rfl⟩))
    · cases read
  · cases read

/-- The same successful fixed-point decision, with its actual finite
assignment recovered through the previously used cuts. No choice or
second search is used to pick an exterior or interior assignment. -/
def witnessLoop {n : Nat} (rows : List (Fact n)) : Option (Assignment n) :=
  match decideFlat rows with
  | some true => flatWitness rows
  | some false => none
  | none =>
    match projectLowerFacts rows with
    | some (.projected out) =>
      let next := out.flatMap expand
      if _h : anchorDebt next < anchorDebt rows
      then (witnessLoop next).map (restoreLowerFacts rows) else none
    | _ => none
termination_by anchorDebt rows

theorem witness_loop_sound {n : Nat} (rows : List (Fact n)) (a : Assignment n)
    (read : witnessLoop rows = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model rows a := by
  rw [witnessLoop] at read
  cases decided : decideFlat rows with
  | some answer =>
    cases answer
    · simp [decided] at read
    · exact flat_witness_sound _ _ (by simpa [decided] using read)
  | none =>
    cases projection : projectLowerFacts rows with
    | none => simp [decided,projection] at read
    | some outcome =>
      cases outcome
      case contradiction => simp [decided,projection] at read
      case projected out =>
        by_cases less : anchorDebt (out.flatMap expand) < anchorDebt rows
        · have got : (witnessLoop (out.flatMap expand)).map (restoreLowerFacts rows) = some a :=
            by simpa [decided,projection,less] using read
          cases result : witnessLoop (out.flatMap expand) with
          | none => simp [result] at got
          | some exterior =>
            have eq : restoreLowerFacts rows exterior = a := by simpa [result] using got
            subst a
            have ⟨compatible,valid⟩ := witness_loop_sound _ _ result
            exact restore_lower_facts_sound _ _ _ projection compatible ((expand_rows_exact _ _).mp valid)
        · simp [decided,projection,less] at read
termination_by anchorDebt rows
decreasing_by assumption

theorem witness_loop_present {n : Nat} (rows : List (Fact n)) (yes : decideLoop rows = some true) :
    (witnessLoop rows).isSome = true := by
  rw [decideLoop] at yes
  rw [witnessLoop]
  cases decided : decideFlat rows with
  | some answer =>
    cases answer
    · simp [decided] at yes
    · exact flat_witness_present _ decided
  | none =>
    cases projection : projectLowerFacts rows with
    | none => simp [decided,projection] at yes
    | some outcome =>
      cases outcome
      case contradiction => simp [decided,projection] at yes
      case projected out =>
        by_cases less : anchorDebt (out.flatMap expand) < anchorDebt rows
        · have got : decideLoop (out.flatMap expand) = some true :=
            by simpa [decided,projection,less] using yes
          have has := witness_loop_present _ got
          simpa [less,Option.isSome_map] using has
        · simp [decided,projection,less] at yes
termination_by anchorDebt rows
decreasing_by assumption

def domainWitness {n : Nat} (rows : List (Fact n)) : Option (Assignment n) :=
  match decideLoop rows with
  | some _ => witnessLoop rows
  | none =>
    match DomainCut.project rows with
    | none => none
    | some (out,localValue) =>
      let next := out.flatMap expand
      if _h : DomainCut.debt next < DomainCut.debt rows then
        (domainWitness next).map (DomainCut.restore rows localValue)
      else none
termination_by DomainCut.debt rows

theorem domain_witness_sound {n : Nat} (rows : List (Fact n)) (a : Assignment n)
    (read : domainWitness rows = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model rows a := by
  rw [domainWitness] at read
  cases prior : decideLoop rows with
  | some v => exact witness_loop_sound _ _ (by simpa [prior] using read)
  | none =>
    cases hit : DomainCut.project rows with
    | none => simp [prior,hit] at read
    | some form =>
      obtain ⟨out,localValue⟩ := form
      by_cases smaller : DomainCut.debt (out.flatMap expand) < DomainCut.debt rows
      · cases w : domainWitness (out.flatMap expand) with
        | none => simp [prior,hit,smaller,w] at read
        | some outside =>
          have eq : DomainCut.restore rows localValue outside = a := by
            simpa [prior,hit,smaller,w] using read
          subst a
          have ⟨ok,checks⟩ := domain_witness_sound _ _ w
          exact DomainCut.model_restore _ _ _ _ hit ok ((expand_rows_exact _ _).mp checks)
      · simp [prior,hit,smaller] at read
termination_by DomainCut.debt rows
decreasing_by assumption

theorem domain_witness_present {n : Nat} (rows : List (Fact n))
    (yes : solveDomains rows = some true) : (domainWitness rows).isSome = true := by
  rw [solveDomains] at yes
  rw [domainWitness]
  cases prior : decideLoop rows with
  | some value =>
    have found : decideLoop rows = some true := by
      have eq : value = true := by simpa [prior] using yes
      simpa [eq] using prior
    simpa [prior] using witness_loop_present rows found
  | none =>
    cases hit : DomainCut.project rows with
    | none => simp [prior,hit] at yes
    | some form =>
      obtain ⟨out,localValue⟩ := form
      by_cases smaller : DomainCut.debt (out.flatMap expand) < DomainCut.debt rows
      · have found : solveDomains (out.flatMap expand) = some true := by
          simpa [prior,hit,smaller] using yes
        simpa [prior,hit,smaller,Option.isSome_map] using
          domain_witness_present (out.flatMap expand) found
      · simp [prior,hit,smaller] at yes
termination_by DomainCut.debt rows
decreasing_by assumption

private def preparedWitness {n : Nat} (rows : List (Fact n)) : Option (Assignment n) :=
  match solveDomains rows with
  | some _ => domainWitness rows
  | none => (DomainSaturation.outcome rows).bind id

private theorem prepared_witness_sound {n : Nat} (rows : List (Fact n)) (a : Assignment n)
    (read : preparedWitness rows = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model rows a := by
  cases prior : solveDomains rows with
  | some _ => exact domain_witness_sound _ _ (by simpa [preparedWitness,prior] using read)
  | none =>
    cases out : DomainSaturation.outcome rows with
    | none => simp [preparedWitness,prior,out] at read
    | some model =>
      have hit : model = some a := by simpa [preparedWitness,prior,out] using read
      subst model
      exact DomainSaturation.outcome_spec _ _ out

private theorem prepared_witness_present {n : Nat} (rows : List (Fact n))
    (yes : decidePreparedDomains rows = some true) : (preparedWitness rows).isSome = true := by
  cases prior : solveDomains rows with
  | some _ =>
    have sound : solveDomains rows = some true := by simpa [decidePreparedDomains,prior] using yes
    simpa [preparedWitness,prior] using domain_witness_present _ sound
  | none =>
    cases out : DomainSaturation.outcome rows with
    | none => simp [decidePreparedDomains,prior,out] at yes
    | some model => simpa [preparedWitness,decidePreparedDomains,prior,out] using yes

def witnessNormalizedFacts {n : Nat} (fs : List (Fact n)) : Option (Assignment n) :=
  let rows := fs.flatMap expand
  (preparedWitness (BottomCut.kept rows)).map (BottomCut.restore rows)

theorem witness_normalized_sound {n : Nat} (fs : List (Fact n)) (a : Assignment n)
    (read : witnessNormalizedFacts fs = some a) :
    Intro.Compatible a ∧ ConstraintLanguage.Model fs a := by
  unfold witnessNormalizedFacts at read
  cases got : preparedWitness (BottomCut.kept (fs.flatMap expand)) with
  | none => simp [got] at read
  | some external =>
    have eq : BottomCut.restore (fs.flatMap expand) external = a := by
      simpa [got] using read
    subst a
    have ⟨compatible,valid⟩ := prepared_witness_sound _ _ got
    obtain ⟨here,holds⟩ := BottomCut.restore_model _ _ compatible valid
    exact ⟨here,(expand_rows_exact _ _).mp holds⟩

theorem witness_normalized_present {n : Nat} (fs : List (Fact n))
    (yes : decideNormalizedFacts fs = some true) :
    (witnessNormalizedFacts fs).isSome = true := by
  have ok := prepared_witness_present _ yes
  simpa [witnessNormalizedFacts,Option.isSome_map] using ok

#print axioms restoreLowerFacts
#print axioms witnessNormalizedFacts
#print axioms witness_normalized_sound
#print axioms witness_normalized_present

def decide (s : Scheme) : Option Bool :=
  decideNormalizedFacts (facts s)

theorem decide_exact (s : Scheme) (answer : Bool) (read : decide s = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  rw [decide_normalized_facts_exact _ _ read]
  constructor
  · rintro ⟨a,_,valid⟩
    exact ⟨s.body.subst a,(instance_exact _ _).mpr ⟨a,valid,rfl⟩⟩
  · rintro ⟨t,existsInst⟩
    obtain ⟨a,valid,_⟩ := (instance_exact _ _).mp existsInst
    exact ⟨a,((model_exact _ _).mp valid).1,valid⟩

#print axioms decide
#print axioms decide_exact
#print axioms decide_facts_exact

end SignedPressure

private def signedOutputDecision (s prepared : Scheme) : Option Bool :=
  (SignedPressure.decide prepared).orElse (fun _ => SignedPressure.decide s)

private theorem signed_output_decision_exact (s : Scheme) (answer : Bool)
    (read : signedOutputDecision s (prepareOutputDecision s) = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  cases prepared : SignedPressure.decide (prepareOutputDecision s) with
  | none =>
    exact SignedPressure.decide_exact s answer (by simpa [signedOutputDecision,prepared] using read)
  | some seen =>
    have known : SignedPressure.decide (prepareOutputDecision s) = some answer := by
      simpa [signedOutputDecision,prepared] using read
    exact (SignedPressure.decide_exact _ _ known).trans (prepare_output_decision_exact s)

private def resolveWrittenOutput {n : Nat} (s prepared : Scheme) : Option (OutputNetwork n) → Option Bool
  | some g => some (checkOutputNetwork g)
  | none =>
    match signedOutputDecision s prepared with
    | some verdict => some verdict
    | none => if detectsSaturatedClash s then some false else none

/-- Read the residual into a constructive common graph. Direct signed
bounds use the shared pressure closure; any remaining opaque structure
keeps the sound rejection from the existing finite saturation. -/
def checkWrittenOutputGraph (s : Scheme) : Option Bool :=
  let prepared := prepareOutputDecision s
  resolveWrittenOutput s prepared (readOutputNetwork prepared)

theorem check_written_output_graph_on_readable (s : Scheme)
    (g : OutputNetwork (prepareWrittenOutput s).parameters)
    (h : readOutputNetwork (prepareWrittenOutput s) = some g) :
    checkWrittenOutputGraph s = some (checkOutputNetwork g) := by
  have ready : (readOutputNetwork (prepareWrittenOutput s)).isSome = true := by rw [h]; rfl
  unfold checkWrittenOutputGraph
  rw [prepare_output_decision_keeps_readable s ready]
  change resolveWrittenOutput s (prepareWrittenOutput s) (readOutputNetwork (prepareWrittenOutput s)) = _
  rw [h]
  rfl

theorem check_written_output_graph_exact (s : Scheme) (answer : Bool)
    (read : checkWrittenOutputGraph s = some answer) :
    answer = true ↔ ∃ t, s.Instance t := by
  cases h : readOutputNetwork (prepareOutputDecision s) with
  | none =>
    cases signed : signedOutputDecision s (prepareOutputDecision s) with
    | some v =>
      have eq : v = answer := by
        simpa [checkWrittenOutputGraph,resolveWrittenOutput,h,signed] using read
      rw [← eq]
      exact signed_output_decision_exact _ _ signed
    | none =>
      by_cases clash : detectsSaturatedClash s = true
      · have eq : answer = false := by
          simpa [checkWrittenOutputGraph,resolveWrittenOutput,h,signed,clash] using read.symm
        subst answer
        exact ⟨fun yes => False.elim (Bool.false_ne_true yes),
          fun model => False.elim (detects_saturated_clash_sound s clash model)⟩
      · simp [checkWrittenOutputGraph,resolveWrittenOutput,h,signed,clash] at read
  | some g =>
    have eq : checkOutputNetwork g = answer := by simpa [checkWrittenOutputGraph,resolveWrittenOutput,h] using read
    rw [← eq,check_output_network_exact g (prepareOutputDecision s).body]
    exact (exists_congr (read_output_network_instances _ g h)).trans (prepare_output_decision_exact s)

#print axioms prepareOutputDecision
#print axioms prepare_output_decision_exact

def checkWrittenOutputFibre (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters) : Option Bool :=
  checkWrittenOutputGraph (externallyFixed s sel base)

theorem check_written_output_fibre_exact (s : Scheme) (sel : Fin s.parameters → Bool)
    (base : Assignment s.parameters) (outer : OutsideCoherent sel base) (answer : Bool)
    (read : checkWrittenOutputFibre s sel base = some answer) :
    answer = true ↔ ∃ a, keepsOutside sel base a ∧ Model (facts s) a := by
  rw [check_written_output_graph_exact _ _ read]
  constructor
  · rintro ⟨t,certified⟩
    obtain ⟨a,fixed,model,_⟩ := (externally_fixed_instance_exact s sel base outer t).mp certified
    exact ⟨a,fixed,model⟩
  · rintro ⟨a,fixed,model⟩
    exact ⟨_,(externally_fixed_instance_exact s sel base outer _).mpr ⟨a,fixed,model,rfl⟩⟩

#print axioms readOutputNetwork
#print axioms read_output_network_instances
#print axioms checkWrittenOutputGraph
#print axioms check_written_output_graph_exact
#print axioms check_written_output_fibre_exact

end Yulang.Goal.ConstraintLanguage


namespace Yulang.Goal.ConstraintLanguage

/-- Replacing a cap by an observationally equal, ordered pool representative
does not change a future derivative: it finds the same path and its result
again has equal observations in every cast table. -/
theorem walk_output_respects_observations (p p' q : MonoTy) (path : OutputPath)
    (same : ∀ c k obs, Probe.holdsAt c k p obs ↔ Probe.holdsAt c k p' obs)
    (read : walkOutput p path = some q) :
    ∃ q', walkOutput p' path = some q' ∧
      ∀ c k obs, Probe.holdsAt c k q obs ↔ Probe.holdsAt c k q' obs := by
  have looks : Probe.holdsAt CastTable.empty 0 p (outputProbe path .trivial) :=
    (walk_output_exact _ _ _ _ _).mpr ⟨q,read,CastExtension.triv _ _ _⟩
  obtain ⟨q',read',_⟩ := (walk_output_exact _ _ _ _ _).mp ((same _ _ _).mp looks)
  refine ⟨q',read',fun c k obs => ?_⟩
  constructor
  · intro held
    have lift := (walk_output_exact c k p path obs).mpr ⟨q,read,held⟩
    obtain ⟨other,found,result⟩ := (walk_output_exact c k p' path obs).mp ((same _ _ _).mp lift)
    have equal := Option.some.inj (read'.symm.trans found)
    exact equal.symm ▸ result
  · intro held
    have lift := (walk_output_exact c k p' path obs).mpr ⟨q',read',held⟩
    obtain ⟨other,found,result⟩ := (walk_output_exact c k p path obs).mp ((same _ _ _).mpr lift)
    have equal := Option.some.inj (read.symm.trans found)
    exact equal.symm ▸ result

private theorem guarded_check_is_acceptance {n : Nat} (g : OutputNetwork n) (arc : GuardedOutputArc n)
    (mode : Bool) (p : MonoTy) :
    guardedCheck g arc mode p = true ↔
      Accepts CastTable.empty p (chosenGuarded (pickFormal g mode) arc.steps .any) := by
  rw [chosen_guarded_exact]
  cases read : readGuards p arc.steps with
  | none => simp [guardedCheck,guardedCheckFrom,read]
  | some pair =>
    obtain ⟨checks,child⟩ := pair
    simp [guardedCheck,guardedCheckFrom,read,GroundCheck.accepts_iff,FunctionOrder.acceptsAny]

/-- The actual formal checks also depend only on the cap's observations:
pool normalization can be used as sharing, not as a change to the original
all-cast subtype relation. -/
theorem guarded_pressure_respects_observations {n : Nat} (g : OutputNetwork n)
    (arc : GuardedOutputArc n) (mode : Bool) (p p' : MonoTy)
    (same : ∀ c k obs, Probe.holdsAt c k p obs ↔ Probe.holdsAt c k p' obs) :
    guardedCheck g arc mode p = guardedCheck g arc mode p' := by
  apply Bool.eq_iff_iff.mpr
  rw [guarded_check_is_acceptance,guarded_check_is_acceptance]
  exact ⟨fun h k q need => (same _ _ _).mp (h k q need),
    fun h k q need => (same _ _ _).mpr (h k q need)⟩

#print axioms walk_output_respects_observations
#print axioms guarded_pressure_respects_observations

end Yulang.Goal.ConstraintLanguage



namespace Yulang.Goal.ConstraintLanguage.RelayCluster

/-- A complete accepting cluster can still have an asymmetric finite
graph of requests to call other offers. Padding is the number of
unrestricted returns before the value of that slot is observed. -/
structure Cluster (n : Nat) where
  requests : Fin n → List (Fin n)
  padding : Fin n → Nat

structure Pair where
  producer : MonoTy
  demand : Demand

private def pad {α : Type} : Nat → Ty α .producer → Ty α .producer
  | 0,t => t
  | k+1,t => .arrow .any (pad k t)

private def offered (q : Pair) (amount : Nat) : MonoTy :=
  .arrow q.demand (pad amount q.producer)

private def paddedReturn {n : Nat} (g : Cluster n) (i : Fin n) (q : Pair) : MonoTy :=
  pad (g.padding i) q.producer

private def relayOffer {n : Nat} (returns : Fin n → Pair → MonoTy) (i : Fin n) (q : Pair) : MonoTy :=
  .arrow q.demand (returns i q)

/-- Only the formal parameter is constrained to be the node's own demand.
The offered result can be any finite producer expression in that node's
pair. A caller may close over a fixed exterior in the returns function. -/
def RealizesWith {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy)
    (a : Fin n → Pair) : Prop :=
  (∀ i, ObsCoherent (a i).demand (a i).producer) ∧
  (∀ i j, Accepts CastTable.empty (relayOffer returns i (a i)) (a j).demand) ∧
  (∀ i j, j ∈ g.requests i →
    Accepts CastTable.empty (a i).producer (.arrow (relayOffer returns j (a j)) .any))

def Realizes {n : Nat} (g : Cluster n) (a : Fin n → Pair) : Prop :=
  RealizesWith g (paddedReturn g) a

private def fromRequests : List MonoTy → Pair
  | [] => ⟨.any,.any⟩
  | q::qs => ⟨.arrow (signedCutDemand (q::qs)) .any, .arrow (signedCutBridge (q::qs)) .any⟩

/-- Build from strictly earlier demands only; the rank is a certificate
of structural dependency, not a search depth or type size budget. -/
private def constructWith {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy) (rank : Fin n → Nat)
    (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) (i : Fin n) : Pair :=
  fromRequests ((g.requests i).attach.map fun j =>
    relayOffer returns j.val (constructWith g returns rank strict j.val))
termination_by rank i
decreasing_by exact strict i j.val j.property

private theorem constructor_eq {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy) (rank : Fin n → Nat)
    (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) (i : Fin n) :
    constructWith g returns rank strict i =
      fromRequests ((g.requests i).map (fun j => relayOffer returns j (constructWith g returns rank strict j))) := by
  rw [constructWith]
  congr 1
  exact List.attach_map_val (l := g.requests i) (f := fun j => relayOffer returns j (constructWith g returns rank strict j))

private theorem request_pairs_are_paired (xs : List MonoTy) :
    ObsCoherent (fromRequests xs).demand (fromRequests xs).producer := by
  cases xs with
  | nil => exact fun c k q => (AnnotationViews.holds_eq c k .any q).mpr
  | cons p ps =>
    intro c k q obs
    cases k with
    | zero =>
      cases q with
      | call arg next => exact ⟨obs.1,(AnnotationViews.holds_eq c 0 .any next).mpr obs.2⟩
      | _ => exact obs
    | succ k =>
      cases q with
      | call arg next =>
        exact ⟨fun test seen =>
          obs.1 test ((signed_cut_bridge_is_paired _ _ _ _).mp seen),(AnnotationViews.holds_eq c (k+1) .any next).mpr obs.2⟩
      | _ => exact obs

private theorem request_source_can_call (qs : List MonoTy) (p : MonoTy) (here : p ∈ qs) :
    Accepts CastTable.empty (fromRequests qs).producer (.arrow p .any) := by
  cases qs with
  | nil => exact False.elim (List.not_mem_nil here)
  | cons q qs =>
    apply FunctionOrder.arrow_accepts_intro
    · exact ((join_lower_exact _ _).mp (canonical_greatest _).1) p here
    · exact FunctionOrder.acceptsAny _ _

private theorem all_cluster_edges {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy) (rank : Fin n → Nat)
    (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) (i j : Fin n) :
    Accepts CastTable.empty (relayOffer returns i (constructWith g returns rank strict i))
      (constructWith g returns rank strict j).demand := by
  rw [constructor_eq g returns rank strict j]
  cases found : g.requests j with
  | nil => exact FunctionOrder.acceptsAny _ _
  | cons q qs =>
    let offers := (q::qs).map fun k => relayOffer returns k (constructWith g returns rank strict k)
    change Accepts CastTable.empty (.arrow (constructWith g returns rank strict i).demand
      (returns i (constructWith g returns rank strict i))) (.arrow (signedCutBridge offers) .any)
    apply FunctionOrder.arrow_accepts_intro
    · refine (signed_cut_bridge_accepts _ _).mpr ?_
      intro source member
      obtain ⟨k,here,rfl⟩ := List.mem_map.mp member
      have enc : k ∈ g.requests j := found ▸ here
      have dec := strict j k enc
      exact all_cluster_edges g returns rank strict k i
    · exact FunctionOrder.acceptsAny _ _
termination_by rank i + rank j
decreasing_by omega

private theorem ranked_with_model {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy)
    (rank : Fin n → Nat) (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) :
    RealizesWith g returns (constructWith g returns rank strict) := by
  refine ⟨?_,all_cluster_edges g returns rank strict,?_⟩
  · intro i
    rw [constructor_eq g returns rank strict i]
    exact request_pairs_are_paired _
  · intro i j here
    rw [constructor_eq g returns rank strict i]
    exact request_source_can_call _ _ (List.mem_map_of_mem here)

def construct {n : Nat} (g : Cluster n) (rank : Fin n → Nat)
    (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) : Fin n → Pair :=
  constructWith g (paddedReturn g) rank strict

theorem ranked_cluster_has_constructed_model {n : Nat} (g : Cluster n) (rank : Fin n → Nat)
    (strict : ∀ i j, j ∈ g.requests i → rank j < rank i) :
    Realizes g (construct g rank strict) :=
  ranked_with_model g (paddedReturn g) rank strict

private def liveHas {n : Nat} (live : List (Fin n)) (j : Fin n) : Bool :=
  live.any (fun i => Nat.beq i.val j.val)

private theorem live_has_exact {n : Nat} (live : List (Fin n)) (j : Fin n) :
    liveHas live j = true ↔ j ∈ live := by
  unfold liveHas
  rw [List.any_eq_true]
  constructor
  · rintro ⟨i,used,same⟩
    have eq : i = j := Fin.ext (by simpa using same)
    exact eq ▸ used
  · intro used
    exact ⟨j,used,by simp⟩

private def sink {n : Nat} (g : Cluster n) (live : List (Fin n)) (i : Fin n) : Bool :=
  !(g.requests i).any (fun j => liveHas live j)

private def withoutVertex {n : Nat} (live : List (Fin n)) (x : Fin n) : List (Fin n) :=
  live.filter fun j => decide (j ≠ x)

private theorem without_vertex_exact {n : Nat} (live : List (Fin n)) (j x : Fin n) :
    j ∈ withoutVertex live x ↔ j ∈ live ∧ j ≠ x := by simp [withoutVertex]

private theorem erase_vertex_shorter {n : Nat} (live : List (Fin n)) (x : Fin n)
    (present : x ∈ live) : (withoutVertex live x).length < live.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨x,present,by simp⟩

/-- Deterministic sink removal. The only recursion measure is the number
of remaining vertices; its output is an actual dependency ranking. -/
private def peelRank {n : Nat} (g : Cluster n) (live : List (Fin n)) :
    Option (Fin n → Nat) :=
  match live with
  | [] => some (fun _ => 0)
  | head::tail =>
    match pick : (head::tail).find? (sink g (head::tail)) with
    | none => none
    | some mark => do
      let rank ← peelRank g (withoutVertex (head::tail) mark)
      return fun i => if i = mark then 0 else rank i + 1
termination_by live.length
decreasing_by exact erase_vertex_shorter _ _ (List.mem_of_find?_eq_some pick)

private theorem peel_none_branch {n : Nat} (g : Cluster n) (head : Fin n) (tail : List (Fin n))
    (missing : (head::tail).find? (sink g (head::tail)) = none) :
    peelRank g (head::tail) = none := by
  rw [peelRank]
  split
  · rfl
  · rename_i k selected
    rw [missing] at selected
    contradiction

private theorem peel_some_branch {n : Nat} (g : Cluster n) (head : Fin n)
    (tail : List (Fin n)) (mark : Fin n)
    (picked : (head::tail).find? (sink g (head::tail)) = some mark) :
    peelRank g (head::tail) = (peelRank g (withoutVertex (head::tail) mark)).map
      (fun f i => if i = mark then 0 else f i + 1) := by
  rw [peelRank]
  split
  · rename_i missing
    rw [picked] at missing
    contradiction
  · rename_i k selected
    have eq : k = mark := Option.some.inj (selected.symm.trans picked)
    subst k
    cases peelRank g (withoutVertex (head::tail) mark) <;> rfl

private theorem rank_sound {n : Nat} (g : Cluster n) :
    ∀ (live : List (Fin n)) (r : Fin n → Nat), peelRank g live = some r →
      ∀ i ∈ live, ∀ j ∈ live, j ∈ g.requests i → r j < r i
  | [],_,_ => by simp
  | head::tail,r,read => by
    let all := head::tail
    cases selected : all.find? (sink g all) with
    | none => have : peelRank g all = none := peel_none_branch g head tail selected
              cases this.symm.trans read
    | some mark =>
      have unfoldOne : peelRank g all = (peelRank g (withoutVertex all mark)).map
          (fun f i => if i = mark then 0 else f i + 1) := peel_some_branch g head tail mark selected
      rw [unfoldOne] at read
      cases smaller : peelRank g (withoutVertex all mark) with
      | none => simp [smaller] at read
      | some previous =>
        have out : (fun i => if i = mark then 0 else previous i + 1) = r := by simpa [smaller] using read
        subst r
        have internal := List.find?_some selected
        have oldRank := rank_sound g (withoutVertex all mark) previous smaller
        intro i hi j hj request
        have nonSink : i ≠ mark := by
          intro eq
          subst i
          have impossible : (g.requests mark).any (fun j => liveHas all j) = true :=
            List.any_eq_true.mpr ⟨j,request,(live_has_exact all j).mpr hj⟩
          unfold sink at internal
          rw [impossible] at internal
          contradiction
        by_cases target : j = mark
        · simp [target,nonSink]
        · have edges := oldRank i ((without_vertex_exact _ _ _).mpr ⟨hi,nonSink⟩)
            j ((without_vertex_exact _ _ _).mpr ⟨hj,target⟩) request
          simp [target,nonSink,edges]
termination_by live => live.length
decreasing_by exact erase_vertex_shorter _ _ (List.mem_of_find?_eq_some selected)

private theorem no_sink_supplies_path {n : Nat} (g : Cluster n)
    (live : List (Fin n)) (head : Fin n) (inside : head ∈ live)
    (notFound : live.find? (sink g live) = none) :
    ∃ p : Nat → Fin n, (∀ k, p k ∈ live) ∧ ∀ k, p (k+1) ∈ g.requests (p k) := by
  have next (p : {i // i ∈ live}) : ∃ q : {j // j ∈ live}, q.val ∈ g.requests p.val := by
    have really := (List.find?_eq_none.mp notFound) p.val p.property
    have has : (g.requests p.val).any (fun j => liveHas live j) = true := by
      simpa [sink] using really
    obtain ⟨j,request,still⟩ := List.any_eq_true.mp has
    exact ⟨⟨j,(live_has_exact live j).mp still⟩,request⟩
  let loop : Nat → {i // i ∈ live} :=
    fun k => Nat.rec ⟨head,inside⟩ (fun _ i => Classical.choose (next i)) k
  exact ⟨fun k => (loop k).val,fun k => (loop k).property,fun k => Classical.choose_spec (next (loop k))⟩

private theorem failure_supplies_infinite_path {n : Nat} (g : Cluster n) :
    ∀ (live : List (Fin n)), peelRank g live = none →
      ∃ p : Nat → Fin n, (∀ k, p k ∈ live) ∧ ∀ k, p (k+1) ∈ g.requests (p k)
  | [],stop => by simp [peelRank] at stop
  | head::tail,stop => by
    let all := head::tail
    cases selected : all.find? (sink g all) with
    | none => exact no_sink_supplies_path g all head List.mem_cons_self selected
    | some mark =>
      have pre : peelRank g all = (peelRank g (withoutVertex all mark)).map
          (fun f i => if i = mark then 0 else f i + 1) := peel_some_branch g head tail mark selected
      rw [pre] at stop
      have failed : peelRank g (withoutVertex all mark) = none := by
        cases read : peelRank g (withoutVertex all mark) <;> simp_all
      obtain ⟨p,inside,walk⟩ := failure_supplies_infinite_path g (withoutVertex all mark) failed
      exact ⟨p,fun k => ((without_vertex_exact _ _ _).mp (inside k)).1,walk⟩
termination_by live => live.length
decreasing_by exact erase_vertex_shorter _ _ (List.mem_of_find?_eq_some selected)

private def checkRank {n : Nat} (g : Cluster n) (r : Fin n → Nat) : Bool :=
  (List.finRange n).all (fun i => (g.requests i).all (fun j => decide (r j < r i)))

private theorem check_rank_exact {n : Nat} (g : Cluster n) (r : Fin n → Nat) :
    checkRank g r = true ↔ ∀ i j, j ∈ g.requests i → r j < r i := by
  simp [checkRank,List.all_eq_true]

private theorem full_rank_sound {n : Nat} (g : Cluster n) (rank : Fin n → Nat)
    (found : peelRank g (List.finRange n) = some rank) :
    ∀ i j, j ∈ g.requests i → rank j < rank i :=
  fun i j ↦ rank_sound g _ rank found i (List.mem_finRange i) j (List.mem_finRange j)

/-- Reuse the same finite graph procedure for all node-local return
expressions; rank measures graph dependency, not candidate type size. -/
def solveWith {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy) :
    Option (Fin n → Pair) := do
  let rank ← peelRank g (List.finRange n)
  if right : checkRank g rank = true then
    some (constructWith g returns rank ((check_rank_exact g rank).mp right))
  else none

theorem solve_with_sound {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy)
    (a : Fin n → Pair) (res : solveWith g returns = some a) : RealizesWith g returns a := by
  cases scan : peelRank g (List.finRange n) with
  | none => simp [solveWith,scan] at res
  | some rank =>
    have right : checkRank g rank = true := (check_rank_exact g rank).mpr (full_rank_sound g rank scan)
    have same : constructWith g returns rank ((check_rank_exact g rank).mp right) = a := by
      simpa [solveWith,scan,right] using res
    rw [← same]
    exact ranked_with_model _ _ _ _

/-- Complete crossed acceptance and genuine request edges give exactness
even when cyclic vertices have structured, nontrivial offer bodies. -/
theorem solve_with_exact {n : Nat} (g : Cluster n) (returns : Fin n → Pair → MonoTy) :
    (solveWith g returns).isSome = true ↔ ∃ a, RealizesWith g returns a := by
  constructor
  · intro h
    obtain ⟨a,found⟩ := Option.isSome_iff_exists.mp h
    exact ⟨a,solve_with_sound _ _ _ found⟩
  · rintro ⟨a,model⟩
    cases scan : peelRank g (List.finRange n) with
    | some r =>
      have right : checkRank g r = true := (check_rank_exact g r).mpr (full_rank_sound g r scan)
      simp [solveWith,scan,right]
    | none =>
      obtain ⟨p,_,along⟩ := failure_supplies_infinite_path g _ scan
      exact False.elim (ProjectionGraph.SignedPaths.no_finite_relay_request_chain
        (fun k => (a (p k)).producer) (fun k => returns (p k) (a (p k)))
        (fun k => (a (p k)).demand)
        (fun k => model.1 (p k) CastTable.empty)
        (fun i j => model.2.1 (p i) (p j))
        (fun k => model.2.2 (p k) (p (k+1)) (along k)))

def solveCluster {n : Nat} (g : Cluster n) : Option (Fin n → Pair) :=
  solveWith g (paddedReturn g)

theorem solve_cluster_sound {n : Nat} (g : Cluster n) (a : Fin n → Pair)
    (res : solveCluster g = some a) : Realizes g a :=
  solve_with_sound g (paddedReturn g) a res

theorem solve_cluster_exact {n : Nat} (g : Cluster n) :
    (solveCluster g).isSome = true ↔ ∃ a, Realizes g a :=
  solve_with_exact g (paddedReturn g)

#print axioms construct
#print axioms solveWith
#print axioms solve_with_exact
#print axioms solveCluster
#print axioms solve_cluster_exact

end Yulang.Goal.ConstraintLanguage.RelayCluster
namespace Yulang.Goal.ConstraintLanguage.ResidualFibre

/-- An explicit retraction gives a finite block's coordinates and leaves
all remaining coordinates in the exterior. No search for an assignment
is involved, and both polarities of each slot have the same location. -/
structure Placement (m n : Nat) where
  address : Fin m → Fin n
  decode : Fin n → Option (Fin m)
  recovers : ∀ j, decode (address j) = some j

def selected {m n : Nat} (e : Placement m n) (i : Fin n) : Bool :=
  (e.decode i).isSome

def restrict {m n : Nat} (e : Placement m n) (a : Assignment n) : Assignment m :=
  fun p j => a p (e.address j)

def extend {m n : Nat} (e : Placement m n) (base : Assignment n) (a : Assignment m) :
    Assignment n := fun p i =>
  match e.decode i with
  | none => base p i
  | some j => a p j

theorem restrict_extend {m n : Nat} (e : Placement m n) (base : Assignment n)
    (a : Assignment m) : restrict e (extend e base a) = a := by
  funext p j
  simp [restrict,extend,e.recovers j]

theorem extend_keeps_outside {m n : Nat} (e : Placement m n) (base : Assignment n)
    (a : Assignment m) : keepsOutside (selected e) base (extend e base a) := by
  intro p i left
  cases h : e.decode i with
  | none => simp [extend,h]
  | some j => simp [selected,h] at left

theorem restrict_compatible {m n : Nat} (e : Placement m n) (a : Assignment n)
    (coherent : Intro.Compatible a) : Intro.Compatible (restrict e a) :=
  fun j => coherent (e.address j)

theorem extend_compatible {m n : Nat} (e : Placement m n) (base : Assignment n)
    (ext : OutsideCoherent (selected e) base) (a : Assignment m)
    (coherent : Intro.Compatible a) : Intro.Compatible (extend e base a) := by
  intro i c k q available
  cases h : e.decode i with
  | none =>
    have outside : selected e i = false := by simp [selected,h]
    simpa [extend,h] using ext i outside c k q (by simpa [extend,h] using available)
  | some j =>
    simpa [extend,h] using coherent j c k q (by simpa [extend,h] using available)

/-- This syntactic guard forbids all of the block's occurrences, including
the contravariant occurrence in an arrow and every label in a record. -/
def exterior {n : Nat} (inBlock : Fin n → Bool) : Bound (Fin n) → Bool
  | .subtype p q => withoutViews (fun _ => inBlock) p && withoutViews (fun _ => inBlock) q
  | .accepts p d => withoutViews (fun _ => inBlock) p && withoutViews (fun _ => inBlock) d

theorem exterior_holds_exact {n : Nat} (inBlock : Fin n → Bool) (base a : Assignment n)
    (fixed : keepsOutside inBlock base a) (b : Bound (Fin n))
    (guarded : exterior inBlock b = true) :
    Apply.Holds a b ↔ Apply.Holds base b := by
  cases b <;>
    obtain ⟨l,r⟩ := Bool.and_eq_true_iff.mp guarded <;>
    simp only [Apply.Holds,subst_agrees_away (fun _ => inBlock) a base fixed _ l,
      subst_agrees_away (fun _ => inBlock) a base fixed _ r]

/-- Semantics on an arbitrary finite signed residual, with both exterior
views fixed (rather than only asserting unrestricted existence). -/
def HasModel {n : Nat} (inBlock : Fin n → Bool) (base : Assignment n)
    (rows : List (Bound (Fin n))) : Prop :=
  ∃ a : Assignment n, keepsOutside inBlock base a ∧ Intro.Compatible a ∧
    ∀ b ∈ rows, Apply.Holds a b

/-- A structural factor gives exact local semantics under restriction.
If the remaining rows do not mention its slots, we can retain their
actual cast-table semantics while solving the factor in isolation. -/
theorem factor_exact {m n : Nat} (e : Placement m n) (base : Assignment n)
    (ext : OutsideCoherent (selected e) base) (inside outside : List (Bound (Fin n)))
    (guarded : ∀ b ∈ outside, exterior (selected e) b = true)
    (factorMeaning : Assignment m → Prop)
    (meaning : ∀ a : Assignment n, keepsOutside (selected e) base a → ((∀ b ∈ inside, Apply.Holds a b) ↔ factorMeaning (restrict e a))) :
    HasModel (selected e) base (inside ++ outside) ↔
      (∀ b ∈ outside, Apply.Holds base b) ∧ ∃ q : Assignment m, Intro.Compatible q ∧ factorMeaning q := by
  constructor
  · rintro ⟨a,fixed,coherent,holds⟩
    refine ⟨?_,restrict e a,restrict_compatible e a coherent,(meaning a fixed).mp ?_⟩
    · intro b mem
      exact (exterior_holds_exact _ base a fixed b (guarded b mem)).mp
        (holds b (List.mem_append_right _ mem))
    · exact fun b mem => holds b (List.mem_append_left _ mem)
  · rintro ⟨outer,q,coherent,valid⟩
    let a := extend e base q
    have fixed : keepsOutside (selected e) base a := extend_keeps_outside e base q
    have inner : ∀ b ∈ inside, Apply.Holds a b :=
      (meaning a fixed).mpr (by rw [show restrict e a = q from restrict_extend e base q]; exact valid)
    refine ⟨a,fixed,extend_compatible e base ext q coherent,?_⟩
    intro b mem
    rcases List.mem_append.mp mem with inLeft | inRight
    · exact inner b inLeft
    · exact (exterior_holds_exact _ base a fixed b (guarded b inRight)).mpr (outer b inRight)

end Yulang.Goal.ConstraintLanguage.ResidualFibre


namespace Yulang.Goal.ConstraintLanguage.RelayCluster

open ResidualFibre

/-- An offer body may use its own signed slot and any fixed exterior
slot, but cannot introduce a dependency on a different live node. -/
abbrev TailVar {m n : Nat} (e : Placement m n) :=
  Sum Unit {j : Fin n // selected e j = false}

abbrev Tail {m n : Nat} (e : Placement m n) := Ty (TailVar e) .producer

private def assignmentPairs {m : Nat} (a : Assignment m) (j : Fin m) : Pair :=
  ⟨a .producer j,a .demand j⟩

private def pickSide (q : Pair) : (p : Polarity) → Ty Empty p
  | .producer => q.producer
  | .demand => q.demand

private def pairAssignment {m : Nat} (a : Fin m → Pair) : Assignment m :=
  fun p j => pickSide (a j) p

private def openTail {m n : Nat} (e : Placement m n) (i : Fin m) :
    (p : Polarity) → TailVar e → Ty (Fin n) p
  | _, .inl _ => .param (e.address i)
  | _, .inr j => .param j.val

private def closeTail {m n : Nat} (e : Placement m n) (base : Assignment n) (q : Pair) :
    (p : Polarity) → TailVar e → Ty Empty p
  | p, .inl _ => pickSide q p
  | p, .inr j => base p j.val

def tailValue {m n : Nat} {e : Placement m n} (base : Assignment n) (t : Tail e)
    (q : Pair) : MonoTy :=
  t.subst (closeTail e base q)

private def writtenOfferWith {m n : Nat} (e : Placement m n) (i : Fin m) (t : Tail e) :
    Ty (Fin n) .producer :=
  .arrow (.param (e.address i)) (t.subst (openTail e i))

private theorem written_offer_with_subst {m n : Nat} (e : Placement m n)
    (base a : Assignment n) (fixed : keepsOutside (selected e) base a)
    (i : Fin m) (tails : Fin m → Tail e) :
    (writtenOfferWith e i (tails i)).subst a =
      relayOffer (fun j => tailValue base (tails j)) i (assignmentPairs (restrict e a) i) := by
  simp only [writtenOfferWith,Ty.subst,relayOffer,tailValue,assignmentPairs,restrict]
  rw [Intro.subst_comp]
  congr 1
  apply congrArg (fun d : (p : Polarity) → TailVar e → Ty Empty p => (tails i).subst d)
  funext p x
  cases x with
  | inl u => cases p <;> rfl
  | inr j => exact fixed p j.val j.property

private def crossedWith {m n : Nat} (e : Placement m n) (tails : Fin m → Tail e)
    (i j : Fin m) : Bound (Fin n) :=
  .accepts (writtenOfferWith e i (tails i)) (.param (e.address j))

private def requestWith {m n : Nat} (e : Placement m n) (tails : Fin m → Tail e)
    (i j : Fin m) : Bound (Fin n) :=
  .accepts (.param (e.address i)) (.arrow (writtenOfferWith e j (tails j)) .any)

/-- Full crossed acceptance and the request arcs, written in the existing
signed-row language. The unrelated exterior rows are not generated here. -/
def writtenRowsWith {m n : Nat} (g : Cluster m) (e : Placement m n) (tails : Fin m → Tail e) :
    List (Bound (Fin n)) :=
  ((List.finRange m).flatMap fun i => (List.finRange m).map (crossedWith e tails i)) ++
    (List.finRange m).flatMap fun i => (g.requests i).map (requestWith e tails i)

private def RelayRelations {m : Nat} (g : Cluster m) (returns : Fin m → Pair → MonoTy)
    (q : Assignment m) : Prop :=
  (∀ i j, Accepts CastTable.empty (relayOffer returns i (assignmentPairs q i)) (q .demand j)) ∧
  (∀ i j, j ∈ g.requests i →
    Accepts CastTable.empty (q .producer i) (.arrow (relayOffer returns j (assignmentPairs q j)) .any))

private theorem written_rows_with_meaning {m n : Nat} (g : Cluster m) (e : Placement m n)
    (tails : Fin m → Tail e) (base a : Assignment n) (fixed : keepsOutside (selected e) base a) :
    (∀ b ∈ writtenRowsWith g e tails, Apply.Holds a b) ↔
      RelayRelations g (fun j => tailValue base (tails j)) (restrict e a) := by
  let returns : Fin m → Pair → MonoTy := fun j => tailValue base (tails j)
  have cross i j : Apply.Holds a (crossedWith e tails i j) ↔
      Accepts CastTable.empty (relayOffer returns i (assignmentPairs (restrict e a) i))
        (restrict e a .demand j) := by
    simp only [crossedWith,Apply.Holds,written_offer_with_subst e base a fixed,Ty.subst,restrict,returns]
  have call i j : Apply.Holds a (requestWith e tails i j) ↔
      Accepts CastTable.empty (restrict e a .producer i) (.arrow
        (relayOffer returns j (assignmentPairs (restrict e a) j)) .any) := by
    change Accepts CastTable.empty (a .producer (e.address i))
      (.arrow ((writtenOfferWith e j (tails j)).subst a) .any) ↔ _
    rw [written_offer_with_subst e base a fixed]
    rfl
  constructor
  · intro allRows
    constructor
    · intro i j
      apply (cross i j).mp
      exact allRows _ (List.mem_append_left _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
        List.mem_map.mpr ⟨j,List.mem_finRange j,rfl⟩⟩))
    · intro i j link
      apply (call i j).mp
      exact allRows _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,
        List.mem_map.mpr ⟨j,link,rfl⟩⟩))
  · rintro ⟨allCross,allCalls⟩ b mem
    rcases List.mem_append.mp mem with left | right
    · obtain ⟨i,_,written⟩ := List.mem_flatMap.mp left
      obtain ⟨j,_,rfl⟩ := List.mem_map.mp written
      exact (cross i j).mpr (allCross i j)
    · obtain ⟨i,_,written⟩ := List.mem_flatMap.mp right
      obtain ⟨j,link,rfl⟩ := List.mem_map.mp written
      exact (call i j).mpr (allCalls i j link)

private theorem relay_assignment_meaning {m : Nat} (g : Cluster m)
    (returns : Fin m → Pair → MonoTy) (a : Assignment m) :
    RealizesWith g returns (assignmentPairs a) ↔ Intro.Compatible a ∧ RelayRelations g returns a :=
  Iff.rfl

private theorem assignment_pairs_roundtrip {m : Nat} (q : Fin m → Pair) :
    assignmentPairs (pairAssignment q) = q := by
  funext j
  simp [assignmentPairs,pairAssignment,pickSide]

/-- One solver decides every specified separated complete relay factor.
The exterior is held fixed, including the exterior in its offer bodies
and the fully cast-quantified residual subtype rows. -/
theorem written_with_fibre_exact {m n : Nat} (g : Cluster m) (e : Placement m n)
    (tails : Fin m → Tail e) (base : Assignment n) (ext : OutsideCoherent (selected e) base)
    (out : List (Bound (Fin n))) (free : ∀ b ∈ out, exterior (selected e) b = true) :
    HasModel (selected e) base (writtenRowsWith g e tails ++ out) ↔
      (∀ b ∈ out, Apply.Holds base b) ∧
        (solveWith g (fun j => tailValue base (tails j))).isSome = true := by
  let returns : Fin m → Pair → MonoTy := fun j => tailValue base (tails j)
  rw [factor_exact e base ext (writtenRowsWith g e tails) out free
    (RelayRelations g returns) (written_rows_with_meaning g e tails base)]
  rw [solve_with_exact g returns]
  apply and_congr_right
  intro _
  constructor
  · rintro ⟨q,coherent,valid⟩
    exact ⟨assignmentPairs q,(relay_assignment_meaning g returns q).mpr ⟨coherent,valid⟩⟩
  · rintro ⟨q,valid⟩
    refine ⟨pairAssignment q,(relay_assignment_meaning g returns (pairAssignment q)).mp ?_⟩
    simpa only [assignment_pairs_roundtrip] using valid

/-- Synthesize the actual closed assignment of the fibre; the separate
exterior rows depend only on the given, unmodified exterior. -/
def solveWrittenWith {m n : Nat} (g : Cluster m) (e : Placement m n)
    (tails : Fin m → Tail e) (base : Assignment n) : Option (Assignment n) :=
  (solveWith g (fun j => tailValue base (tails j))).map fun q => extend e base (pairAssignment q)

theorem solve_written_with_sound {m n : Nat} (g : Cluster m) (e : Placement m n)
    (tails : Fin m → Tail e) (base : Assignment n) (ext : OutsideCoherent (selected e) base)
    (out : List (Bound (Fin n))) (free : ∀ b ∈ out, exterior (selected e) b = true)
    (outer : ∀ b ∈ out, Apply.Holds base b) (a : Assignment n)
    (found : solveWrittenWith g e tails base = some a) :
    keepsOutside (selected e) base a ∧ Intro.Compatible a ∧
      ∀ b ∈ writtenRowsWith g e tails ++ out, Apply.Holds a b := by
  let returns : Fin m → Pair → MonoTy := fun j => tailValue base (tails j)
  cases chosen : solveWith g returns with
  | none => simp [solveWrittenWith,returns,chosen] at found
  | some q =>
    have result : extend e base (pairAssignment q) = a := by
      simpa [solveWrittenWith,returns,chosen] using found
    subst a
    have coherentAndInner : Intro.Compatible (pairAssignment q) ∧
        RelayRelations g returns (pairAssignment q) :=
      (relay_assignment_meaning g returns (pairAssignment q)).mp (by
        rw [assignment_pairs_roundtrip]
        exact solve_with_sound g returns q chosen)
    have fixed := extend_keeps_outside e base (pairAssignment q)
    refine ⟨fixed,extend_compatible e base ext _ coherentAndInner.1,?_⟩
    have inner := (written_rows_with_meaning g e tails base (extend e base (pairAssignment q)) fixed).mpr
      (by rw [restrict_extend]; exact coherentAndInner.2)
    intro b mem
    rcases List.mem_append.mp mem with left | right
    · exact inner b left
    · exact (exterior_holds_exact _ base _ fixed b (free b right)).mpr (outer b right)

private theorem pad_subst {α β : Type} (a : (p : Polarity) → α → Ty β p)
    (t : Ty α .producer) (k : Nat) :
    (pad k t).subst a = pad k (t.subst a) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pad,Ty.subst,pad,ih]; rfl

private def paddedTails {m n : Nat} (g : Cluster m) (e : Placement m n) (i : Fin m) : Tail e :=
  pad (g.padding i) (.param (.inl ()))

private theorem evaluate_padded_tails {m n : Nat} (g : Cluster m) (e : Placement m n)
    (base : Assignment n) : (fun j q => tailValue base (paddedTails g e j) q) = paddedReturn g := by
  funext j q
  simp only [tailValue,paddedTails,pad_subst,Ty.subst,closeTail,pickSide,paddedReturn]

def writtenRows {m n : Nat} (g : Cluster m) (e : Placement m n) : List (Bound (Fin n)) :=
  writtenRowsWith g e (paddedTails g e)

theorem written_relay_fibre_exact {m n : Nat} (g : Cluster m) (e : Placement m n)
    (base : Assignment n) (ext : OutsideCoherent (selected e) base)
    (out : List (Bound (Fin n))) (free : ∀ b ∈ out, exterior (selected e) b = true) :
    HasModel (selected e) base (writtenRows g e ++ out) ↔
      (∀ b ∈ out, Apply.Holds base b) ∧ (solveCluster g).isSome = true := by
  change HasModel (selected e) base (writtenRowsWith g e (paddedTails g e) ++ out) ↔
    (∀ b ∈ out, Apply.Holds base b) ∧ (solveWith g (paddedReturn g)).isSome = true
  rw [← evaluate_padded_tails g e base]
  exact written_with_fibre_exact g e _ base ext out free

def solveWrittenRelay {m n : Nat} (g : Cluster m) (e : Placement m n)
    (base : Assignment n) : Option (Assignment n) :=
  solveWrittenWith g e (paddedTails g e) base

theorem solve_written_relay_sound {m n : Nat} (g : Cluster m) (e : Placement m n)
    (base : Assignment n) (ext : OutsideCoherent (selected e) base)
    (out : List (Bound (Fin n))) (free : ∀ b ∈ out, exterior (selected e) b = true)
    (outer : ∀ b ∈ out, Apply.Holds base b) (a : Assignment n)
    (found : solveWrittenRelay g e base = some a) :
    keepsOutside (selected e) base a ∧ Intro.Compatible a ∧
      ∀ b ∈ writtenRows g e ++ out, Apply.Holds a b :=
  solve_written_with_sound g e (paddedTails g e) base ext out free outer a found

#print axioms writtenRowsWith
#print axioms written_with_fibre_exact
#print axioms solveWrittenWith
#print axioms solve_written_with_sound
#print axioms written_relay_fibre_exact
#print axioms solveWrittenRelay

end Yulang.Goal.ConstraintLanguage.RelayCluster



namespace Yulang.Goal.ConstraintLanguage.ResidualFibre

/-- Entailment depends only on the signed row semantics; the theory here
does not trust either a guessed model or an expression shape. -/
def Entails {n : Nat} (left right : List (Bound (Fin n))) : Prop :=
  ∀ a : Assignment n, (∀ b ∈ left, Apply.Holds a b) → ∀ b ∈ right, Apply.Holds a b

theorem model_congr {n : Nat} (inBlock : Fin n → Bool) (base : Assignment n)
    (left right : List (Bound (Fin n))) (forward : Entails left right) (backward : Entails right left) :
    HasModel inBlock base left ↔ HasModel inBlock base right := by
  constructor
  · rintro ⟨a,fixed,coherent,holds⟩
    exact ⟨a,fixed,coherent,forward a holds⟩
  · rintro ⟨a,fixed,coherent,holds⟩
    exact ⟨a,fixed,coherent,backward a holds⟩

/-- An entailment derivation can re-use any retained row, omit a genuinely
universal bottom row, or retain only callability from an actual call.
The latter is not universal: an atom need not be callable. -/
inductive Consequence {n : Nat} (kept : List (Bound (Fin n))) : Bound (Fin n) → Prop where
  | present {b : Bound (Fin n)} : b ∈ kept → Consequence kept b
  | bottomAccept (d : Ty (Fin n) .demand) : Consequence kept (.accepts .never d)
  | bottomSubtype (q : Ty (Fin n) .producer) : Consequence kept (.subtype .never q)
  | callable {p : Ty (Fin n) .producer} {arg : Ty (Fin n) .producer}
      {result : Ty (Fin n) .demand} :
      Consequence kept (.accepts p (.arrow arg result)) →
      Consequence kept (.accepts p (.arrow .never .any))

theorem consequence_sound {n : Nat} (kept : List (Bound (Fin n))) (a : Assignment n)
    (holds : ∀ b ∈ kept, Apply.Holds a b) (b : Bound (Fin n))
    (derived : Consequence kept b) : Apply.Holds a b := by
  induction derived with
  | present mem => exact holds _ mem
  | bottomAccept d => exact Order.never_accepts_all_demands CastTable.empty (d.subst a)
  | bottomSubtype q =>
    change Subtype .never (q.subst a)
    intro casts demand _
    exact Order.never_accepts_all_demands casts demand
  | @callable p arg result _ hit =>
    change Accepts CastTable.empty (p.subst a) (.arrow (arg.subst a) (result.subst a)) at hit
    change Accepts CastTable.empty (p.subst a) (.arrow .never .any)
    obtain ⟨view,found,_,_⟩ := (call_profile_accepts_empty _ _ _).mp hit
    exact (call_profile_accepts_empty _ _ _).mpr
      ⟨view,found,Order.never_accepts_all_demands _ _,FunctionOrder.acceptsAny _ _⟩

theorem consequence_entails {n : Nat} (kept original : List (Bound (Fin n)))
    (derivations : ∀ b ∈ original, Consequence kept b) : Entails kept original :=
  fun a fit b mem => consequence_sound kept a fit b (derivations b mem)

/-- The actual residual may reorder or duplicate rows and retain neutral
or weaker rows. The exact fibre is insensitive to such changes provided
every required row is retained and every deletion has a derivation. -/
theorem thinning_exact {n : Nat} (inBlock : Fin n → Bool) (base : Assignment n)
    (original kept : List (Bound (Fin n)))
    (subset : ∀ b ∈ kept, b ∈ original)
    (derivations : ∀ b ∈ original, Consequence kept b) :
    HasModel inBlock base original ↔ HasModel inBlock base kept :=
  model_congr inBlock base original kept
    (fun _ accepted b inKept => accepted b (subset b inKept)) (consequence_entails kept original derivations)

end Yulang.Goal.ConstraintLanguage.ResidualFibre



namespace Yulang.Goal.ConstraintLanguage.RelayCluster

open ResidualFibre

/-- Use a relay factor on the ordinary residual only when every required
row is actually retained and every omitted row is logically derived.
This is a proof interface, not a new classifier on expressions. -/
theorem certified_relay_fibre_exact {m n : Nat} (raw : List (Bound (Fin n)))
    (g : Cluster m) (e : Placement m n) (tails : Fin m → Tail e)
    (out : List (Bound (Fin n))) (free : ∀ b ∈ out, exterior (selected e) b = true)
    (retained : ∀ b ∈ writtenRowsWith g e tails ++ out, b ∈ raw)
    (derived : ∀ b ∈ raw, Consequence (writtenRowsWith g e tails ++ out) b)
    (base : Assignment n) (coherent : OutsideCoherent (selected e) base) :
    HasModel (selected e) base raw ↔
      (∀ b ∈ out, Apply.Holds base b) ∧
      (solveWith g (fun j => tailValue base (tails j))).isSome = true :=
  (thinning_exact (selected e) base raw _ retained derived).trans
    (written_with_fibre_exact g e tails base coherent out free)

/-- Tie the proof interface back to the common normalized packet and
hence to the original scheme, whose body and returned form are untouched.
This does not promise a solver for arbitrary unfixed exterior constraints. -/
theorem prepared_relay_instance_exact {m : Nat} (s : Scheme) (g : Cluster m)
    (e : Placement m (prepareOutputDecision s).parameters) (tails : Fin m → Tail e)
    (out : List (Bound (Fin (prepareOutputDecision s).parameters)))
    (free : ∀ b ∈ out, exterior (selected e) b = true)
    (retained : ∀ b ∈ writtenRowsWith g e tails ++ out, b ∈ (prepareOutputDecision s).bounds)
    (derived : ∀ b ∈ (prepareOutputDecision s).bounds,
      Consequence (writtenRowsWith g e tails ++ out) b) :
    (∃ t, s.Instance t) ↔
      ∃ base : Assignment (prepareOutputDecision s).parameters,
        OutsideCoherent (selected e) base ∧
        (∀ b ∈ out, Apply.Holds base b) ∧
        (solveWith g (fun j => tailValue base (tails j))).isSome = true := by
  rw [← prepare_output_decision_exact s, ← SignedCut.rows_satisfiable_exact (prepareOutputDecision s)]
  constructor
  · rintro ⟨a,coherent,model⟩
    have ext : OutsideCoherent (selected e) a := fun i _ => coherent i
    have fibre : HasModel (selected e) a (prepareOutputDecision s).bounds :=
      ⟨a,fun _ _ _ => rfl,coherent,model⟩
    exact ⟨a,ext,(certified_relay_fibre_exact _ g e tails out free retained derived a ext).mp fibre⟩
  · rintro ⟨base,ext,outer,solved⟩
    obtain ⟨a,_,coherent,model⟩ :=
      (certified_relay_fibre_exact _ g e tails out free retained derived base ext).mpr ⟨outer,solved⟩
    exact ⟨a,coherent,model⟩

#print axioms certified_relay_fibre_exact
#print axioms prepared_relay_instance_exact

end Yulang.Goal.ConstraintLanguage.RelayCluster


namespace Yulang.Goal.ConstraintLanguage.ResidualComponents

open ResidualFibre

mutual
  def variables {n : Nat} {p : Polarity} : Ty (Fin n) p → List (Fin n)
    | .param i => [i]
    | .arrow a b => variables a ++ variables b
    | .union a b | .inter a b => variables a ++ variables b
    | .record r => rowVariables r
    | _ => []
  termination_by structural t => t

  def rowVariables {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List (Fin n)
    | .nil => []
    | .cons _ a as => variables a ++ rowVariables as
  termination_by structural r => r
end

private theorem vars_agree {n : Nat} (mask : Fin n → Bool) {p : Polarity} (t : Ty (Fin n) p) :
    withoutViews (fun _ => mask) t = (variables t).all (fun i => !mask i) := by
  apply Ty.rec
    (motive_1 := fun _ t => withoutViews (fun _ => mask) t = (variables t).all (fun i => !mask i))
    (motive_2 := fun _ r => withoutRowViews (fun _ => mask) r = (rowVariables r).all (fun i => !mask i))
    (t := t)
  all_goals intros <;> simp_all [withoutViews,withoutRowViews,variables,rowVariables,List.all_append]

def support {n : Nat} : Bound (Fin n) → List (Fin n)
  | .subtype p q => variables p ++ variables q
  | .accepts p q => variables p ++ variables q

theorem exterior_iff_support {n : Nat} (mask : Fin n → Bool) (b : Bound (Fin n)) :
    exterior mask b = true ↔ ∀ i ∈ support b, mask i = false := by
  have result : exterior mask b = (support b).all (fun i => !mask i) := by
    cases b <;> simp [exterior,support,vars_agree,List.all_append]
  rw [result,List.all_eq_true]
  simp only [Bool.not_eq_true']

private def hasIndex {n : Nat} (i : Fin n) : List (Fin n) → Bool
  | [] => false
  | j::js => (i.val == j.val) || hasIndex i js

private theorem has_index_exact {n : Nat} (i : Fin n) (xs : List (Fin n)) :
    hasIndex i xs = true ↔ i ∈ xs := by
  induction xs with
  | nil => simp [hasIndex]
  | cons j rest ih =>
    have e : (i.val == j.val) = true ↔ i = j := by
      constructor
      · intro same; exact Fin.ext (by simpa using same)
      · rintro rfl; simp
    simp only [hasIndex,Bool.or_eq_true,e,ih,List.mem_cons]

def affectedBy {n : Nat} (i : Fin n) : List (Bound (Fin n)) → List (Fin n)
  | [] => []
  | b::bs => if hasIndex i (support b) then support b ++ affectedBy i bs else affectedBy i bs

private theorem affected_iff {n : Nat} (rows : List (Bound (Fin n))) (i j : Fin n) :
    j ∈ affectedBy i rows ↔ ∃ b ∈ rows, i ∈ support b ∧ j ∈ support b := by
  induction rows with
  | nil => simp [affectedBy]
  | cons b bs ih =>
    by_cases has : i ∈ support b
    · have yes := (has_index_exact i (support b)).mpr has
      rw [affectedBy,ite_eq_left yes,List.mem_append,ih]
      constructor
      · rintro (used | ⟨r,there,source,destination⟩)
        · exact ⟨b,List.mem_cons_self,has,used⟩
        · exact ⟨r,List.mem_cons_of_mem _ there,source,destination⟩
      · rintro ⟨r,mem,source,destination⟩
        rcases List.mem_cons.mp mem with rfl | rest
        · exact Or.inl destination
        · exact Or.inr ⟨r,rest,source,destination⟩
    · have no : hasIndex i (support b) = false := by
        cases bit : hasIndex i (support b) with
        | false => rfl
        | true => exact False.elim (has ((has_index_exact _ _).mp bit))
      simp only [affectedBy,no,Bool.false_eq_true,ite_false,ih]
      constructor
      · rintro ⟨r,there,source,destination⟩
        exact ⟨r,List.mem_cons_of_mem _ there,source,destination⟩
      · rintro ⟨r,mem,source,destination⟩
        rcases List.mem_cons.mp mem with rfl | rest
        · exact False.elim (has source)
        · exact ⟨r,rest,source,destination⟩

private def derive {n : Nat} (rows : List (Bound (Fin n))) : List (Fin n) → List (Fin n)
  | [] => []
  | i::seen => affectedBy i rows ++ derive rows seen

private theorem mem_derive {n : Nat} (rows : List (Bound (Fin n))) (seen : List (Fin n)) (j : Fin n) :
    j ∈ derive rows seen ↔ ∃ i ∈ seen, j ∈ affectedBy i rows := by
  induction seen with
  | nil => simp [derive]
  | cons i rest ih =>
    simp only [derive,List.mem_append,ih]
    constructor
    · rintro (first | ⟨v,mem,found⟩)
      · exact ⟨i,List.mem_cons_self,first⟩
      · exact ⟨v,List.mem_cons_of_mem _ mem,found⟩
    · rintro ⟨v,mem,found⟩
      rcases List.mem_cons.mp mem with rfl | rest
      · exact Or.inl found
      · exact Or.inr ⟨v,rest,found⟩

def component {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) : List (Fin n) :=
  ConstraintWorklist.close (derive rows) (List.finRange n) [seed]

theorem component_has_seed {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) :
    seed ∈ component rows seed :=
  (ConstraintWorklist.closed (derive rows) (List.finRange n) [seed]).1
    (by simp)

theorem component_is_closed {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n)
    (b : Bound (Fin n)) (used : b ∈ rows) (i j : Fin n)
    (inComponent : i ∈ component rows seed) (fromI : i ∈ support b) (toJ : j ∈ support b) :
    j ∈ component rows seed := by
  apply (ConstraintWorklist.closed (derive rows)
    (List.finRange n) [seed]).2.2
  · exact (mem_derive rows _ _).mpr ⟨i,inComponent,(affected_iff rows i j).mpr ⟨b,used,fromI,toJ⟩⟩
  · exact List.mem_append_right _ (List.mem_finRange j)

theorem component_is_least {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n)
    (P : Fin n → Prop) (start : P seed)
    (closed : ∀ b ∈ rows, ∀ i ∈ support b, P i → ∀ j ∈ support b, P j) :
    ∀ j ∈ component rows seed, P j := by
  apply ConstraintWorklist.preserves (derive rows)
    (List.finRange n) [seed] P
  · intro i same
    have eq : i = seed := by simpa using same
    exact eq ▸ start
  · intro seen good j reachable
    obtain ⟨i,inside,new⟩ := (mem_derive rows _ _).mp reachable
    obtain ⟨b,used,fromI,toJ⟩ := (affected_iff rows i j).mp new
    exact closed b used i fromI (good i inside) j toJ

def maskOf {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) : Fin n → Bool :=
  fun i => hasIndex i (component rows seed)

def insideRows {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) :
    List (Bound (Fin n)) := rows.filter fun b => !exterior (maskOf rows seed) b

def outsideRows {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) :
    List (Bound (Fin n)) := rows.filter (exterior (maskOf rows seed))

theorem inside_rows_do_not_use_the_exterior {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n)
    (b : Bound (Fin n)) (inner : b ∈ insideRows rows seed) :
    exterior (fun i => !(maskOf rows seed i)) b = true := by
  classical
  obtain ⟨written,notOutside⟩ := List.mem_filter.mp inner
  have bad := (Bool.not_eq_true' _).mp notOutside
  have someUsed : ∃ i ∈ support b, maskOf rows seed i = true := by
    by_cases existsHit : ∃ i ∈ support b, maskOf rows seed i = true
    · exact existsHit
    · have allOutside : ∀ i ∈ support b, maskOf rows seed i = false := by
        intro i member
        cases h : maskOf rows seed i with
        | false => rfl
        | true => exact False.elim (existsHit ⟨i,member,h⟩)
      have good := (exterior_iff_support _ _).mpr allOutside
      rw [good] at bad
      contradiction
  obtain ⟨i,fromI,placed⟩ := someUsed
  apply (exterior_iff_support _ _).mpr
  intro j toJ
  have inComp : i ∈ component rows seed :=
    (has_index_exact _ _).mp placed
  have outComp := component_is_closed rows seed b written i j inComp fromI toJ
  simp [maskOf,(has_index_exact _ _).mpr outComp]

def splice {n : Nat} (mask : Fin n → Bool) (base inside : Assignment n) : Assignment n :=
  fun p i => if mask i then inside p i else base p i

private theorem splice_exterior {n : Nat} (mask : Fin n → Bool) (base inside : Assignment n) :
    keepsOutside mask base (splice mask base inside) := by
  intro p i h
  simp [splice,h]

private theorem splice_interior {n : Nat} (mask : Fin n → Bool) (base inside : Assignment n) :
    keepsOutside (fun i => !mask i) inside (splice mask base inside) := by
  intro p i h
  have yes : mask i = true := by cases c : mask i <;> simp_all
  simp [splice,yes]

private theorem splice_coherent {n : Nat} (mask : Fin n → Bool) (base inside : Assignment n)
    (outside : OutsideCoherent mask base) (localModel : Intro.Compatible inside) :
    Intro.Compatible (splice mask base inside) := by
  intro i c k q fit
  cases h : mask i with
  | false =>
    have avail : Probe.holdsAt c k (base .producer i) q := by simpa [splice,h] using fit
    have kept := outside i h c k q avail
    simpa [splice,h] using kept
  | true =>
    have avail : Probe.holdsAt c k (inside .producer i) q := by simpa [splice,h] using fit
    have kept := localModel i c k q avail
    simpa [splice,h] using kept

/-- Every ordinary signed row joins all slots that occur in it, including
contravariant and nested record occurrences. Connected components therefore
split the constraint problem without any type-specific recognizer. -/
theorem automatic_component_fibre_exact {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n)
    (base : Assignment n) (ext : OutsideCoherent (maskOf rows seed) base) :
    HasModel (maskOf rows seed) base rows ↔
      (∀ b ∈ outsideRows rows seed, Apply.Holds base b) ∧
      SignedCut.RowsSatisfiable (insideRows rows seed) := by
  constructor
  · rintro ⟨a,fixed,coherent,holds⟩
    refine ⟨?_,a,coherent,?_⟩
    · intro b outer
      obtain ⟨written,safe⟩ := List.mem_filter.mp outer
      exact (exterior_holds_exact _ base a fixed b safe).mp (holds b written)
    · intro b inner
      exact holds b (List.mem_filter.mp inner).1
  · rintro ⟨outside,inside,coherent,holds⟩
    let a := splice (maskOf rows seed) base inside
    have kept := splice_exterior (maskOf rows seed) base inside
    refine ⟨a,kept,splice_coherent _ _ _ ext coherent,?_⟩
    intro b written
    cases side : exterior (maskOf rows seed) b with
    | true =>
      exact (exterior_holds_exact _ base a kept b side).mpr
        (outside b (List.mem_filter.mpr ⟨written,side⟩))
    | false =>
      have used : b ∈ insideRows rows seed := List.mem_filter.mpr ⟨written,by simp [side]⟩
      have safe := inside_rows_do_not_use_the_exterior rows seed b used
      exact (exterior_holds_exact _ inside a (splice_interior _ _ _) b safe).mpr (holds b used)

/-- Without prescribing the exterior, the very same automatic partition
factors existence of a finite model into the two independent problems. -/
theorem automatic_component_exact {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n) :
    SignedCut.RowsSatisfiable rows ↔
      SignedCut.RowsSatisfiable (outsideRows rows seed) ∧
      SignedCut.RowsSatisfiable (insideRows rows seed) := by
  constructor
  · rintro ⟨a,coherent,holds⟩
    exact ⟨⟨a,coherent,fun b mem => holds b (List.mem_filter.mp mem).1⟩,
           ⟨a,coherent,fun b mem => holds b (List.mem_filter.mp mem).1⟩⟩
  · rintro ⟨⟨base,coherent,outer⟩,inner⟩
    have ext : OutsideCoherent (maskOf rows seed) base := fun i _ => coherent i
    obtain ⟨a,_,good,solves⟩ := (automatic_component_fibre_exact rows seed base ext).mpr ⟨outer,inner⟩
    exact ⟨a,good,solves⟩



structure Partition (n : Nat) where
  factors : List (List (Bound (Fin n)))
  closed : List (Bound (Fin n))

private def remaining {n : Nat} (rows : List (Bound (Fin n))) (seed : Fin n)
    (later : List (Fin n)) : List (Fin n) :=
  later.filter fun v => !maskOf rows seed v

/-- Traverse every component, removing the seed and all its connected
variables in each nonempty round. The bound is the original slot count. -/
private def factorAllFrom {n : Nat} : Nat → List (Fin n) → List (Bound (Fin n)) → Partition n
  | 0,_,rows | _,[],rows => ⟨[],rows⟩
  | k+1,seed::later,rows =>
    let rest := factorAllFrom k (remaining rows seed later) (outsideRows rows seed)
    ⟨insideRows rows seed :: rest.factors,rest.closed⟩

def factorAll {n : Nat} (rows : List (Bound (Fin n))) : Partition n :=
  factorAllFrom n (List.finRange n) rows

private theorem factor_all_from_exact {n : Nat} (k : Nat) (active : List (Fin n))
    (rows : List (Bound (Fin n))) :
    let result := factorAllFrom k active rows
    SignedCut.RowsSatisfiable rows ↔ SignedCut.RowsSatisfiable result.closed ∧
      ∀ r ∈ result.factors, SignedCut.RowsSatisfiable r := by
  induction k generalizing active rows with
  | zero => simp [factorAllFrom]
  | succ k ih =>
    cases active with
    | nil => simp [factorAllFrom]
    | cons i later =>
      let rest := factorAllFrom k (remaining rows i later) (outsideRows rows i)
      change SignedCut.RowsSatisfiable rows ↔ SignedCut.RowsSatisfiable rest.closed ∧
        ∀ r ∈ (insideRows rows i :: rest.factors), SignedCut.RowsSatisfiable r
      rw [automatic_component_exact rows i]
      have eqn := ih (remaining rows i later) (outsideRows rows i)
      change SignedCut.RowsSatisfiable (outsideRows rows i) ↔
        SignedCut.RowsSatisfiable rest.closed ∧
        ∀ r ∈ rest.factors, SignedCut.RowsSatisfiable r at eqn
      rw [eqn]
      simp only [List.forall_mem_cons]
      constructor
      · rintro ⟨⟨closer,recursed⟩,inner⟩
        exact ⟨closer,inner,recursed⟩
      · rintro ⟨closer,inner,recursed⟩
        exact ⟨⟨closer,recursed⟩,inner⟩

theorem factor_all_exact {n : Nat} (rows : List (Bound (Fin n))) :
    SignedCut.RowsSatisfiable rows ↔ SignedCut.RowsSatisfiable (factorAll rows).closed ∧
      ∀ r ∈ (factorAll rows).factors, SignedCut.RowsSatisfiable r :=
  factor_all_from_exact n (List.finRange n) rows

private theorem factor_all_leaves_closed {n : Nat} (k : Nat) (active : List (Fin n))
    (rows : List (Bound (Fin n))) (enough : active.length ≤ k)
    (covers : ∀ b ∈ rows, support b ⊆ active) :
    ∀ b ∈ (factorAllFrom k active rows).closed, exterior (fun _ => true) b = true := by
  induction k generalizing active rows with
  | zero =>
    have empty : active = [] := List.length_eq_zero_iff.mp (by omega)
    subst active
    intro b written
    apply (exterior_iff_support _ _).mpr
    intro j occurrence
    exact False.elim (List.not_mem_nil (covers b written occurrence))
  | succ k ih =>
    cases active with
    | nil =>
      intro b written
      apply (exterior_iff_support _ _).mpr
      intro j occurrence
      exact False.elim (List.not_mem_nil (covers b written occurrence))
    | cons i later =>
      have length : (remaining rows i later).length ≤ k :=
        Nat.le_trans (List.length_filter_le _ _) (by simpa using enough)
      have sub : ∀ b ∈ outsideRows rows i, support b ⊆ remaining rows i later := by
        intro b mem j used
        obtain ⟨written,untouched⟩ := List.mem_filter.mp mem
        have outside : maskOf rows i j = false := (exterior_iff_support _ _).mp untouched j used
        have inside : maskOf rows i i = true := (has_index_exact _ _).mpr (component_has_seed rows i)
        apply List.mem_filter.mpr
        refine ⟨?_,by simp [outside]⟩
        rcases List.mem_cons.mp (covers b written used) with rfl|tail
        · rw [inside] at outside
          contradiction
        · exact tail
      exact ih (remaining rows i later) (outsideRows rows i) length sub

theorem factor_all_closed_residue {n : Nat} (rows : List (Bound (Fin n))) :
    ∀ b ∈ (factorAll rows).closed, exterior (fun _ => true) b = true :=
  factor_all_leaves_closed n (List.finRange n) rows (by simp) (fun _ _ _ _ => List.mem_finRange _)

#print axioms factorAll
#print axioms factor_all_exact
#print axioms factor_all_closed_residue


#print axioms component
#print axioms automatic_component_fibre_exact

open ProjectionGraph.SignedPaths.ClosedCastPlan in
/-- Total structural check for a closed subtype row. The old certified
check remains a shortcut, not an assumption of support. -/
def checkClosedSubtype (s t : MonoTy) : Bool := SparseSeparation.checkFast s t

open ProjectionGraph.SignedPaths.ClosedCastPlan in
theorem check_closed_subtype_exact (s t : MonoTy) :
    checkClosedSubtype s t = true ↔ Subtype s t :=
  SparseSeparation.check_fast_exact s t

private def groundAssignment {n : Nat} : Assignment n := fun _ _ => .any

private def checkGroundBound {n : Nat} (a : Assignment n) : Bound (Fin n) → Bool
  | .accepts p d => GroundCheck.accepts (p.subst a) (d.subst a)
  | .subtype p q => checkClosedSubtype (p.subst a) (q.subst a)

theorem check_ground_bound_exact {n : Nat} (a : Assignment n) (row : Bound (Fin n)) :
    checkGroundBound a row = true ↔ Apply.Holds a row := by
  cases row with
  | accepts p d => exact GroundCheck.accepts_iff _ _
  | subtype p q => exact check_closed_subtype_exact _ _

/-- Check an assignment against the original scheme. A certificate is
accepted only if all written bounds and all paired parameter views hold.
The input already supplies the assignment: no search is done here. -/
def validateAssigned (s : Scheme) (a : Assignment s.parameters) : Option MonoTy :=
  if (List.finRange s.parameters).all (fun i =>
    ClosedSpine.checkPair (a .demand i) (a .producer i)) &&
    s.bounds.all (checkGroundBound a) then some (s.body.subst a) else none

theorem validate_assigned_exact (s : Scheme) (a : Assignment s.parameters) (t : MonoTy) :
    validateAssigned s a = some t ↔ Intro.Compatible a ∧
      (∀ b ∈ s.bounds, Apply.Holds a b) ∧ s.body.subst a = t := by
  by_cases good : ((List.finRange s.parameters).all (fun i =>
    ClosedSpine.checkPair (a .demand i) (a .producer i)) &&
    s.bounds.all (checkGroundBound a)) = true
  · have ⟨cohere,rows⟩ := Bool.and_eq_true_iff.mp good
    have compatible : Intro.Compatible a := fun i =>
      (ClosedSpine.check_pair_exact ..).mp ((List.all_eq_true.mp cohere) i (List.mem_finRange i))
    have available : ∀ b ∈ s.bounds, Apply.Holds a b := fun b mem =>
      (check_ground_bound_exact ..).mp ((List.all_eq_true.mp rows) b mem)
    rw [validateAssigned,ite_eq_left good,Option.some.injEq]
    exact ⟨fun eq => ⟨compatible,available,eq⟩,fun h => h.2.2⟩
  · rw [validateAssigned,ite_eq_right good]
    constructor
    · intro impossible; cases impossible
    · rintro ⟨compatible,rows,_⟩
      exact False.elim (good (Bool.and_eq_true_iff.mpr
        ⟨List.all_eq_true.mpr (fun i _ => (ClosedSpine.check_pair_exact ..).mpr (compatible i)),
         List.all_eq_true.mpr (fun b used => (check_ground_bound_exact ..).mpr (rows b used))⟩))

theorem instance_iff_checked_assignment (s : Scheme) (t : MonoTy) :
    s.Instance t ↔ ∃ a : Assignment s.parameters, validateAssigned s a = some t := by
  constructor
  · rintro ⟨a,compat,rows,eq⟩
    exact ⟨a,(validate_assigned_exact _ _ _).mpr
      ⟨fun i c k q obs => compat i c k q obs,fun b mem => by
        cases b <;> exact rows _ mem,eq⟩⟩
  · rintro ⟨a,validation⟩
    obtain ⟨compat,rows,eq⟩ := (validate_assigned_exact _ _ _).mp validation
    exact ⟨a,fun i c k q obs => compat i c k q obs,fun b mem => by
      cases b <;> exact rows _ mem,eq⟩

#print axioms validateAssigned
#print axioms validate_assigned_exact
#print axioms instance_iff_checked_assignment

/-- For a residue known to have no slot occurrences, the assignment
is irrelevant. Substitution by Any is not a guess for an unknown type. -/
def checkClosedRemainder {n : Nat} (rows : List (Bound (Fin n))) : Bool :=
  ((factorAll rows).closed).all (checkGroundBound groundAssignment)

theorem check_closed_remainder_exact {n : Nat} (rows : List (Bound (Fin n))) :
    checkClosedRemainder rows = true ↔ SignedCut.RowsSatisfiable (factorAll rows).closed := by
  rw [checkClosedRemainder,List.all_eq_true]
  constructor
  · intro all
    exact ⟨groundAssignment,Intro.anyCompatible,
      fun row mem => (check_ground_bound_exact _ row).mp (all row mem)⟩
  · rintro ⟨a,_,valid⟩ b mem
    apply (check_ground_bound_exact _ b).mpr
    have same : keepsOutside (fun _ => true) groundAssignment a := by
      intro _ _ impossible
      cases impossible
    exact (exterior_holds_exact _ groundAssignment a same b (factor_all_closed_residue _ _ mem)).mp (valid b mem)

theorem factor_all_with_closed_decision {n : Nat} (rows : List (Bound (Fin n))) :
    SignedCut.RowsSatisfiable rows ↔ checkClosedRemainder rows = true ∧
      ∀ r ∈ (factorAll rows).factors, SignedCut.RowsSatisfiable r :=
  (factor_all_exact rows).trans (and_congr (check_closed_remainder_exact rows).symm Iff.rfl)

#print axioms checkClosedSubtype
#print axioms checkClosedRemainder
#print axioms check_closed_subtype_exact
#print axioms factor_all_with_closed_decision

end Yulang.Goal.ConstraintLanguage.ResidualComponents
