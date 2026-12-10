import Goal.SynthesizeShared
import Goal.ProjectionGraph
import Goal.CloseWrittenType

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedInferenceWitness

open SharedGroundModel SharedRecordCertificate

/-- Rename only internal slots. Root variables and authored labels have
already been resolved; the witness does not rewrite the returned scheme. -/
def rename (s : Scheme) (f : Fin s.parameters → Fin s.parameters) : Scheme :=
  ⟨s.parameters,s.bounds.map (Apply.mapBound f),s.body.subst (fun _ i => .param (f i))⟩

theorem instance_readback (s : Scheme) (f : Fin s.parameters → Fin s.parameters)
    (u : MonoTy) (result : (rename s f).Instance u) : s.Instance u := by
  obtain ⟨a,good,holds,output⟩ := result
  let b : Lexical.Assignment s.parameters := fun p i => a p (f i)
  refine ⟨b,(fun i => good (f i)),?_,?_⟩
  · intro edge used
    have onRenamed (edge' : Bound (Fin s.parameters))
        (mem : edge' ∈ (rename s f).bounds) : Apply.Holds a edge' := by
      cases edge' <;> exact holds _ mem
    have valid := onRenamed (Apply.mapBound f edge) (List.mem_map.mpr ⟨edge,used,rfl⟩)
    have here := (Apply.holds_mapBound f a edge).mp valid
    cases edge <;> exact here
  · change s.body.subst b = u
    change (s.body.subst (fun _ i => .param (f i))).subst a = u at output
    exact (Apply.subst_rename f a s.body).symm.trans output

theorem instance_forward (s : Scheme) (f g : Fin s.parameters → Fin s.parameters)
    (inverse : ∀ i, g (f i) = i) (u : MonoTy) (result : s.Instance u) :
    (rename s f).Instance u := by
  obtain ⟨a,good,holds,output⟩ := result
  let b : Lexical.Assignment s.parameters := fun p i => a p (g i)
  have roundTrip : (fun p i => b p (f i)) = a := by
    funext p i
    exact congrArg (a p) (inverse i)
  refine ⟨b,(fun i => good (g i)),?_,?_⟩
  · intro edge mem
    obtain ⟨old,used,same⟩ := List.mem_map.mp mem
    have orig : Apply.Holds a old := by cases old <;> exact holds _ used
    have new := (Apply.holds_mapBound f b old).mpr (by rwa [roundTrip])
    rw [same] at new
    cases edge <;> exact new
  · change (s.body.subst (fun _ i => .param (f i))).subst b = u
    rw [Apply.subst_rename,roundTrip]
    exact output

theorem reversed_instance_iff (s : Scheme) (u : MonoTy) :
    (rename s Fin.rev).Instance u ↔ s.Instance u :=
  ⟨instance_readback _ _ _,instance_forward _ _ _ Fin.rev_rev _⟩

/-- Read a rigid call argument requirement already written in a source-
generated constraint. References that would make the candidate circular
are not installed in the DAG. -/
def demandHint {n : Nat} (slot : Nat) : Bound (Fin n) → Option (Ty (Fin slot) .demand)
  | .subtype (.arrow demand _) (.arrow (.param i) _) =>
    if i.val=slot then SynthesizeShared.restrict slot demand else none
  | _ => none

def producerHint {n : Nat} (slot : Nat) : Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .subtype (.arrow _ output) (.arrow _ (.param i)) =>
    if i.val=slot then SynthesizeShared.restrict slot output else none
  | .subtype (.record fields) (.record (.cons label (.param i) .nil)) =>
    if i.val=slot then (readField fields label).bind (SynthesizeShared.restrict slot) else none
  | .subtype source (.param i) =>
    if i.val=slot then SynthesizeShared.restrict slot source else none
  | _ => none

def fieldHint {n : Nat} (slot : Nat) : Bound (Fin n) → Option (Nat × Ty (Fin slot) .producer)
  | .subtype (.param i) (.record (.cons label value .nil)) =>
    if i.val=slot then
      some (label,(SynthesizeShared.restrict slot value).getD .any)
    else none
  | _ => none

def fieldsHint (s : Scheme) (slot : Nat) : Option (Ty (Fin slot) .producer) :=
  match s.bounds.filterMap (fieldHint slot) with
  | [] => none
  | fs => some (.record (fs.foldr (fun (label,t) rest => .cons label t rest) .nil))

private def namedDemand {n : Nat} (written : List (Bound (Fin n))) (key : Fin n) :
    Option (Ty (Fin n) .demand) :=
  written.findSome? fun e =>
    match e with
    | .subtype (.arrow d _) (.arrow (.param name) _) =>
      if key.val=name.val then some d else none
    | _ => none

/-- A projection can produce the input to an annotated call. If the
call writes a closed requirement, try that producer view at the
argument's own slot. An intersection need not have a faithful producer
view, so this candidate still must pass all original ground checks. -/
def closedArgumentHint {n : Nat} (written : List (Bound (Fin n))) (slot : Nat) :
    Bound (Fin n) → Option (Ty (Fin slot) .producer)
  | .accepts (.param i) d => do
    if i.val != slot then none else
      let known ← match d with
        | .param key => namedDemand written key
        | _ => some d
      let solid ← CloseWrittenType.close known
      some ((PolarView.producerView solid).subst (fun _ x => x.elim))
  | _ => none

/-- A proposed code uses only definitions earlier in the chosen order.
When no producer information is fixed, keep the producer top and use
the written argument requirement, rather than forcing the demand bottom. -/
def propose (s : Scheme) : (count : Nat) → Table count
  | 0 => .empty
  | slot+1 =>
    let known := ((s.bounds.findSome? (producerHint slot)).orElse
      (fun _ => (fieldsHint s slot).orElse
        (fun _ => (s.bounds.findSome? (SynthesizeShared.definitionHint slot)).orElse
          (fun _ => s.bounds.findSome? (closedArgumentHint s.bounds slot))))).getD .any
    let need := if known = .any then (s.bounds.findSome? (demandHint slot)).getD .any else .never
    .extend (propose s slot) (fun
      | .producer => known
      | .demand => need)

def checks (s : Scheme) : Bool :=
  certifyWidthDepth s (propose s s.parameters)

/-- The shared candidate is unchanged. The size of the parameter list used
to undercount recursion through a closed target. Saturating the comparison
at its target depth retains every old positive candidate. -/
theorem checks_preserve_parameter_budget (s : Scheme)
    (previous : certifyWidth s (propose s s.parameters) (s.parameters+4) = true) :
    checks s = true :=
  width_depth_preserves_acceptance _ _ _ previous

theorem checked (s : Scheme) (ok : checks s = true) : ∃ t, s.Instance t := by
  let table := propose s s.parameters
  have h := width_depth_certificate_sound s table ok
  refine ⟨s.body.subst (expand table),expand table,h.1,?_,rfl⟩
  intro b used
  cases b <;> exact h.2 _ used

/-- Try the source's slot order and its reverse. This is not topological
sorting of arbitrary dependencies. The independently checked candidate
can only witness nonemptiness of the original unmodified scheme. -/
def either (s : Scheme) : Bool := checks s || checks (rename s Fin.rev)

theorem witnessed (s : Scheme) (ok : either s = true) : ∃ t, s.Instance t := by
  rcases Bool.or_eq_true_iff.mp ok with direct | reversed
  · exact checked s direct
  · obtain ⟨t,good⟩ := checked (rename s Fin.rev) reversed
    exact ⟨t,(reversed_instance_iff s t).mp good⟩

/-- Group outputs only for the purpose of finding one model. Even a
non-injective slot map is safe to reflect back to the original bounds. -/
def projectionPlan (s : Scheme) : Fin s.parameters → Fin s.parameters :=
  let edges := s.bounds.filterMap ProjectionGraph.decode
  let exact := ProjectionGraph.bucketSaturate edges s.parameters (ProjectionGraph.identity _)
  exact.rep

private def dependencies {n : Nat} (edges : List (ProjectionGraph.Edge n)) :
    Array (List (Fin n)) :=
  edges.foldl (fun (items : Array (List (Fin n))) e =>
    items.setIfInBounds e.receiver.val (e.payload :: items.getD e.receiver.val []))
    (Array.replicate n [])

private def ready {n : Nat} (deps : Array (List (Fin n))) (done : Array Bool)
    (i : Fin n) : Bool :=
  (deps.getD i.val []).all (fun j => done.getD j.val false)

private def schedule {n : Nat} (deps : Array (List (Fin n))) :
    Nat → List (Fin n) → Array Bool → List (Fin n) → Option (List (Fin n))
  | _,[],_,built => some built.reverse
  | 0,_::_,_,_ => none
  | budget+1,pending@(_::_),done,built =>
    match pending.find? (ready deps done) with
    | none => none
    | some next =>
      schedule deps budget (pending.filter (fun i => i.val != next.val))
        (done.setIfInBounds next.val true) (next::built)

private theorem drop_ready_decreases {n : Nat} (deps : Array (List (Fin n)))
    (done : Array Bool) (pending : List (Fin n)) (next : Fin n)
    (chosen : pending.find? (ready deps done) = some next) :
    (pending.filter (fun i => i.val != next.val)).length < pending.length := by
  apply List.length_filter_lt_length_iff_exists.mpr
  exact ⟨next,List.mem_of_find?_eq_some chosen,by simp⟩

/-- Each successful scheduling step removes the selected pending slot.
The remaining slot list itself is the termination measure. -/
private def scheduleStructural {n : Nat} (deps : Array (List (Fin n)))
    (pending : List (Fin n)) (done : Array Bool) (built : List (Fin n)) :
    Option (List (Fin n)) :=
  match pending with
  | [] => some built.reverse
  | p::ps =>
    match _chosen : (p::ps).find? (ready deps done) with
    | none => none
    | some next =>
      scheduleStructural deps ((p::ps).filter (fun i => i.val != next.val))
        (done.setIfInBounds next.val true) (next::built)
termination_by pending.length
decreasing_by exact drop_ready_decreases deps done (p::ps) next _chosen

/-- A ready step consumes one pending slot. The input list length is
already sufficient for the intrinsic traversal; a larger budget cannot
make a different order, nor cause a previously stalled graph to finish. -/
theorem schedule_bound_sufficient {n : Nat} (deps : Array (List (Fin n)))
    (budget : Nat) (pending : List (Fin n)) (done : Array Bool) (built : List (Fin n))
    (enough : pending.length ≤ budget) :
    schedule deps budget pending done built = scheduleStructural deps pending done built := by
  induction budget generalizing pending done built with
  | zero =>
    have empty : pending = [] := List.length_eq_zero_iff.mp (Nat.le_zero.mp enough)
    subst pending
    rw [schedule,scheduleStructural]
  | succ budget ih =>
    cases pending with
    | nil => rw [schedule,scheduleStructural]
    | cons p ps =>
      rw [schedule,scheduleStructural]
      cases chosen : (p::ps).find? (ready deps done) with
      | none => rfl
      | some next =>
        apply ih
        exact Nat.lt_succ_iff.mp (Nat.lt_of_lt_of_le
          (drop_ready_decreases deps done _ _ chosen) enough)

def projectionOrder (s : Scheme) : Option (List (Fin s.parameters)) :=
  let edges := s.bounds.filterMap ProjectionGraph.decode
  scheduleStructural (dependencies edges) (List.finRange s.parameters)
    (Array.replicate s.parameters false) []

theorem projection_order_preserves_candidate (s : Scheme) :
    projectionOrder s =
      schedule (dependencies (s.bounds.filterMap ProjectionGraph.decode))
        s.parameters (List.finRange s.parameters) (Array.replicate s.parameters false) [] :=
  (schedule_bound_sufficient _ _ _ _ _ (by simp)).symm

private theorem min_pending_rank {n : Nat} (rank : Fin n → Nat) (first : Fin n)
    (rest : List (Fin n)) :
    ∃ i ∈ first::rest, ∀ j ∈ first::rest, rank i ≤ rank j := by
  induction rest generalizing first with
  | nil =>
    refine ⟨first,by simp,?_⟩
    intro j used
    have same := List.mem_singleton.mp used
    subst j
    exact Nat.le_refl _
  | cons x xs ih =>
    obtain ⟨i,used,least⟩ := ih x
    by_cases keep : rank first ≤ rank i
    · refine ⟨first,List.mem_cons_self,?_⟩
      intro j hm
      rcases List.mem_cons.mp hm with rfl | member
      · exact Nat.le_refl _
      · exact Nat.le_trans keep (least j member)
    · refine ⟨i,List.mem_cons_of_mem _ used,?_⟩
      intro j hm
      rcases List.mem_cons.mp hm with rfl | member
      · exact Nat.le_of_lt (Nat.lt_of_not_ge keep)
      · exact least j member

private theorem keeps_completed {n : Nat} (done : Array Bool) (size : done.size = n)
    (selected : Fin n) (pending : List (Fin n))
    (known : ∀ i, i ∉ pending → done.getD i.val false = true) :
    ∀ i, i ∉ pending.filter (fun k => k.val != selected.val) →
      (done.setIfInBounds selected.val true).getD i.val false = true := by
  intro i noLonger
  have valid : i.val < done.size := by simp [size]
  simp only [Array.getD_eq_getD_getElem?,Array.getElem?_setIfInBounds]
  by_cases same : selected.val = i.val
  · simp [same,valid]
  · simp only [same,ite_false]
    rw [← Array.getD_eq_getD_getElem?]
    apply known i
    intro h
    exact noLonger (List.mem_filter.mpr ⟨h,by
      have ne : i.val ≠ selected.val := fun e => same e.symm
      simp [ne]⟩)

private theorem ranked_schedule_succeeds {n : Nat} (deps : Array (List (Fin n)))
    (rank : Fin n → Nat) (strict : ∀ i j, j ∈ deps.getD i.val [] → rank j < rank i)
    (pending : List (Fin n)) (done : Array Bool) (built : List (Fin n))
    (size : done.size = n) (known : ∀ i, i ∉ pending → done.getD i.val false = true) :
    ∃ order, scheduleStructural deps pending done built = some order := by
  cases casesPending : pending with
  | nil => exact ⟨built.reverse,scheduleStructural.eq_1 ..⟩
  | cons first rest =>
    have localKnown : ∀ i, i ∉ first::rest → done.getD i.val false = true := by
      simpa only [casesPending] using known
    obtain ⟨candidate,member,least⟩ := min_pending_rank rank first rest
    have readyNow : ready deps done candidate = true := by
      apply List.all_eq_true.mpr
      intro j used
      apply localKnown j
      intro late
      exact Nat.not_lt_of_ge (least j late) (strict candidate j used)
    cases found : (first::rest).find? (ready deps done) with
    | none =>
      exact False.elim ((List.find?_eq_none.mp found candidate member) (by simpa using readyNow))
    | some selected =>
      obtain ⟨order,hits⟩ := ranked_schedule_succeeds deps rank strict
        ((first::rest).filter (fun k => k.val != selected.val))
        (done.setIfInBounds selected.val true) (selected::built)
        (by simpa [Array.size_setIfInBounds] using size) (keeps_completed done size selected _ localKnown)
      refine ⟨order,?_⟩
      rw [scheduleStructural.eq_2]
      split
      · rename_i noChoice
        rw [found] at noChoice
        contradiction
      · rename_i other choice
        have equal := Option.some.inj (found.symm.trans choice)
        subst other
        exact hits
termination_by pending.length
decreasing_by
  rw [casesPending]
  exact drop_ready_decreases deps done (first::rest) selected found

private theorem collect_dependencies_rank {n : Nat} (edges : List (ProjectionGraph.Edge n))
    (rank : Fin n → Nat) (strict : ∀ e ∈ edges, rank e.payload < rank e.receiver)
    (ds : Array (List (Fin n))) (size : ds.size = n)
    (early : ∀ i j, j ∈ ds.getD i.val [] → rank j < rank i) :
    let out := edges.foldl (fun (items : Array (List (Fin n))) e =>
      items.setIfInBounds e.receiver.val (e.payload :: items.getD e.receiver.val [])) ds
    ∀ i j, j ∈ out.getD i.val [] → rank j < rank i := by
  induction edges generalizing ds with
  | nil => exact early
  | cons e es ih =>
    let next := ds.setIfInBounds e.receiver.val (e.payload :: ds.getD e.receiver.val [])
    change ∀ i j, j ∈ (es.foldl _ next).getD i.val [] → rank j < rank i
    apply ih (fun edge used => strict edge (List.mem_cons_of_mem _ used)) next
    · simpa [next,Array.size_setIfInBounds] using size
    · intro i j used
      have valid : e.receiver.val < ds.size := by simp [size]
      by_cases same : e.receiver = i
      · subst i
        have eq : next.getD e.receiver.val [] = e.payload :: ds.getD e.receiver.val [] := by
          simp [next,Array.getD_eq_getD_getElem?,valid]
        rw [eq] at used
        rcases List.mem_cons.mp used with rfl | inside
        · exact strict e List.mem_cons_self
        · exact early _ _ inside
      · have different : e.receiver.val ≠ i.val := fun h => same (Fin.ext h)
        have eq : next.getD i.val [] = ds.getD i.val [] := by
          simp [next,Array.getD_eq_getD_getElem?,different]
        exact early i j (eq ▸ used)

/-- Every strict rank on the written resolved edges guarantees that
the structural scheduler returns an order. This does not assert those
orders give a compatible assignment for the full scheme. -/
theorem projection_order_exists_of_written_rank (s : Scheme) (rank : Fin s.parameters → Nat)
    (strict : ∀ e ∈ s.bounds.filterMap ProjectionGraph.decode, rank e.payload < rank e.receiver) :
    ∃ order, projectionOrder s = some order := by
  let edges := s.bounds.filterMap ProjectionGraph.decode
  have proof : ∀ i j, j ∈ (dependencies edges).getD i.val [] → rank j < rank i :=
    collect_dependencies_rank edges rank strict (Array.replicate s.parameters []) (by simp) (by
      intro i j used
      have absent : (Array.replicate s.parameters ([] : List (Fin s.parameters))).getD i.val [] = [] := by
        simp [Array.getD_eq_getD_getElem?]
      rw [absent] at used
      exact False.elim (List.not_mem_nil used))
  exact ranked_schedule_succeeds _ rank proof _ _ _ (by simp)
    (fun i out => False.elim (out (List.mem_finRange i)))

def orderMap {n : Nat} (order : List (Fin n)) (i : Fin n) : Fin n :=
  let rank := (order.map Fin.val).idxOf i.val
  if valid : rank<n then ⟨rank,valid⟩ else i

/-- Pick a dependency order using projection edges only. The order and
its contents are candidate data: the certificate checker checks every
original bound even if a projection was omitted by the sorter. -/
def ordered (s : Scheme) : Bool :=
  (projectionOrder s).any (fun order => checks (rename s (orderMap order)))

theorem ordered_sound (s : Scheme) (ok : ordered s = true) : ∃ t, s.Instance t := by
  cases path : projectionOrder s with
  | none => simp [ordered,path] at ok
  | some order =>
    have source : checks (rename s (orderMap order)) = true := by simpa [ordered,path] using ok
    obtain ⟨t,valid⟩ := checked _ source
    exact ⟨t,instance_readback _ _ _ valid⟩

def coalesces (s : Scheme) : Bool :=
  let grouped := rename s (projectionPlan s)
  ProjectionGraph.hasSharedNestedEdge (s.bounds.filterMap ProjectionGraph.decode) &&
    (ordered grouped || either grouped)

theorem coalesces_sound (s : Scheme) (ok : coalesces s = true) : ∃ t, s.Instance t := by
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).2 with ready | plain
  · obtain ⟨t,found⟩ := ordered_sound _ ready
    exact ⟨t,instance_readback _ _ _ found⟩
  · obtain ⟨t,found⟩ := witnessed _ plain
    exact ⟨t,instance_readback _ _ _ found⟩

#print axioms checks
#print axioms witnessed
end Yulang.Goal.SharedInferenceWitness
