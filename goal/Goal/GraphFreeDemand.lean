import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.GraphFreeDemand

open Lexical

mutual
  def keys {n : Nat} {p : Polarity} : Ty (Fin n) p → List Nat
    | .param i => [i.val]
    | .arrow d u => keys d ++ keys u
    | .union l r => keys l ++ keys r
    | .inter l r => keys l ++ keys r
    | .record fs => rowKeys fs
    | _ => []
  termination_by structural t => t

  def rowKeys {n : Nat} {p : Polarity} : RecordTy (Fin n) p → List Nat
    | .nil => []
    | .cons _ x tail => keys x ++ rowKeys tail
  termination_by structural fs => fs
end

theorem subs_agree {n : Nat} {p : Polarity} (t : Ty (Fin n) p)
    (a b : Assignment n) (agreement : ∀ i, i.val ∈ keys t → ∀ q, a q i = b q i) :
    t.subst a = t.subst b := by
  revert agreement
  apply Ty.rec (motive_1 := fun _ t =>
    (∀ i, i.val ∈ keys t → ∀ q, a q i = b q i) → t.subst a = t.subst b)
    (motive_2 := fun _ fs =>
    (∀ i, i.val ∈ rowKeys fs → ∀ q, a q i = b q i) → fs.subst a = fs.subst b)
    (t := t)
  case param =>
    intro p i h
    exact h i (by simp [keys]) p
  case arrow =>
    intro p x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case union =>
    intro x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case inter =>
    intro x y hx hy h
    rw [Ty.subst,Ty.subst,hx (fun i seen => h i (List.mem_append_left _ seen)),
      hy (fun i seen => h i (List.mem_append_right _ seen))]
  case record => intro p fs ih h; exact congrArg Ty.record (ih h)
  case cons =>
    intro p label t rest ih1 ih2 h
    rw [RecordTy.subst,RecordTy.subst,ih1 (fun i seen => h i (List.mem_append_left _ seen)),
      ih2 (fun i seen => h i (List.mem_append_right _ seen))]
  all_goals intros; rfl

/-- A bare right-hand slot can be filled with top in both views
whether it names a demand requirement or a producer ceiling. All
nested occurrences and left-hand occurrences still pin the slot. -/
def pinnedBy {n : Nat} : Bound (Fin n) → List Nat
  | .subtype p (.param _) | .accepts p (.param _) => keys p
  | .subtype p q => keys p ++ keys q
  | .accepts p q => keys p ++ keys q

def pinned (s : Scheme) : List Nat := s.bounds.flatMap pinnedBy

def keep {n : Nat} (blocked : List Nat) : Bound (Fin n) → Bool
  | .subtype _ (.param k) | .accepts _ (.param k) => blocked.contains k.val
  | _ => true

def prune (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.filter (keep (pinned s)),s.body⟩

def completeViews {n : Nat} (blocked : List Nat) (a : Assignment n) : Assignment n :=
  fun p i => if blocked.contains i.val then a p i else .any

private theorem agrees {n : Nat} (blocked : List Nat) (a : Assignment n) (i : Fin n)
    (seen : i.val ∈ blocked) (p : Polarity) :
    completeViews blocked a p i = a p i := by
  simp [completeViews,seen]

theorem complete_compatible {n : Nat} (blocked : List Nat) (a : Assignment n)
    (compatible : Intro.Compatible a) : Intro.Compatible (completeViews blocked a) := by
  intro i c depth probe witnesses
  by_cases carries : i.val ∈ blocked
  · simp only [agrees blocked a i carries] at witnesses ⊢
    exact compatible _ _ _ _ witnesses
  · simp only [completeViews,List.contains_iff_mem,carries,ite_false] at witnesses ⊢
    cases depth <;> cases probe <;> exact witnesses

private theorem pinned_bound (s : Scheme) (b : Bound (Fin s.parameters))
    (actual : b ∈ s.bounds) {i : Nat} (marked : i ∈ pinnedBy b) : i ∈ pinned s :=
  List.mem_flatMap.mpr ⟨b,actual,marked⟩

private theorem kept_agreement (s : Scheme) (b : Bound (Fin s.parameters))
    (seen : b ∈ s.bounds) (stay : keep (pinned s) b = true)
    (a : Assignment s.parameters) :
    Apply.Holds a b → Apply.Holds (completeViews (pinned s) a) b := by
  intro holds
  cases b with
  | subtype p q =>
    have left := subs_agree p _ a (fun i used => agrees _ a i
      (pinned_bound s _ seen (by cases q <;> first | exact used | exact List.mem_append_left _ used)))
    have right := subs_agree q _ a (fun i used => by
      apply agrees _ a i
      cases q with
      | param k =>
        have value : i.val = k.val := by simpa [keys] using used
        rw [value]
        simpa [keep,List.contains_iff_mem] using stay
      | _ => exact pinned_bound s _ seen (List.mem_append_right _ used))
    simpa only [Apply.Holds,left,right] using holds
  | accepts p d =>
    have left := subs_agree p _ a (fun i used => agrees _ a i
      (pinned_bound s _ seen (by cases d <;> first | exact used | exact List.mem_append_left _ used)))
    have right := subs_agree d _ a (fun i used => by
      apply agrees _ a i
      cases d with
      | param k =>
        have value : i.val = k.val := by simpa [keys] using used
        rw [value]
        simpa [keep,List.contains_iff_mem] using stay
      | _ =>
        exact pinned_bound s _ seen (List.mem_append_right _ used))
    simpa only [Apply.Holds,left,right] using holds

private theorem dropped_trivial (s : Scheme) (b : Bound (Fin s.parameters))
    (gone : ¬ keep (pinned s) b = true) (a : Assignment s.parameters) :
    Apply.Holds (completeViews (pinned s) a) b := by
  cases b with
  | subtype p q =>
    cases q <;> try exact False.elim (gone rfl)
    rename_i k
    have clear : k.val ∉ pinned s := by simpa [keep,List.contains_iff_mem] using gone
    have top : (Ty.param k : Ty (Fin s.parameters) .producer).subst
        (completeViews (pinned s) a) = .any := by simp [Ty.subst,completeViews,clear]
    rw [Apply.Holds,top]
    apply FunctionOrder.subtype_of_probes
    intro c depth obs seen
    cases depth <;> cases obs <;> simp_all [Probe.holdsAt,Probe.step]
  | accepts p d =>
    cases d <;> try exact False.elim (gone rfl)
    rename_i k
    have clear : k.val ∉ pinned s := by simpa [keep,List.contains_iff_mem] using gone
    have top : (Ty.param k : Ty (Fin s.parameters) .demand).subst
        (completeViews (pinned s) a) = .any := by simp [Ty.subst,completeViews,clear]
    rw [Apply.Holds,top]
    exact FunctionOrder.acceptsAny _ _

/-- This transformation preserves *existence*, not all return instances.
The completed assignment may change the body. Decision uses the pruned
constraints, but the original scheme is what inference returns. -/
theorem prune_equisatisfiable (s : Scheme) :
    (∃ t, (prune s).Instance t) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨_,a,coherent,holds,_⟩
    let filled := completeViews (pinned s) a
    refine ⟨s.body.subst filled,filled,complete_compatible _ _ coherent,?_,rfl⟩
    intro b seen
    have valid : Apply.Holds filled b := by
      by_cases stay : keep (pinned s) b = true
      · have inPruned : b ∈ (prune s).bounds := List.mem_filter.mpr ⟨seen,stay⟩
        have valid : Apply.Holds a b := by cases b <;> exact holds _ inPruned
        exact kept_agreement s b seen stay a valid
      · exact dropped_trivial s b stay a
    cases b <;> exact valid
  · rintro ⟨t,a,coherent,holds,body⟩
    refine ⟨t,a,coherent,?_,body⟩
    intro b seen
    have full : b ∈ s.bounds := (List.mem_filter.mp seen).1
    cases b <;> exact holds _ full

/-- Physical names are pinned by every occurrence except a bare producer
on the left of one whole bound. Occurrences in the result type do not pin:
this is about reconstructing one witness of nonemptiness, not returning
the pruned packet or preserving its whole instance family. -/
def producerPinnedBy {n : Nat} : Bound (Fin n) → List Nat
  | .subtype (.param _) q => keys q
  | .accepts (.param _) q => keys q
  | .subtype p q => keys p ++ keys q
  | .accepts p q => keys p ++ keys q

def producerPins (s : Scheme) : List Nat := s.bounds.flatMap producerPinnedBy

def keepProducer {n : Nat} (blocked : List Nat) : Bound (Fin n) → Bool
  | .subtype (.param i) _ | .accepts (.param i) _ => blocked.contains i.val
  | _ => true

def pruneProducer (s : Scheme) : Scheme :=
  ⟨s.parameters,s.bounds.filter (keepProducer (producerPins s)),s.body⟩

def restoreProducer {n : Nat} (blocked : List Nat) (a : Assignment n) : Assignment n :=
  fun p i => if blocked.contains i.val then a p i else .never

private theorem producer_agrees {n : Nat} (s : Scheme) (a : Assignment n)
    (i : Fin n) (mem : i.val ∈ producerPins s) (p : Polarity) :
    restoreProducer (producerPins s) a p i = a p i := by simp [restoreProducer,mem]

private theorem producer_compatible {n : Nat} (blocked : List Nat) (a : Assignment n)
    (good : Intro.Compatible a) : Intro.Compatible (restoreProducer blocked a) := by
  intro i c k q saw
  by_cases pin : i.val ∈ blocked
  · simpa [restoreProducer,pin] using good i c k q (by simpa [restoreProducer,pin] using saw)
  · change q.holdsAt c k (restoreProducer blocked a .demand i)
    simp only [restoreProducer,List.contains_iff_mem,pin,ite_false]
    exact FunctionOrder.neverProbe _ _ _

private theorem producer_present (s : Scheme) (b : Bound (Fin s.parameters)) (seen : b ∈ s.bounds)
    {i : Nat} (ref : i ∈ producerPinnedBy b) : i ∈ producerPins s := List.mem_flatMap.mpr ⟨b,seen,ref⟩

private theorem producer_target_keys (s : Scheme) (b : Bound (Fin s.parameters))
    (seen : b ∈ s.bounds) (a : Assignment s.parameters) :
    match b with
    | .subtype _ q => q.subst (restoreProducer (producerPins s) a) = q.subst a
    | .accepts _ q => q.subst (restoreProducer (producerPins s) a) = q.subst a := by
  cases b with
  | subtype p q =>
    exact subs_agree q _ a (fun i mem => producer_agrees s a i
      (producer_present s _ seen (by cases p <;> first | exact mem | exact List.mem_append_right _ mem)))
  | accepts p q =>
    exact subs_agree q _ a (fun i mem => producer_agrees s a i
      (producer_present s _ seen (by cases p <;> first | exact mem | exact List.mem_append_right _ mem)))

private theorem kept_producer_source (s : Scheme) (b : Bound (Fin s.parameters))
    (seen : b ∈ s.bounds) (kept : keepProducer (producerPins s) b = true) (a : Assignment s.parameters) :
    match b with
    | .subtype p _ | .accepts p _ => p.subst (restoreProducer (producerPins s) a) = p.subst a := by
  cases b with
  | subtype p q =>
    apply subs_agree p _ a
    intro i mem
    apply producer_agrees s a i
    cases p with
    | param k =>
      have same : i.val=k.val := by simpa [keys] using mem
      rw [same]
      simpa [keepProducer] using kept
    | _ => exact producer_present s _ seen (List.mem_append_left _ mem)
  | accepts p q =>
    apply subs_agree p _ a
    intro i mem
    apply producer_agrees s a i
    cases p with
    | param k =>
      have same : i.val=k.val := by simpa [keys] using mem
      rw [same]
      simpa [keepProducer] using kept
    | _ => exact producer_present s _ seen (List.mem_append_left _ mem)

private theorem restored_producer_upper (s : Scheme) (b : Bound (Fin s.parameters))
    (seen : b ∈ s.bounds) (a : Assignment s.parameters)
    (old : ∀ c ∈ (pruneProducer s).bounds, Apply.Holds a c) :
    Apply.Holds (restoreProducer (producerPins s) a) b := by
  by_cases kept : keepProducer (producerPins s) b = true
  · have picked : b ∈ (pruneProducer s).bounds := List.mem_filter.mpr ⟨seen,kept⟩
    have left := kept_producer_source s b seen kept a
    have right := producer_target_keys s b seen a
    have was := old b picked
    cases b <;> simpa only [Apply.Holds,left,right] using was
  · cases b with
    | subtype p q =>
      cases p <;> try { exact False.elim (kept rfl) }
      rename_i i
      have free : i.val ∉ producerPins s := by simpa [keepProducer] using kept
      change Subtype (restoreProducer (producerPins s) a .producer i) _
      simpa [restoreProducer,free] using
        Order.never_is_bottom (q.subst (restoreProducer (producerPins s) a))
    | accepts p q =>
      cases p <;> try { exact False.elim (kept rfl) }
      rename_i i
      have free : i.val ∉ producerPins s := by simpa [keepProducer] using kept
      change Accepts CastTable.empty (restoreProducer (producerPins s) a .producer i) _
      simpa [restoreProducer,free] using
        Order.never_accepts_all_demands CastTable.empty (q.subst (restoreProducer (producerPins s) a))

theorem prune_producer_equisatisfiable (s : Scheme) :
    (∃ t, (pruneProducer s).Instance t) ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨_,a,coherent,held,_⟩
    let fixed := restoreProducer (producerPins s) a
    have all : ∀ c ∈ (pruneProducer s).bounds, Apply.Holds a c := by
      intro b used
      cases b <;> exact held _ used
    refine ⟨s.body.subst fixed,fixed,producer_compatible _ _ coherent,?_,rfl⟩
    intro b used
    have holdsOrig := restored_producer_upper s b used a all
    cases b <;> exact holdsOrig
  · rintro ⟨t,a,good,held,body⟩
    refine ⟨t,a,good,?_,body⟩
    intro b used
    have prior : b ∈ s.bounds := (List.mem_filter.mp used).1
    cases b <;> exact held _ prior

/-- The two opposite fills are deliberately sequential. A physical
slot that also occurs in the opposite position is pinned by each
individual pass; it is never assigned two incompatible views. -/
def pruneEnds (s : Scheme) : Scheme := pruneProducer (prune s)

theorem prune_ends_equisatisfiable (s : Scheme) :
    (∃ t, (pruneEnds s).Instance t) ↔ ∃ t, s.Instance t :=
  (prune_producer_equisatisfiable (prune s)).trans (prune_equisatisfiable s)

private theorem prune_count (s : Scheme) : (prune s).bounds.length ≤ s.bounds.length :=
  List.length_filter_le _ _

private theorem prune_producer_count (s : Scheme) :
    (pruneProducer s).bounds.length ≤ s.bounds.length :=
  List.length_filter_le _ _

private theorem prune_ends_fixed (s : Scheme)
    (equal : (pruneEnds s).bounds.length = s.bounds.length) : pruneEnds s = s := by
  have a := prune_count s
  have b := prune_producer_count (prune s)
  change (pruneProducer (prune s)).bounds.length = s.bounds.length at equal
  have demand_equal : (prune s).bounds.length = s.bounds.length := by omega
  have producer_equal : (pruneProducer (prune s)).bounds.length = (prune s).bounds.length := by omega
  have demand_fixed : prune s = s := by
    cases s with
    | mk p edges body =>
      have keepAll := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp demand_equal)
      change edges.filter (keep (pinned ⟨p,edges,body⟩)) = edges at keepAll
      simp only [prune,keepAll]
  have producer_fixed : pruneProducer (prune s) = prune s := by
    generalize bound : prune s = base at producer_equal ⊢
    cases base with
    | mk p edges body =>
      have keepAll := List.filter_eq_self.mpr (List.length_filter_eq_length_iff.mp producer_equal)
      change edges.filter (keepProducer (producerPins ⟨p,edges,body⟩)) = edges at keepAll
      simp only [pruneProducer,keepAll]
  exact producer_fixed.trans demand_fixed

/-- A productive pass removes at least one written row. The working
packet may become easier to solve, but is never returned to the caller. -/
def squeeze (fuel : Nat) (s : Scheme) : Scheme :=
  match fuel with
  | 0 => s
  | k+1 =>
    let pass := pruneEnds s
    if pass.bounds.length < s.bounds.length then squeeze k pass else s
termination_by structural fuel

theorem squeeze_equisatisfiable (fuel : Nat) (s : Scheme) :
    (∃ t, (squeeze fuel s).Instance t) ↔ ∃ t, s.Instance t := by
  induction fuel generalizing s with
  | zero => exact Iff.rfl
  | succ k ih =>
    by_cases gains : (pruneEnds s).bounds.length < s.bounds.length
    · simpa [squeeze,gains] using (ih (pruneEnds s)).trans (prune_ends_equisatisfiable s)
    · simp [squeeze,gains]

theorem squeeze_fixed (fuel : Nat) (s : Scheme) (room : s.bounds.length ≤ fuel) :
    pruneEnds (squeeze fuel s) = squeeze fuel s := by
  have bound (q : Scheme) : (pruneEnds q).bounds.length ≤ q.bounds.length :=
    Nat.le_trans (prune_producer_count (prune q)) (prune_count q)
  induction fuel generalizing s with
  | zero =>
    change pruneEnds s = s
    have limit := bound s
    exact prune_ends_fixed s (by omega)
  | succ k ih =>
    have limit := bound s
    by_cases gains : (pruneEnds s).bounds.length < s.bounds.length
    · simpa [squeeze,gains] using ih (pruneEnds s) (by omega)
    · simpa [squeeze,gains] using prune_ends_fixed s (by omega)

/-- Keep pruning until no written row was removed. Every recursive call
has strictly fewer bounds than its parent, so no counter reaches runtime. -/
def shrink (s : Scheme) : Scheme :=
  let next := pruneEnds s
  if _smaller : next.bounds.length < s.bounds.length then shrink next else s
termination_by s.bounds.length
decreasing_by exact _smaller

theorem shrink_eq_squeeze (fuel : Nat) (s : Scheme) (room : s.bounds.length ≤ fuel) :
    shrink s = squeeze fuel s := by
  induction fuel generalizing s with
  | zero =>
    have quiet : ¬ (pruneEnds s).bounds.length < s.bounds.length := by omega
    rw [shrink]
    simp [squeeze,quiet]
  | succ k ih =>
    rw [shrink,squeeze]
    by_cases smaller : (pruneEnds s).bounds.length < s.bounds.length
    · rw [dite_eq_left smaller,ite_eq_left smaller]
      exact ih _ (by omega)
    · rw [dite_eq_right smaller,ite_eq_right smaller]

theorem shrink_equisatisfiable (s : Scheme) :
    (∃ t, (shrink s).Instance t) ↔ ∃ t, s.Instance t := by
  rw [shrink_eq_squeeze s.bounds.length s (Nat.le_refl _)]
  exact squeeze_equisatisfiable _ _

theorem shrink_fixed (s : Scheme) : pruneEnds (shrink s) = shrink s := by
  rw [shrink_eq_squeeze s.bounds.length s (Nat.le_refl _)]
  exact squeeze_fixed _ _ (Nat.le_refl _)

/-- A structural lower seed may transmit to whole-source consumers
of its isolated result number. Neither a nested occurrence nor a
demand occurrence of that physical number is permitted. -/
def directSlot {n : Nat} (i : Fin n) : Ty (Fin n) .producer → Bool
  | .param j => j.val == i.val
  | _ => false

private theorem direct_slot_eq {n : Nat} (i : Fin n) (x : Ty (Fin n) .producer)
    (hit : directSlot i x = true) : x = .param i := by
  cases x <;> simp [directSlot] at hit
  case param j => exact congrArg Ty.param (Fin.ext hit)

def offSlot {n : Nat} {p : Polarity} (i : Fin n) (t : Ty (Fin n) p) : Bool :=
  !(keys t).contains i.val

private theorem off_slot_iff {n : Nat} {p : Polarity} (i : Fin n) (t : Ty (Fin n) p) :
    offSlot i t = true ↔ i.val ∉ keys t := by simp [offSlot]

def consumes {n : Nat} (i : Fin n) : Bound (Fin n) → Bool
  | .subtype p q => (directSlot i p || offSlot i p) && offSlot i q
  | .accepts p q => (directSlot i p || offSlot i p) && offSlot i q

def plugSource {n : Nat} (i : Fin n) (source term : Ty (Fin n) .producer) : Ty (Fin n) .producer :=
  if directSlot i term then source else term

def plugBound {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer) : Bound (Fin n) → Bound (Fin n)
  | .subtype p q => .subtype (plugSource i source p) q
  | .accepts p q => .accepts (plugSource i source p) q

private theorem relay_forward_bound {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer)
    (a : Assignment n) (lower : Subtype (source.subst a) (a .producer i))
    (b : Bound (Fin n)) (old : Apply.Holds a b) :
    Apply.Holds a (plugBound i source b) := by
  cases b with
  | subtype p q =>
    by_cases hit : directSlot i p = true
    · have named := direct_slot_eq i p hit
      have kept : Subtype (a .producer i) (q.subst a) := by
        simpa only [Apply.Holds,named,Ty.subst] using old
      simpa [plugBound,plugSource,hit,Apply.Holds] using Order.subtype_trans lower kept
    · simpa [plugBound,plugSource,hit] using old
  | accepts p q =>
    by_cases hit : directSlot i p = true
    · have named := direct_slot_eq i p hit
      have kept : Accepts CastTable.empty (a .producer i) (q.subst a) := by
        simpa only [Apply.Holds,named,Ty.subst] using old
      simpa [plugBound,plugSource,hit,Apply.Holds] using lower CastTable.empty _ kept
    · simpa [plugBound,plugSource,hit] using old

def restoreRelay {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer)
    (a : Assignment n) : Assignment n :=
  fun view j =>
    if j.val = i.val then
      match view with
      | .producer => source.subst a
      | .demand => .never
    else a view j

private theorem relay_compatible {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer)
    (a : Assignment n) (before : Intro.Compatible a) :
    Intro.Compatible (restoreRelay i source a) := by
  intro j c depth obs seen
  by_cases same : j.val = i.val
  · simpa [restoreRelay,same] using FunctionOrder.neverProbe c depth obs
  · simpa [restoreRelay,same] using before j c depth obs (by simpa [restoreRelay,same] using seen)

private theorem relay_unchanged {n : Nat} {p : Polarity} (i : Fin n)
    (source : Ty (Fin n) .producer) (a : Assignment n) (t : Ty (Fin n) p)
    (safe : offSlot i t = true) : t.subst (restoreRelay i source a) = t.subst a := by
  apply subs_agree
  intro j occurs view
  have diff : j.val ≠ i.val := by
    intro same
    exact (off_slot_iff i t).mp safe (same ▸ occurs)
  simp [restoreRelay,diff]

private theorem relay_source_value {n : Nat} (i : Fin n) (source term : Ty (Fin n) .producer)
    (a : Assignment n) (safe : (directSlot i term || offSlot i term) = true) :
    term.subst (restoreRelay i source a) = (plugSource i source term).subst a := by
  by_cases hit : directSlot i term = true
  · have named := direct_slot_eq i term hit
    simp [plugSource,directSlot,named,Ty.subst,restoreRelay]
  · have quiet : offSlot i term = true := by simpa [hit] using safe
    simpa [plugSource,hit] using relay_unchanged i source a term quiet

private theorem relay_back_bound {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer)
    (a : Assignment n) (b : Bound (Fin n)) (safe : consumes i b = true)
    (hold : Apply.Holds a (plugBound i source b)) :
    Apply.Holds (restoreRelay i source a) b := by
  cases b with
  | subtype p q =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    simpa only [Apply.Holds,plugBound,relay_source_value i source p a left,
      relay_unchanged i source a q right] using hold
  | accepts p q =>
    obtain ⟨left,right⟩ := Bool.and_eq_true_iff.mp safe
    simpa only [Apply.Holds,plugBound,relay_source_value i source p a left,
      relay_unchanged i source a q right] using hold

private def rowModels {n : Nat} (rows : List (Bound (Fin n))) : Prop :=
  ∃ a : Assignment n, Intro.Compatible a ∧ ∀ b ∈ rows, Apply.Holds a b

private theorem models_scheme (s : Scheme) :
    rowModels s.bounds ↔ ∃ t, s.Instance t := by
  constructor
  · rintro ⟨a,okay,written⟩
    refine ⟨s.body.subst a,a,okay,?_,rfl⟩
    intro b member
    have h := written b member
    cases b <;> exact h
  · rintro ⟨_,a,okay,written,_⟩
    refine ⟨a,okay,?_⟩
    intro b member
    cases b <;> exact written _ member

private theorem bridge_rows_exact {n : Nat} (i : Fin n) (source : Ty (Fin n) .producer)
    (front rest : List (Bound (Fin n))) (rootFree : offSlot i source = true)
    (others : (front ++ rest).all (consumes i) = true) :
    rowModels ((front ++ rest).map (plugBound i source)) ↔
      rowModels (front ++ (.subtype source (.param i))::rest) := by
  constructor
  · rintro ⟨a,valid,checked⟩
    refine ⟨restoreRelay i source a,relay_compatible i source a valid,?_⟩
    have lift (b : Bound (Fin n)) (present : b ∈ front ++ rest) :
        Apply.Holds (restoreRelay i source a) b :=
      relay_back_bound i source a b (List.all_eq_true.mp others b present)
        (checked _ (List.mem_map_of_mem present))
    intro b came
    rcases List.mem_append.mp came with left | right
    · exact lift b (List.mem_append_left _ left)
    · rcases List.mem_cons.mp right with rfl | tail
      · simp only [Apply.Holds,Ty.subst,relay_unchanged i source a source rootFree,restoreRelay,ite_true]
        exact Order.subtype_refl _
      · exact lift b (List.mem_append_right _ tail)
  · rintro ⟨a,valid,checked⟩
    refine ⟨a,valid,?_⟩
    have lower : Subtype (source.subst a) (a .producer i) :=
      checked _ (List.mem_append_right _ List.mem_cons_self)
    intro b picked
    obtain ⟨x,present,rfl⟩ := List.mem_map.mp picked
    have kept : x ∈ front ++ (.subtype source (.param i))::rest := by
      rcases List.mem_append.mp present with left | right
      · exact List.mem_append_left _ left
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ right)
    exact relay_forward_bound i source a lower x (checked x kept)

def bridgeHere {n : Nat} (b : Bound (Fin n)) (rest : Unit → List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  match b with
  | .subtype source@(.record _) (.param i) =>
    if (keys source).isEmpty then none else
      let others := rest ()
      if offSlot i source && others.all (consumes i) then
        some (others.map (plugBound i source))
      else none
  | _ => none

private theorem bridge_here_exact {n : Nat} (front rest : List (Bound (Fin n)))
    (b : Bound (Fin n)) (out : List (Bound (Fin n)))
    (found : bridgeHere b (fun _ => front ++ rest) = some out) :
    rowModels out ↔ rowModels (front ++ b::rest) := by
  unfold bridgeHere at found
  split at found
  · rename_i fields i
    split at found
    · contradiction
    · dsimp only at found
      split at found
      · rename_i checked
        have ⟨which,others⟩ := Bool.and_eq_true_iff.mp checked
        cases found
        exact bridge_rows_exact i (.record fields) front rest which others
      · contradiction
  · contradiction

/-- Delay materializing the other rows until an open structural seed
has actually been seen. The non-candidate scan is one linear walk. -/
def bridgeRows {n : Nat} (reverseFront : List (Bound (Fin n))) :
    List (Bound (Fin n)) → Option (List (Bound (Fin n)))
  | [] => none
  | b::rest =>
    match bridgeHere b (fun _ => reverseFront.reverse ++ rest) with
    | some out => some out
    | none => bridgeRows (b::reverseFront) rest
termination_by structural pending => pending

private theorem bridge_rows_result {n : Nat} (front rest out : List (Bound (Fin n)))
    (found : bridgeRows front rest = some out) :
    rowModels out ↔ rowModels (front.reverse ++ rest) := by
  induction rest generalizing front with
  | nil => simp [bridgeRows] at found
  | cons b tail ih =>
    cases here : bridgeHere b (fun _ => front.reverse ++ tail) with
    | some resolved =>
      have eq : resolved = out := by simpa [bridgeRows,here] using found
      subst resolved
      exact bridge_here_exact front.reverse tail b _ here
    | none =>
      have ran : bridgeRows (b::front) tail = some out := by simpa [bridgeRows,here] using found
      simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih (b::front) ran

def bridge (s : Scheme) : Option Scheme :=
  (bridgeRows [] s.bounds).map (fun rows => ⟨s.parameters,rows,s.body⟩)

theorem bridge_equisatisfiable (s out : Scheme) (available : bridge s = some out) :
    (∃ t, out.Instance t) ↔ ∃ t, s.Instance t := by
  cases rows : bridgeRows [] s.bounds with
  | none => simp [bridge,rows] at available
  | some bounds =>
    have outShape : (⟨s.parameters,bounds,s.body⟩ : Scheme) = out := by
      simpa [bridge,rows] using available
    subst out
    exact (models_scheme _).symm.trans
      ((by simpa only [List.reverse_nil,List.nil_append] using bridge_rows_result [] s.bounds bounds rows :
        rowModels bounds ↔ rowModels s.bounds).trans (models_scheme s))

#print axioms subs_agree
#print axioms prune_equisatisfiable
#print axioms shrink
#print axioms shrink_equisatisfiable
#print axioms shrink_fixed
#print axioms bridge
#print axioms bridge_equisatisfiable


private def relaySeed {n : Nat} (i : Fin n) : Bound (Fin n) → Option (Ty (Fin n) .producer)
  | .subtype t (.param j) =>
    if i.val == j.val && offSlot i t then some t else none
  | _ => none

private theorem relay_seed_view {n : Nat} (i : Fin n) (b : Bound (Fin n))
    (t : Ty (Fin n) .producer) (seen : relaySeed i b = some t) :
    b = .subtype t (.param i) ∧ offSlot i t = true := by
  cases b with
  | accepts _ _ => contradiction
  | subtype l r =>
    cases r <;> try contradiction
    rename_i j
    by_cases good : (i.val == j.val && offSlot i l) = true
    · have eq : l = t := by simpa [relaySeed,good] using seen
      subst l
      obtain ⟨same,away⟩ := Bool.and_eq_true_iff.mp good
      have jEq : i = j := Fin.ext (beq_iff_eq.mp same)
      subst j
      exact ⟨rfl,away⟩
    · simp [relaySeed,good] at seen

private def seedsUnion {n : Nat} : List (Ty (Fin n) .producer) → Ty (Fin n) .producer
  | [] => .never
  | first::rest => .union first (seedsUnion rest)

private theorem seeds_union_le {n : Nat} (seeds : List (Ty (Fin n) .producer)) (a : Assignment n)
    (ceiling : MonoTy) :
    Subtype ((seedsUnion seeds).subst a) ceiling ↔
      ∀ t ∈ seeds, Subtype (t.subst a) ceiling := by
  induction seeds with
  | nil => exact ⟨by simp,fun _ => Order.never_is_bottom _⟩
  | cons seed rest ih =>
    rw [seedsUnion,Ty.subst,Order.union_is_join,ih]
    constructor
    · rintro ⟨head,tail⟩ t h
      rcases List.mem_cons.mp h with rfl | mo
      · exact head
      · exact tail _ mo
    · intro all
      exact ⟨all _ List.mem_cons_self,fun t h => all t (List.mem_cons_of_mem _ h)⟩

private theorem seed_into_union {n : Nat} (seeds : List (Ty (Fin n) .producer)) (a : Assignment n)
    (t : Ty (Fin n) .producer) (listed : t ∈ seeds) :
    Subtype (t.subst a) ((seedsUnion seeds).subst a) :=
  (seeds_union_le seeds a _).mp (Order.subtype_refl _) t listed

private def gather {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    List (Ty (Fin n) .producer) :=
  rows.filterMap (relaySeed i)

private def consumers {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    List (Bound (Fin n)) :=
  rows.filter (fun b => (relaySeed i b).isNone)

private def eliminateSeeds {n : Nat} (i : Fin n) (rows : List (Bound (Fin n))) :
    Option (List (Bound (Fin n))) :=
  let consumers := consumers i rows
  if consumers.all (consumes i) then
    some (consumers.map (plugBound i (seedsUnion (gather i rows))))
  else none

/-- All distinct or repeated producer seeds for one intermediate slot
contribute to its least union. A poll of the solver never replaces the
source scheme by this working packet. -/
private theorem eliminate_seeds_exact {n : Nat} (i : Fin n) (rows out : List (Bound (Fin n)))
    (h : eliminateSeeds i rows = some out) : rowModels out ↔ rowModels rows := by
  let seeds := gather i rows
  let united := seedsUnion seeds
  dsimp only [eliminateSeeds] at h
  split at h
  · rename_i quiet
    have same : (consumers i rows).map (plugBound i united) = out := Option.some.inj h
    subst out
    constructor
    · rintro ⟨a,compatible,newRows⟩
      refine ⟨restoreRelay i united a,relay_compatible i united a compatible,?_⟩
      intro b old
      cases seedRead : relaySeed i b with
      | none =>
        have selected : b ∈ consumers i rows :=
          List.mem_filter.mpr ⟨old,by simp [seedRead]⟩
        exact relay_back_bound i united a b (List.all_eq_true.mp quiet b selected)
          (newRows _ (List.mem_map_of_mem selected))
      | some seed =>
        obtain ⟨form,away⟩ := relay_seed_view i b seed seedRead
        rw [form]
        have chosen : seed ∈ seeds := List.mem_filterMap.mpr ⟨b,old,seedRead⟩
        simp only [Apply.Holds,Ty.subst,relay_unchanged i united a seed away,restoreRelay,ite_true]
        exact seed_into_union seeds a seed chosen
    · rintro ⟨a,compatible,oldRows⟩
      have lower : Subtype (united.subst a) (a .producer i) := by
        apply (seeds_union_le seeds a _).mpr
        intro seed seen
        obtain ⟨b,authored,row⟩ := List.mem_filterMap.mp seen
        have formed := (relay_seed_view i b seed row).1
        have old := oldRows b authored
        simpa only [formed,Apply.Holds,Ty.subst] using old
      refine ⟨a,compatible,?_⟩
      intro b readback
      obtain ⟨old,member,rfl⟩ := List.mem_map.mp readback
      exact relay_forward_bound i united a lower old (oldRows old (List.mem_filter.mp member).1)
  · contradiction

private def arrowSeedSlot {n : Nat} : Bound (Fin n) → Option (Fin n)
  | .subtype (.arrow _ _) (.param i) => some i
  | _ => none

private def arrowScan {n : Nat} (rows : List (Bound (Fin n))) :
    List (Bound (Fin n)) → Option (List (Bound (Fin n)))
  | [] => none
  | b::rest =>
    match (arrowSeedSlot b).bind (fun i => eliminateSeeds i rows) with
    | some out => some out
    | none => arrowScan rows rest

private theorem arrow_scan_exact {n : Nat} (rows scan out : List (Bound (Fin n)))
    (available : arrowScan rows scan = some out) : rowModels out ↔ rowModels rows := by
  induction scan with
  | nil => simp [arrowScan] at available
  | cons b tail ih =>
    cases tried : (arrowSeedSlot b).bind (fun i => eliminateSeeds i rows) with
    | none => exact ih (by simpa [arrowScan,tried] using available)
    | some reduced =>
      have same : reduced = out := by simpa [arrowScan,tried] using available
      subst out
      cases slot : arrowSeedSlot b with
      | none => simp [slot] at tried
      | some i => exact eliminate_seeds_exact i rows reduced (by simpa [slot] using tried)

def arrowBridge (s : Scheme) : Option Scheme :=
  (arrowScan s.bounds s.bounds).map (fun rows => ⟨s.parameters,rows,s.body⟩)

theorem arrow_bridge_equisatisfiable (s out : Scheme) (available : arrowBridge s = some out) :
    (∃ t, out.Instance t) ↔ ∃ t, s.Instance t := by
  cases built : arrowScan s.bounds s.bounds with
  | none => simp [arrowBridge,built] at available
  | some rows =>
    have same : (⟨s.parameters,rows,s.body⟩ : Scheme) = out := by
      simpa [arrowBridge,built] using available
    subst out
    exact (models_scheme _).symm.trans ((arrow_scan_exact _ _ _ built).trans (models_scheme _))


end Yulang.Goal.GraphFreeDemand
