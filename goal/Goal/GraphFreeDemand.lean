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

def shrink (s : Scheme) : Scheme := squeeze s.bounds.length s

theorem shrink_equisatisfiable (s : Scheme) :
    (∃ t, (shrink s).Instance t) ↔ ∃ t, s.Instance t :=
  squeeze_equisatisfiable _ _

theorem shrink_fixed (s : Scheme) : pruneEnds (shrink s) = shrink s :=
  squeeze_fixed _ _ (Nat.le_refl _)

#print axioms subs_agree
#print axioms prune_equisatisfiable
#print axioms shrink
#print axioms shrink_equisatisfiable
#print axioms shrink_fixed

end Yulang.Goal.GraphFreeDemand
