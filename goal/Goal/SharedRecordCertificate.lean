import Goal.SharedDemandCertificate

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.SharedRecordCertificate

open SharedGroundModel SharedCertificate

/-- Both domains are interpreted without casts by the frozen arrow rule.
Recognize a universal argument or a shared equal domain without expansion. -/
def domainCheck {n : Nat} (t : Table n) (actual wanted : Ty (Fin n) .demand) : Bool :=
  decide (SharedAlias.root t actual = .any) ||
    decide (SharedAlias.root t actual = SharedAlias.root t wanted)

theorem domain_sound {n : Nat} (t : Table n) (actual wanted : Ty (Fin n) .demand)
    (checked : domainCheck t actual wanted = true) :
    ∀ (k : Nat) (q : Probe), q.holdsAt CastTable.empty k (actual.subst (expand t)) →
      q.holdsAt CastTable.empty k (wanted.subst (expand t)) := by
  rcases Bool.or_eq_true_iff.mp checked with universal | same
  · have any := congrArg (fun d : Ty (Fin n) .demand => d.subst (expand t))
      (of_decide_eq_true universal)
    rw [SharedAlias.root_expands] at any
    rw [any]
    intro k q seen
    cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction
  · have eq := congrArg (fun d : Ty (Fin n) .demand => d.subst (expand t))
      (of_decide_eq_true same)
    rw [SharedAlias.root_expands,SharedAlias.root_expands] at eq
    rw [eq]
    exact fun _ _ obs => obs

def compare {n : Nat} (t : Table n) : Nat → Ty (Fin n) .producer → Ty (Fin n) .producer → Bool
  | 0,_,_ => false
  | fuel+1,source,target =>
    let left := readRoot t source
    let right := readRoot t target
    if left=right then true
    else
      match left,right with
      | .never,_ => true
      | _,.any => true
      | .arrow input output,.arrow wanted result =>
        domainCheck t input wanted && compare t fuel output result
      | .record here,.record there =>
        (fieldLabels there).eraseDups.all fun label =>
          match readField there label with
          | none => true
          | some ask =>
            match readField here label with
            | none => false
            | some offer => compare t fuel offer ask
      | _,_ => false

/-- Both checks of a repeated label inspect the same first-visible
field. Listing each label once avoids repeated descent, but is exactly
the conjunction over all written field labels. -/
theorem all_distinct_labels_eq (labels : List Nat) (check : Nat → Bool) :
    labels.eraseDups.all check = labels.all check := by
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true]

theorem compare_sound {n : Nat} (t : Table n) (fuel : Nat)
    (source target : Ty (Fin n) .producer) (yes : compare t fuel source target = true) :
    Subtype (source.subst (expand t)) (target.subst (expand t)) := by
  induction fuel generalizing source target with
  | zero => contradiction
  | succ fuel ih =>
    rw [← readRoot_expands t source,← readRoot_expands t target]
    unfold compare at yes
    dsimp only at yes
    split at yes
    · rename_i eq
      rw [eq]
      exact Order.subtype_refl _
    · split at yes
      · rename_i left eq
        rw [eq]
        exact Order.never_is_bottom _
      · rename_i eq _
        rw [eq]
        intro casts need accepted k q seen
        have held := accepted k q seen
        cases k <;> cases q <;> simp_all [Ty.subst,Probe.holdsAt,Probe.step]
        all_goals exact CastExtension.triv _ _ _
      · rename_i input output wanted result sameL sameR
        rw [sameL,sameR]
        obtain ⟨safe,below⟩ := Bool.and_eq_true_iff.mp yes
        have inc := domain_sound t input wanted safe
        exact Order.subtype_trans (FunctionOrder.arrow_domain _ inc)
          (FunctionOrder.arrow_result (ih output result below) _)
      · rename_i left right sameL sameR
        rw [sameL,sameR]
        apply RecordOrder.covariant
        intro l field seen
        rw [read_walks_with_subst] at seen
        cases raw : readField right l with
        | none => simp [raw] at seen
        | some need =>
          simp [raw] at seen
          subst field
          have correct := List.all_eq_true.mp yes l (List.mem_eraseDups.mpr (read_label right l need raw))
          cases picked : readField left l with
          | none => simp [raw,picked] at correct
          | some got =>
            exact ⟨got.subst (expand t),by simp [read_walks_with_subst,picked],
              ih got need (by simpa [raw,picked] using correct)⟩
      · contradiction

def checkBound {n : Nat} (t : Table n) (fuel : Nat) : Bound (Fin n) → Bool
  | .subtype p q => compare t fuel p q
  | .accepts p d => SharedDemandCertificate.accepts t p d

def coherentSlot {n : Nat} (t : Table n) (i : Fin n) : Bool :=
  decide (definition t .demand i = .never) ||
    decide (definition t .producer i = .any)

theorem coherent_slot_sound {n : Nat} (t : Table n) (i : Fin n)
    (yes : coherentSlot t i = true) :
    ∀ (c : CastTable) (k : Nat) (q : Probe), q.holdsAt c k (expand t .producer i) → q.holdsAt c k (expand t .demand i) := by
  rcases Bool.or_eq_true_iff.mp yes with bottom | onlyTrivial
  · have code : definition t .demand i = .never := of_decide_eq_true bottom
    have eq := definition_expands t .demand i
    rw [code] at eq
    rw [← eq]
    exact fun c k q _ => FunctionOrder.neverProbe c k q
  · have code : definition t .producer i = .any := of_decide_eq_true onlyTrivial
    have eq := definition_expands t .producer i
    rw [code] at eq
    rw [← eq]
    intro c k q held
    cases k <;> cases q <;> first | exact CastExtension.triv _ _ _ | contradiction

def certifyWidth (s : Scheme) (table : Table s.parameters) (fuel : Nat) : Bool :=
  (List.finRange s.parameters).all (coherentSlot table) &&
    s.bounds.all (checkBound table fuel)

theorem width_certificate_sound (s : Scheme) (table : Table s.parameters) (fuel : Nat)
    (verified : certifyWidth s table fuel = true) : TypeRelabel.Model s (expand table) := by
  obtain ⟨compatible,bounds⟩ := Bool.and_eq_true_iff.mp verified
  refine ⟨?_,?_⟩
  · intro i
    exact coherent_slot_sound table i (List.all_eq_true.mp compatible i (by simp))
  · intro b member
    have picked := List.all_eq_true.mp bounds b member
    cases b with
    | subtype p q => exact compare_sound table fuel p q picked
    | accepts p d => exact (SharedDemandCertificate.accepts_iff table p d).mp picked

mutual
  def syntaxDepth {α : Type} (cost : Polarity → α → Nat) {p : Polarity} :
      Ty α p → Nat
    | .param i => cost p i
    | .nominal _ => 0
    | .arrow _ z => 1 + syntaxDepth cost z
    | .union _ _ | .inter _ _ => 0
    | .record r => 1 + fieldsDepth cost r
    | _ => 0
  termination_by structural t => t

  def fieldsDepth {α : Type} (cost : Polarity → α → Nat) {p : Polarity} :
      RecordTy α p → Nat
    | .nil => 0
    | .cons _ payload tail => max (syntaxDepth cost payload) (fieldsDepth cost tail)
  termination_by structural r => r
end

def closedDepth {p : Polarity} (t : Ty Empty p) : Nat := syntaxDepth (fun _ i => i.elim) t
theorem syntax_depth_after_subst {α : Type} (a : (p : Polarity) → α → Ty Empty p)
    {p : Polarity} (t : Ty α p) :
    closedDepth (t.subst a) = syntaxDepth (fun p i => closedDepth (a p i)) t := by
  apply Ty.rec
    (motive_1 := fun _ t => closedDepth (t.subst a) = syntaxDepth (fun p i => closedDepth (a p i)) t)
    (motive_2 := fun _ r => fieldsDepth (fun _ i => i.elim) (r.subst a) = fieldsDepth (fun p i => closedDepth (a p i)) r)
    (t := t)
  all_goals intros <;> simp_all [closedDepth,syntaxDepth,fieldsDepth,Ty.subst,RecordTy.subst]

private def depthAt (cache : Array (Nat × Nat)) (p : Polarity) (i : Nat) : Nat :=
  let pair := cache.getD i (0,0)
  match p with
  | .producer => pair.1
  | .demand => pair.2

/-- Store each comparison depth once, not the expanded expression. References
inside each entry read the numerical summaries of its older entries. -/
def compileDepths {n : Nat} : Table n → Array (Nat × Nat)
  | .empty => #[]
  | .extend prior entry =>
    let older := compileDepths prior
    let cost := fun p (i : Fin _) => depthAt older p i.val
    older.push (syntaxDepth cost (entry .producer),syntaxDepth cost (entry .demand))
termination_by structural t => t

theorem compileDepths_length {n : Nat} (t : Table n) : (compileDepths t).size = n := by
  induction t with
  | empty => rfl
  | extend t k ih => simp [compileDepths,ih]

theorem compiled_depth_lookup_exact {n : Nat} (t : Table n) (p : Polarity) (i : Fin n) :
    depthAt (compileDepths t) p i.val = closedDepth (expand t p i) := by
  induction t generalizing p with
  | empty => exact i.elim0
  | @extend n old defn ih =>
    refine Fin.lastCases ?_ (fun j => ?_) i
    · rw [latest_value,syntax_depth_after_subst]
      have equal : (fun pol (j : Fin n) => closedDepth (expand old pol j)) =
          (fun pol (j : Fin n) => depthAt (compileDepths old) pol j.val) :=
        funext (fun pol => funext (fun j => (ih pol j).symm))
      rw [equal]
      let ca := compileDepths old
      let f := fun pol (j : Fin n) => depthAt ca pol j.val
      let values := (syntaxDepth f (defn .producer),syntaxDepth f (defn .demand))
      have found : (ca.push values)[n]? = some values := by
        have len : ca.size = n := compileDepths_length old
        rw [← len,Array.getElem?_push_size]
      change depthAt (ca.push values) p n = syntaxDepth f (defn p)
      cases p <;> simp only [depthAt,Array.getD_eq_getD_getElem?,found,Option.getD_some,values]
    · rw [previous_value,← ih]
      have before : j.val ≠ (compileDepths old).size := by
        rw [compileDepths_length]; exact Nat.ne_of_lt j.isLt
      simp [compileDepths,depthAt,Array.getD_eq_getD_getElem?,Array.getElem?_push,before]

def compiledTargetDepth {n : Nat} (t : Table n) (y : Ty (Fin n) .producer) : Nat :=
  let cost := compileDepths t
  syntaxDepth (fun p i => depthAt cost p i.val) y

theorem target_depth_exact {n : Nat} (t : Table n) (y : Ty (Fin n) .producer) :
    compiledTargetDepth t y = closedDepth (y.subst (expand t)) := by
  rw [syntax_depth_after_subst]
  change syntaxDepth (fun p i => depthAt (compileDepths t) p i.val) y = _
  congr 1
  funext p i
  exact compiled_depth_lookup_exact t p i


private theorem fieldAt_depth {p : Polarity} (fields : RecordTy Empty p) (label : Nat)
    (type : Ty Empty p) (found : CastExtension.fieldAt fields label = some type) :
    closedDepth type ≤ fieldsDepth (fun _ i => i.elim) fields := by
  revert label type
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun _ f =>
      ∀ label type, CastExtension.fieldAt f label = some type →
        closedDepth type ≤ fieldsDepth (fun _ i => i.elim) f)
    (t := fields)
  all_goals try (intros; exact True.intro)
  case nil => intro mode label type found; simp [CastExtension.fieldAt] at found
  case cons =>
    intro mode key value tail _ ih label type found
    by_cases same : key = label
    · simp [CastExtension.fieldAt,same] at found
      subst type
      exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih label type (by simpa [CastExtension.fieldAt,same] using found))
        (Nat.le_max_right _ _)


/-- The compressed comparison can descend only through positive output
and first-visible target fields. Their maximum depth suffices as a
mathematical measure, not as a proposal to expand the table at runtime. -/
theorem compare_depth_stable {n : Nat} (table : Table n) (a b : Nat)
    (x y : Ty (Fin n) .producer)
    (left : closedDepth (y.subst (expand table)) < a)
    (right : closedDepth (y.subst (expand table)) < b) :
    compare table a x y = compare table b x y := by
  induction a generalizing b x y with
  | zero => exact False.elim (Nat.not_lt_zero _ left)
  | succ a ih =>
    cases b with
    | zero => exact False.elim (Nat.not_lt_zero _ right)
    | succ b =>
      by_cases eq : readRoot table x = readRoot table y
      · simp only [compare,eq,ite_true]
      · simp only [compare,eq,ite_false]
        split
        · rfl
        · rfl
        · rename_i input output wanted result l r
          have less : closedDepth (result.subst (expand table)) <
              closedDepth (y.subst (expand table)) := by
            rw [← readRoot_expands table y,r]
            simp only [closedDepth,Ty.subst,syntaxDepth]
            omega
          exact congrArg (fun z => domainCheck table input wanted && z) (ih b output result (by omega) (by omega))
        · rename_i here there l r
          apply List.all_congr rfl
          intro label
          cases ask : readField there label with
          | none => rfl
          | some needed =>
            cases offer : readField here label with
            | none => rfl
            | some given =>
              have located :
                  CastExtension.fieldAt (there.subst (expand table)) label =
                    some (needed.subst (expand table)) := by
                rw [read_walks_with_subst,ask]
                rfl
              have less : closedDepth (needed.subst (expand table)) <
                  closedDepth (y.subst (expand table)) := by
                rw [← readRoot_expands table y,r]
                simp only [closedDepth,Ty.subst,syntaxDepth]
                have lower := fieldAt_depth _ _ _ located
                unfold closedDepth at lower
                omega
              exact ih _ _ _ (by omega) (by omega)
        · rfl


/-- Compact height bound for precisely the recursive branches of existing compare. -/
def compareByDepth {n : Nat} (t : Table n) (x y : Ty (Fin n) .producer) : Bool :=
  compare t (compiledTargetDepth t y + 1) x y

theorem compare_depth_matches_saturated {n : Nat} (t : Table n)
    (x y : Ty (Fin n) .producer) (budget : Nat)
    (enough : closedDepth (y.subst (expand t)) < budget) :
    compareByDepth t x y = compare t budget x y := by
  apply compare_depth_stable t
  · rw [target_depth_exact]; omega
  · exact enough

theorem compare_depth_sound {n : Nat} (t : Table n)
    (x y : Ty (Fin n) .producer)
    (h : compareByDepth t x y = true) :
    Subtype (x.subst (expand t)) (y.subst (expand t)) :=
  compare_sound _ _ _ _ h

/-- More fuel never destroys a previously certified comparison. -/
theorem compare_acceptance_mono {n : Nat} (t : Table n)
    (a b : Nat) (x y : Ty (Fin n) .producer) (le : a ≤ b)
    (checked : compare t a x y = true) : compare t b x y = true := by
  induction a generalizing b x y with
  | zero => contradiction
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      have sub : a ≤ b := by omega
      by_cases eq : readRoot t x = readRoot t y
      · simp [compare,eq]
      · simp only [compare,eq,ite_false] at checked ⊢
        split
        · rfl
        · rfl
        · rename_i input output wanted result l r
          rw [l,r] at checked
          obtain ⟨d,c⟩ := Bool.and_eq_true_iff.mp checked
          exact Bool.and_eq_true_iff.mpr ⟨d,ih _ _ _ sub c⟩
        · rename_i here there l r
          rw [l,r] at checked
          apply List.all_eq_true.mpr
          intro label used
          have old := List.all_eq_true.mp checked label used
          cases ask : readField there label with
          | none => rfl
          | some need =>
            cases offer : readField here label with
            | none => simp [ask,offer] at old
            | some got =>
              simp only [ask,offer] at old ⊢
              exact ih _ _ _ sub old
        · split at checked <;> simp_all <;> grind

private theorem lift_never_iff {n : Nat} (x : Ty (Fin n) .demand) :
    lift x = .never ↔ x = .never := by
  cases x <;> simp [lift,Ty.subst]

private theorem lift_any_iff {n : Nat} (x : Ty (Fin n) .producer) :
    lift x = .any ↔ x = .any := by
  cases x <;> simp [lift,Ty.subst]

private theorem earlier_tag {n : Nat} (t : Table n) (v : (p : Polarity) → Ty (Fin n) p)
    (i : Fin n) : coherentSlot (.extend t v) i.castSucc = coherentSlot t i := by
  simp [coherentSlot,previous_definition,lift_never_iff,lift_any_iff]

private theorem last_tag {n : Nat} (t : Table n) (v : (p : Polarity) → Ty (Fin n) p) :
    coherentSlot (.extend t v) (Fin.last n) =
      (decide (v .demand = .never) || decide (v .producer = .any)) := by
  simp [coherentSlot,latest_definition,lift_never_iff,lift_any_iff]

/-- Test each stored definition once. The coherence test only compares
the two tags; lifting older definitions through the table cannot
change either tag. No entry lookup or expansion is needed here. -/
def coherentScan {n : Nat} : Table n → Bool
  | .empty => true
  | .extend t v => coherentScan t && (decide (v .demand = .never) || decide (v .producer = .any))

theorem coherent_scan_exact {n : Nat} (t : Table n) :
    coherentScan t = (List.finRange n).all (coherentSlot t) := by
  induction t with
  | empty => rfl
  | extend t v ih =>
    rw [coherentScan,ih,List.finRange_succ_last,List.all_append,List.all_map]
    simp [Function.comp_def,earlier_tag,last_tag]

/-- Cache the depth of every table slot once and use the exact sufficient
target-depth fuel for each existing subtype branch independently. -/
def certifyWidthDepth (s : Scheme) (t : Table s.parameters) : Bool :=
  let cache := compileDepths t
  coherentScan t &&
    s.bounds.all fun
    | .subtype x y =>
      compare t (syntaxDepth (fun p i => depthAt cache p i.val) y + 1) x y
    | .accepts p d => SharedDemandCertificate.accepts t p d

/-- Literal equality to the previous width/depth certificate, for every
table and packet. Comparisons and the proposition certified are unchanged. -/
theorem width_depth_scan_exact (s : Scheme) (t : Table s.parameters) :
    certifyWidthDepth s t =
      (let cache := compileDepths t
       (List.finRange s.parameters).all (coherentSlot t) &&
         s.bounds.all fun
         | .subtype x y =>
           compare t (syntaxDepth (fun p i => depthAt cache p i.val) y + 1) x y
         | .accepts p d => SharedDemandCertificate.accepts t p d) := by
  simp only [certifyWidthDepth,coherent_scan_exact]

theorem width_depth_certificate_sound (s : Scheme) (t : Table s.parameters)
    (h : certifyWidthDepth s t = true) : TypeRelabel.Model s (expand t) := by
  obtain ⟨compatible,bounds⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨?_,?_⟩
  · intro i
    rw [coherent_scan_exact] at compatible
    exact coherent_slot_sound t i (List.all_eq_true.mp compatible i (by simp))
  · intro b member
    have found := List.all_eq_true.mp bounds b member
    cases b with
    | subtype x y => exact compare_depth_sound t x y found
    | accepts x d => exact (SharedDemandCertificate.accepts_iff t x d).mp found

theorem width_depth_preserves_acceptance (s : Scheme) (t : Table s.parameters)
    (fuel : Nat) (h : certifyWidth s t fuel = true) :
    certifyWidthDepth s t = true := by
  obtain ⟨compatible,bounds⟩ := Bool.and_eq_true_iff.mp h
  refine Bool.and_eq_true_iff.mpr ⟨(coherent_scan_exact t).trans compatible,List.all_eq_true.mpr ?_⟩
  intro b use
  have old := List.all_eq_true.mp bounds b use
  cases b with
  | accepts x d => exact old
  | subtype x y =>
    change compareByDepth t x y = true
    change compare t fuel x y = true at old
    by_cases enough : closedDepth (y.subst (expand t)) < fuel
    · rwa [compare_depth_matches_saturated _ _ _ _ enough]
    · apply compare_acceptance_mono t fuel _ x y _ old
      rw [target_depth_exact]
      omega


/-- One common fuel yields the same certificate whenever it is large
enough for the comparison depth of every authored subtype target. -/
theorem width_depth_eq_adequate (s : Scheme) (t : Table s.parameters) (fuel : Nat)
    (enough : ∀ b ∈ s.bounds, match b with
      | .subtype _ y => closedDepth (y.subst (expand t)) < fuel
      | .accepts _ _ => True) :
    certifyWidthDepth s t = certifyWidth s t fuel := by
  apply Bool.eq_iff_iff.mpr
  unfold certifyWidthDepth certifyWidth
  dsimp only
  simp only [coherent_scan_exact, Bool.and_eq_true, List.all_eq_true]
  constructor
  · rintro ⟨coherent,chosen⟩
    refine ⟨coherent, ?_⟩
    intro b used
    have localHit := chosen b used
    cases b with
    | subtype x y =>
      change compareByDepth t x y = true at localHit
      rw [compare_depth_matches_saturated _ _ _ _ (enough (.subtype x y) used)] at localHit
      exact localHit
    | accepts x d => exact localHit
  · rintro ⟨coherent,chosen⟩
    refine ⟨coherent, ?_⟩
    intro b used
    have localHit := chosen b used
    cases b with
    | subtype x y =>
      change compareByDepth t x y = true
      rw [compare_depth_matches_saturated _ _ _ _ (enough (.subtype x y) used)]
      exact localHit
    | accepts x d => exact localHit

def widthExample (n : Nat) : Scheme :=
  let last : Fin (n+2) := Fin.last (n+1)
  let prior : Fin (n+2) := (Fin.last n).castSucc
  ⟨n+2,.subtype (.param last) (.record (.cons 0 (.param prior) .nil)) ::
    DuplicationBudget.binaryBounds (n+1),.param last⟩

#guard !certify (widthExample 2) (towerTable 3)
#guard certifyWidth (widthExample 2) (towerTable 3) 2
#guard certifyWidth (widthExample 71) (towerTable 72) 2

#print axioms compare_sound
#print axioms width_certificate_sound
end Yulang.Goal.SharedRecordCertificate
