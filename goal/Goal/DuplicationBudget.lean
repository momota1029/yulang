import Goal.GroundCheck
import Goal.RecordOrder
import Goal.Lexical

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal.DuplicationBudget

open GroundCheck CastExtension

def mark : List Bool → Demand → Demand
  | [],d => d
  | bit::rest,d => .record (.cons (if bit then 1 else 0) (mark rest d) .nil)

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false::·)++(words n).map (true::·)

theorem length_words (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [words,List.length_append,List.length_map,List.length_map,ih,Nat.pow_succ]; omega

def good (p : MonoTy) (w : List Bool) : Bool :=
  accepts p (mark w .any) && !(accepts p (mark w .int))

def score (p : MonoTy) (n : Nat) : Nat := (words n).countP (good p)

private theorem count_split {α : Type} (xs : List α) (p q r : α → Bool)
    (add : ∀ x, p x = true → q x = true ∨ r x = true) :
    xs.countP p ≤ xs.countP q+xs.countP r := by
  induction xs with
  | nil => simp
  | cons x tail ih =>
    cases h : p x <;> cases j : q x <;> cases l : r x <;>
      simp [h,j,l] at ⊢
    all_goals try omega
    have cannot := add x h
    simp [j,l] at cannot

private theorem good_union (a b : MonoTy) (w : List Bool) :
    good (.union a b) w = true → good a w = true ∨ good b w = true := by
  simp only [good,Bool.and_eq_true,Bool.not_eq_true',accepts_iff]
  intro both
  have y := (Order.accepts_union_iff _ _ _ _).mp both.1
  classical
  by_cases fails : Accepts CastTable.empty a (mark w .int)
  · exact Or.inr ⟨y.2,by
      apply Bool.eq_false_iff.mpr
      intro h
      exact Bool.noConfusion (both.2.symm.trans
        ((accepts_iff _ _).mpr ((Order.accepts_union_iff _ _ _ _).mpr ⟨fails,(accepts_iff _ _).mp h⟩)))⟩
  · exact Or.inl ⟨y.1,Bool.eq_false_iff.mpr (fun h => fails ((accepts_iff _ _).mp h))⟩

private theorem record_checks (fs : RecordTy Empty .producer) (l : Nat) (d : Demand) :
    Accepts CastTable.empty (.record fs) (.record (.cons l d .nil)) ↔
      ∃ v, fieldAt fs l = some v ∧ Accepts CastTable.empty v d := by
  constructor
  · intro a
    have root := a 0 (.field l .trivial) ((holds_field _ _ _ _ _).mpr
      ⟨d,by simp [fieldAt],triv _ _ _⟩)
    obtain ⟨v,found,_⟩ := (holds_field _ _ _ _ _).mp root
    refine ⟨v,found,?_⟩
    intro depth q what
    have inspected := a depth (.field l q) ((holds_field _ _ _ _ _).mpr ⟨d,by simp [fieldAt],what⟩)
    obtain ⟨actual,read,proof⟩ := (holds_field _ _ _ _ _).mp inspected
    rw [found] at read
    cases read
    exact proof
  · rintro ⟨v,read,fits⟩ k q h
    cases q <;> try (cases k <;> exact h)
    case field key what =>
      rw [holds_field] at h ⊢
      by_cases same : l=key
      · subst key
        refine ⟨v,read,fits k what ?_⟩
        simpa [fieldAt] using h
      · simp [fieldAt,same] at h

private theorem field_bool (fs : RecordTy Empty .producer) (label : Nat) (d : Demand) :
    accepts (.record fs) (.record (.cons label d .nil)) =
      (fieldAt fs label).any (fun v => accepts v d) := by
  apply Bool.eq_iff_iff.mpr
  rw [accepts_iff,record_checks]
  cases found : fieldAt fs label with
  | none => simp
  | some v => simp [accepts_iff]

private theorem for_field (fs : RecordTy Empty .producer) (bit : Bool) (w : List Bool) :
    good (.record fs) (bit::w) = (fieldAt fs (if bit then 1 else 0)).any (fun v => good v w) := by
  simp only [good,mark,field_bool]
  cases fieldAt fs (if bit then 1 else 0) <;> rfl

private theorem empty_shape (n : Nat) (p : MonoTy)
    (neverField : ∀ l payload, ¬ (Probe.field l payload).holdsAt CastTable.empty 0 p) :
    score p (n+1) = 0 := by
  have no (bit : Bool) (w : List Bool) : good p (bit::w) = false := by
    apply Bool.eq_false_iff.mpr
    intro accepted
    have yes := (accepts_iff _ _).mp (Bool.and_eq_true_iff.mp accepted).1
    let l := if bit then 1 else 0
    exact neverField l .trivial (yes 0 (.field l .trivial)
      ((holds_field _ _ _ _ _).mpr ⟨mark w .any,by simp [fieldAt,l],triv _ _ _⟩))
  simp [score,words,List.countP_append,List.countP_map,Function.comp_def,no]

private def cost (fs : RecordTy Empty .producer) (l : Nat) : Nat :=
  ((fieldAt fs l).map nodeCount).getD 0

private theorem cost_le (fs : RecordTy Empty .producer) (l : Nat) : cost fs l ≤ fieldCount fs := by
  cases found : fieldAt fs l with
  | none => simp [cost,found]
  | some t =>
    have child := fieldNodeCount _ _ _ found
    simp [cost,found]
    omega

private theorem distinct_cost (fs : RecordTy Empty .producer) (l r : Nat) (distinct : l≠r) :
    cost fs l+cost fs r ≤ fieldCount fs := by
  apply RecordTy.rec (motive_1 := fun _ _ => True)
    (motive_2 := fun p fs => match p with
      | .producer => cost fs l+cost fs r ≤ fieldCount fs
      | .demand => True) (t := fs)
  all_goals try (intros; exact True.intro)
  case nil => intro p; cases p <;> first | exact True.intro | simp [cost,fieldAt,fieldCount]
  case cons =>
    intro p label v tail _ ih
    cases p with
    | demand => exact True.intro
    | producer =>
      by_cases left : label=l
      · subst label
        have limit := cost_le tail r
        simp [cost,fieldAt,distinct,fieldCount]
        unfold cost at limit
        omega
      · by_cases right : label=r
        · subst label
          have limit := cost_le tail l
          simp [cost,fieldAt,Ne.symm distinct,fieldCount]
          unfold cost at limit
          omega
        · change cost tail l+cost tail r ≤ fieldCount tail at ih
          simp [cost,fieldAt,left,right,fieldCount]
          unfold cost at ih
          omega

/-- A finite type can provide at most one linearly charged, genuinely
non-bottom observation per leaf of the requested binary test. Union
branches may split the witnessing paths; charging their sums is sound. -/
theorem score_le_nodes (p : MonoTy) (n : Nat) : score p n ≤ nodeCount p := by
  have go (m : Nat) : ∀ p : MonoTy, nodeCount p = m → ∀ n, score p n ≤ nodeCount p :=
    Nat.strongRecOn m (fun current ih p size n => by
      cases n with
      | zero =>
        have basic : 1 ≤ nodeCount p := by cases p <;> simp [nodeCount] <;> omega
        simp only [score,words,List.countP_cons,List.countP_nil]
        split <;> omega
      | succ n =>
        cases p with
        | param e => exact nomatch e
        | union a b =>
          have counts := count_split (words (n+1)) (good (.union a b)) (good a) (good b)
            (fun w => good_union a b w)
          change score (.union a b) (n+1) ≤ score a (n+1)+score b (n+1) at counts
          simp only [nodeCount] at size ⊢
          have l := ih (nodeCount a) (by omega) a rfl (n+1)
          have r := ih (nodeCount b) (by omega) b rfl (n+1)
          exact Nat.le_trans counts (by omega)
        | never =>
          have no (w : List Bool) : good (.never : MonoTy) w = false := by
            have y := (accepts_iff (.never : MonoTy) (mark w .int)).mpr (Order.never_accepts_all_demands _ _)
            simp [good,y]
          have noneGood : good (.never : MonoTy) = (fun _ => false) := funext no
          simp [score,noneGood]
        | record ps =>
          have one (bit : Bool) :
              (words n).countP (fun w => good (.record ps) (bit::w))
                ≤ cost ps (if bit then 1 else 0) := by
            let label := if bit then 1 else 0
            cases viewed : fieldAt ps label with
            | none =>
              have no (w : List Bool) : good (.record ps) (bit::w) = false := by
                simp [for_field,viewed,label]
              simp [cost,no,viewed,label]
            | some t =>
              have yes (w : List Bool) : good (.record ps) (bit::w) = good t w := by
                simp [for_field,viewed,label]
              have subSize := fieldNodeCount ps label t viewed
              have smaller : nodeCount t < current := by
                simp [nodeCount] at size; omega
              have lower := ih (nodeCount t) smaller t rfl n
              simpa [yes,score,cost,viewed,label] using lower
          have left := one false
          have right := one true
          have sum := distinct_cost ps 0 1 (by decide)
          simp only [score,words,List.countP_append,List.countP_map,Function.comp_def,nodeCount]
          change (words n).countP (fun w => good (.record ps) (false::w)) ≤ cost ps 0 at left
          change (words n).countP (fun w => good (.record ps) (true::w)) ≤ cost ps 1 at right
          omega
        | _ =>
          apply Nat.le_trans _ (Nat.zero_le _)
          apply Nat.le_of_eq
          apply empty_shape
          intro l payload
          simp [Probe.holdsAt,Probe.step])
  exact go (nodeCount p) p rfl n

def branch {α : Type} {p : Polarity} (v : Ty α p) : Ty α p :=
  .record (.cons 0 v (.cons 1 v .nil))

def tree : Nat → MonoTy
  | 0 => .unit
  | n+1 => branch (tree n)

theorem tree_size (n : Nat) : nodeCount (tree n)+4 = 5*2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [tree,branch,nodeCount,fieldCount,Nat.pow_succ]; omega

private theorem words_shape (n : Nat) (w : List Bool) (seen : w ∈ words n) : w.length = n := by
  induction n generalizing w with
  | zero =>
    have empty : w = [] := List.mem_singleton.mp seen
    simp [empty]
  | succ n ih =>
    rcases List.mem_append.mp seen with left | right
    · obtain ⟨rest,mem,rfl⟩ := List.mem_map.mp left
      simp [ih rest mem]
    · obtain ⟨rest,mem,rfl⟩ := List.mem_map.mp right
      simp [ih rest mem]

theorem good_in_tree (n : Nat) (w : List Bool) (size : w.length=n) :
    good (tree n) w = true := by
  induction n generalizing w with
  | zero =>
    cases w with
    | nil => rfl
    | cons head tail => simp at size
  | succ n ih =>
    cases w with
    | nil => simp at size
    | cons bit rest =>
      have smaller : rest.length=n := by simp at size; omega
      cases bit <;> simpa [tree,branch,for_field,fieldAt] using ih rest smaller

theorem full_score (n : Nat) : score (tree n) n = 2^n := by
  rw [← length_words n]
  unfold score
  apply List.countP_eq_length.mpr
  intro w member
  exact good_in_tree n w (words_shape n w member)

private theorem branch_mono (x y : MonoTy) (le : Subtype x y) :
    Subtype (branch x) (branch y) := by
  apply RecordOrder.covariant
  intro label depth mem
  by_cases is0 : 0=label
  · subst label
    have e : y=depth := by simpa [fieldAt] using mem
    exact ⟨x,rfl,e ▸ le⟩
  · by_cases is1 : 1=label
    · subst label
      have e : y=depth := by simpa [fieldAt] using mem
      exact ⟨x,rfl,e ▸ le⟩
    · simp [fieldAt,is0,is1] at mem

private theorem score_invariant (a b : MonoTy) (ab : Subtype a b) (ba : Subtype b a) (n : Nat) :
    score a n = score b n := by
  have eq (d : Demand) : accepts a d = accepts b d := by
    apply Bool.eq_iff_iff.mpr
    rw [accepts_iff,accepts_iff]
    exact ⟨ba CastTable.empty d,ab CastTable.empty d⟩
  have every : good a = good b := by
    funext w
    simp [good,eq]
  rw [score,score,every]

def Equations (views : Nat → MonoTy) (n : Nat) : Prop :=
  (Subtype (views 0) .unit ∧ Subtype .unit (views 0)) ∧
  ∀ i<n, Subtype (views (i+1)) (branch (views i)) ∧ Subtype (branch (views i)) (views (i+1))

private theorem equations_compare (views : Nat → MonoTy) (n : Nat) (facts : Equations views n) :
    Subtype (views n) (tree n) ∧ Subtype (tree n) (views n) := by
  induction n with
  | zero => exact facts.1
  | succ n ih =>
    obtain ⟨there,back⟩ := ih ⟨facts.1,fun i h => facts.2 i (Nat.lt_trans h (Nat.lt_succ_self _))⟩
    obtain ⟨expand,collapse⟩ := facts.2 n (Nat.lt_succ_self _)
    exact ⟨Order.subtype_trans expand (branch_mono _ _ there),
      Order.subtype_trans (branch_mono _ _ back) collapse⟩

/-- A linear number of shared binary equations can force exponential
tree size. The result does not assume models assign one constructor shape
per variable; the leaf count covers arbitrary producer union and bottom. -/
theorem exponential_size (views : Nat → MonoTy) (n : Nat) (facts : Equations views n) :
    2^n ≤ nodeCount (views n) := by
  obtain ⟨forward,backward⟩ := equations_compare views n facts
  have same := score_invariant (views n) (tree n) forward backward n
  rw [full_score] at same
  rw [← same]
  exact score_le_nodes (views n) n

def binaryBounds (n : Nat) : List (Bound (Fin (n+1))) :=
  [.subtype (.param 0) .unit,.subtype .unit (.param 0)] ++
  (List.finRange n).flatMap fun i =>
    [.subtype (.param i.succ) (branch (.param i.castSucc)),
     .subtype (branch (.param i.castSucc)) (.param i.succ)]

def binaryScheme (n : Nat) : Scheme := ⟨n+1,binaryBounds n,.param (Fin.last n)⟩

theorem binary_bound_count (n : Nat) : (binaryScheme n).bounds.length = 2*n+2 := by
  have count (items : List (Fin n)) :
      (items.flatMap fun i =>
        [.subtype (.param i.succ) (branch (.param i.castSucc)),
         .subtype (branch (.param i.castSucc)) (.param i.succ)] : List (Bound (Fin (n+1)))).length =
        2*items.length := by
    induction items with
    | nil => rfl
    | cons first rest ih => simp [List.flatMap_cons,ih]; omega
  simp [binaryScheme,binaryBounds,count]

theorem every_binary_assignment_large (n : Nat) (a : Lexical.Assignment (n+1))
    (checked : ∀ b ∈ binaryBounds n, Apply.Holds a b) :
    2^n ≤ nodeCount (a .producer (Fin.last n)) := by
  let view : Nat → MonoTy := fun i => if fit : i<n+1 then a .producer ⟨i,fit⟩ else .any
  have pad (i : Nat) (fits : i<n+1) : view i = a .producer ⟨i,fits⟩ := by simp [view,fits]
  have zero := pad 0 (Nat.zero_lt_succ _)
  have fixed : Equations view n := by
    refine ⟨⟨?_,?_⟩,?_⟩
    · rw [zero]
      exact checked _ (List.mem_append_left _ List.mem_cons_self)
    · rw [zero]
      exact checked _ (List.mem_append_left _ (List.mem_cons_of_mem _ List.mem_cons_self))
    · intro i lt
      let ix : Fin n := ⟨i,lt⟩
      rw [pad i (by omega),pad (i+1) (by omega)]
      have present : ix ∈ List.finRange n := by simp
      constructor
      · exact checked _ (List.mem_append_right _ (List.mem_flatMap.mpr ⟨ix,present,List.mem_cons_self⟩))
      · exact checked _ (List.mem_append_right _ (List.mem_flatMap.mpr
          ⟨ix,present,List.mem_cons_of_mem _ List.mem_cons_self⟩))
  have cost := exponential_size view n fixed
  rw [pad n (Nat.lt_succ_self _)] at cost
  exact cost

theorem binary_scheme_has_model (n : Nat) : (binaryScheme n).Instance (tree n) := by
  let a : Lexical.Assignment (n+1) := fun p i => match p with
    | .producer => tree i.val
    | .demand => .never
  refine ⟨a,fun i c depth q _ => FunctionOrder.neverProbe c depth q,?_,rfl⟩
  intro b member
  rcases List.mem_append.mp member with first | later
  · rcases List.mem_cons.mp first with rfl | rest
    · exact Order.subtype_refl _
    · rcases List.mem_cons.mp rest with rfl | no
      · exact Order.subtype_refl _
      · contradiction
  · obtain ⟨ix,_,which⟩ := List.mem_flatMap.mp later
    rcases List.mem_cons.mp which with rfl | rest
    · exact Order.subtype_refl _
    · rcases List.mem_cons.mp rest with rfl | no
      · exact Order.subtype_refl _
      · contradiction

#print axioms score_le_nodes
#print axioms exponential_size
#print axioms binary_bound_count
#print axioms every_binary_assignment_large
#print axioms binary_scheme_has_model
end Yulang.Goal.DuplicationBudget
