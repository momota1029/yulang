import Fresh.Refine

/-!
Open bounds over the finite Input trees. A list of lower bounds and
a list of upper bounds constrain ONE actual type. Variables may occur
in either endpoint, including under a function domain.
-/
namespace Fresh.Interval
open Refine Small

deriving instance DecidableEq for Fresh.Refine.I

abbrev Edge := I × I
abbrev Constraints := List Edge

def Satisfies (cs : Constraints) (ρ : Assignment) :=
  ∀ a b, (a,b) ∈ cs → Sub (a.read ρ) (b.read ρ)

def Holds (ρ : Assignment) (i : Nat) (lo hi : List I) :=
  (∀ a ∈ lo, Sub (a.read ρ) (ρ i)) ∧ (∀ b ∈ hi, Sub (ρ i) (b.read ρ))

def bounds (i : Nat) (lo hi : List I) : Constraints :=
  lo.map (fun a => (a,.hole i)) ++ hi.map (fun b => (.hole i,b))

theorem bounds_exact (i lo hi ρ) : Satisfies (bounds i lo hi) ρ ↔ Holds ρ i lo hi := by
  constructor
  · intro sat
    exact ⟨fun a ha => sat a (.hole i) (List.mem_append_left _ (List.mem_map.mpr ⟨_,ha,rfl⟩)),
      fun b hb => sat (.hole i) b (List.mem_append_right _ (List.mem_map.mpr ⟨_,hb,rfl⟩))⟩
  · rintro ⟨low,high⟩ a b mem
    rcases List.mem_append.mp mem with l | u
    · obtain ⟨t,h,e⟩ := List.mem_map.mp l
      cases e; exact low _ h
    · obtain ⟨t,h,e⟩ := List.mem_map.mp u
      cases e; exact high _ h

theorem append_exact (xs ys ρ) :
    Satisfies (xs ++ ys) ρ ↔ Satisfies xs ρ ∧ Satisfies ys ρ := by
  constructor
  · intro h
    exact ⟨fun a b m => h a b (List.mem_append_left _ m),
      fun a b m => h a b (List.mem_append_right _ m)⟩
  · rintro ⟨l,r⟩ a b m
    exact (List.mem_append.mp m).elim (l _ _) (r _ _)

/-- Decompose two matching constructors. Keep opaque inequalities
    and clashes, so neither a variable nor an error can disappear. -/
def splitEdge : I → I → Constraints
  | _, .any => []
  | .field k x, .field l y =>
    if k = l then splitEdge x y else [(.field k x,.field l y)]
  | .arr a b, .arr c d => splitEdge c a ++ splitEdge b d
  | x, y => [(x,y)]
termination_by a b => sizeOf a + sizeOf b
decreasing_by all_goals simp <;> omega

theorem split_exact (a b ρ) :
    Satisfies (splitEdge a b) ρ ↔ Sub (a.read ρ) (b.read ρ) := by
  have single (x y : I) :
      Satisfies [(x,y)] ρ ↔ Sub (x.read ρ) (y.read ρ) := by simp [Satisfies]
  induction a,b using splitEdge.induct with
  | case1 => simp [Satisfies,splitEdge,I.read]
  | case2 x k y ih => simp [splitEdge,ih,I.read]
  | case3 k x l y ne => rw [splitEdge,ite_eq_right ne,single]
  | case4 a b c d left right => simp [splitEdge,append_exact,left,right,I.read]
  | case5 => rw [splitEdge,single] <;> assumption

/-- Subterms form the entire universe of the propagation algorithm. -/
def parts (x : I) : List I := x :: match x with
  | .field _ t => parts t
  | .arr a b => parts a ++ parts b
  | _ => []

def nodes (cs : Constraints) : List I :=
  (cs.flatMap fun e => parts e.1 ++ parts e.2).eraseDups

-- Constructive cardinality bound, also when the cover has duplicates.
theorem count_subset {α} [DecidableEq α] {xs ys : List α} (nd : xs.Nodup) (sub : xs ⊆ ys) :
    xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
    have lt : (ys.filter (fun y => decide (y ≠ x))).length < ys.length :=
      List.length_filter_lt_length_iff_exists.mpr ⟨x,sub (.head _),by simp⟩
    apply Nat.lt_of_le_of_lt (ih tail _) lt
    intro y h
    exact List.mem_filter.mpr ⟨sub (.tail _ h),decide_eq_true (fun eq => fresh (eq ▸ h))⟩

theorem erase_nodup (xs : List I) : xs.eraseDups.Nodup := by
  match xs with
  | [] => simp
  | x :: rest =>
    rw [List.eraseDups_cons,List.nodup_cons]
    have same : (x == x) = true := beq_iff_eq.mpr rfl
    exact ⟨by
      intro h
      have ne := (List.mem_filter.mp (List.mem_eraseDups.mp h)).2
      rw [same] at ne
      contradiction,erase_nodup _⟩
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem nodes_nodup (cs) : (nodes cs).Nodup := erase_nodup _

theorem self_part (x) : x ∈ parts x := by cases x <;> simp [parts]

theorem subparts {x z} (mem : x ∈ parts z) : parts x ⊆ parts z := by
  induction z with
  | field k t ih =>
    rw [parts] at mem ⊢
    rcases List.mem_cons.mp mem with rfl | m
    · rw [parts]; exact List.Subset.refl _
    · exact fun _ h => List.mem_cons_of_mem _ (ih m h)
  | arr a b ia ib =>
    rw [parts] at mem ⊢
    rcases List.mem_cons.mp mem with rfl | m
    · rw [parts]; exact List.Subset.refl _
    · intro y h
      apply List.mem_cons_of_mem
      exact List.mem_append.mpr ((List.mem_append.mp m).imp (fun l => ia l h) (fun r => ib r h))
  | _ => simp [parts] at mem; subst x; exact List.Subset.refl _

theorem endpoints {cs a b} (h : (a,b) ∈ cs) : a ∈ nodes cs ∧ b ∈ nodes cs := by
  simp only [nodes,List.mem_eraseDups,List.mem_flatMap]
  exact ⟨⟨(a,b),h,List.mem_append_left _ (self_part _)⟩,
    ⟨(a,b),h,List.mem_append_right _ (self_part _)⟩⟩

theorem below_node {cs x} (m : x ∈ nodes cs) : parts x ⊆ nodes cs := by
  rw [nodes,List.mem_eraseDups] at m
  obtain ⟨e,edge,mem⟩ := List.mem_flatMap.mp m
  intro y h
  refine List.mem_eraseDups.mpr (List.mem_flatMap.mpr ⟨e,edge,?_⟩)
  exact List.mem_append.mpr ((List.mem_append.mp mem).imp
    (fun l => subparts l h) (fun r => subparts r h))

end Fresh.Interval
