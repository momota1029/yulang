import Std

/-! §3b.1, §3b.4. Exhaustiveness for unbounded integers. A singleton
    is [n,n], a wildcard has neither endpoint. Sort a copy of unguarded
    patterns. Execution keeps the original row order. -/
namespace Fresh.IntegerCoverage

structure Span where
  lo : Option Int
  hi : Option Int
  deriving Repr

def Above (lo : Option Int) (x : Int) : Prop :=
  match lo with
  | none => True
  | some a => a ≤ x

def Within (r : Span) (x : Int) : Prop :=
  Above r.lo x ∧ ∀ b, r.hi = some b → x ≤ b

def Covers (start : Option Int) (rs : List Span) :=
  ∀ x, Above start x → ∃ r ∈ rs, Within r x

def before : Option Int → Option Int → Bool
  | none,_ => true
  | some _,none => false
  | some a,some b => decide (a ≤ b)

def order (r s : Span) := before r.lo s.lo

theorem before_iff (a b) : before a b = true ↔ ∀ x, Above b x → Above a x := by
  cases a with
  | none => simp [before,Above]
  | some a =>
    cases b with
    | none =>
      simp only [before,Above]
      exact ⟨fun h => by contradiction,fun h => by have := h (a-1) trivial; omega⟩
    | some b =>
      simp only [before,Above,decide_eq_true_eq]
      exact ⟨fun h _ k => Int.le_trans h k,fun h => h b (Int.le_refl _)⟩

theorem sorted (rs) :
    (List.mergeSort rs order).Pairwise (fun a b => order a b = true) := by
  apply List.pairwise_mergeSort
  · simp only [order,before_iff]
    exact fun _ _ _ h k x hx => h x (k x hx)
  · intro a b
    unfold order
    cases a.lo <;> cases b.lo <;> simp [before] <;> omega

def advance : Option Int → Int → Option Int
  | none,b => some (b+1)
  | some a,b => some (max a (b+1))

theorem advance_iff (start b x) : Above (advance start b) x ↔ Above start x ∧ b < x := by
  cases start <;> simp only [advance,Above,true_and,Int.max_le,Int.add_one_le_iff]

def sweep (start : Option Int) : List Span → Bool × Nat
  | [] => (false,0)
  | r :: rs =>
    if before r.lo start then
      match r.hi with
      | none => (true,1)
      | some b =>
        let next := sweep (advance start b) rs
        (next.1,next.2+1)
    else (false,1)

theorem visits (rs start) : (sweep start rs).2 ≤ rs.length := by
  induction rs generalizing start with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    rw [sweep,List.length_cons]
    split
    · cases r.hi with
      | none => exact Nat.succ_le_succ (Nat.zero_le _)
      | some b => exact Nat.succ_le_succ (ih (advance start b))
    · exact Nat.succ_le_succ (Nat.zero_le _)

theorem swept (rs : List Span) (sorted : rs.Pairwise (fun a b => order a b = true)) (start) :
    (sweep start rs).1 = true ↔ Covers start rs := by
  induction rs generalizing start with
  | nil =>
    have h : Above start (start.getD 0) := by
      cases start with
      | none => trivial
      | some a => exact Int.le_refl a
    exact ⟨fun bad => by contradiction,fun full => by obtain ⟨_,bad,_⟩ := full _ h; contradiction⟩
  | cons r rs ih =>
    obtain ⟨lower,rest⟩ := List.pairwise_cons.mp sorted
    rw [sweep]
    split
    next joined =>
      have low := (before_iff ..).mp joined
      cases top : r.hi with
      | none =>
        exact ⟨fun _ x hx => ⟨r,.head _,low x hx,by intro b h; rw [top] at h; contradiction⟩,fun _ => rfl⟩
      | some b =>
        change (sweep (advance start b) rs).1 = true ↔ _
        rw [ih rest]
        constructor
        · intro later x hx
          by_cases inHead : x ≤ b
          · exact ⟨r,.head _,low x hx,by intro j hj; rw [top] at hj; cases hj; exact inHead⟩
          · obtain ⟨s,h,k⟩ := later x ((advance_iff ..).mpr ⟨hx,Int.lt_of_not_ge inHead⟩)
            exact ⟨s,.tail _ h,k⟩
        · intro full x hx
          obtain ⟨prev,lt⟩ := (advance_iff ..).mp hx
          obtain ⟨s,mem,h⟩ := full x prev
          rcases List.mem_cons.mp mem with rfl|m
          · exact False.elim ((Int.not_le.mpr lt) (h.2 _ top))
          · exact ⟨s,m,h⟩
    next gap =>
      constructor
      · intro bad; contradiction
      · intro full
        apply False.elim
        apply gap
        apply (before_iff ..).mpr
        intro x hx
        obtain ⟨s,mem,h⟩ := full x hx
        rcases List.mem_cons.mp mem with rfl|m
        · exact h.1
        · exact (before_iff ..).mp (lower _ m) _ h.1

structure Row where
  span : Span
  guarded : Bool
  deriving Repr

def select (rows : List Row) := rows.filter fun r => !r.guarded
def check (rows : List Row) := sweep none (((select rows).map Row.span).mergeSort order)

theorem exact_coverage (rows) : (check rows).1 = true ↔
    ∀ x, ∃ row ∈ rows, row.guarded = false ∧ Within row.span x := by
  rw [check,swept _ (sorted _)]
  simp [Covers,Above,select,List.mem_filter]
  constructor
  · intro h x
    obtain ⟨_,⟨a,⟨m,g⟩,rfl⟩,fit⟩ := h x
    exact ⟨a,m,g,fit⟩
  · intro h x
    obtain ⟨a,m,g,fit⟩ := h x
    exact ⟨_,⟨a,⟨m,g⟩,rfl⟩,fit⟩

theorem bound (rows) : (check rows).2 ≤ rows.length := by
  refine Nat.le_trans (visits ..) ?_
  rw [List.length_mergeSort,List.length_map]
  exact List.length_filter_le ..

end Fresh.IntegerCoverage
