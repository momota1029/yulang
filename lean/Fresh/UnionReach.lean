import Fresh.Components

/-! Multi-source reachability for inclusion constraints. Popping a
    duplicate is charged to the particular edge that enqueued it.
    Adjacency lookup and marking are separate from the queue count. -/
namespace Fresh.Interval.UnionFlow
open Components

def next (g : Graph) (i : Nat) :=
  (g.filter fun e => decide (e.1 = i)).map Prod.snd

theorem mem_next (g i j) : j ∈ next g i ↔ (i,j) ∈ g := by
  simp [next]

def remaining (g : Graph) (seen : List Nat) :=
  g.filter fun e => decide (e.1 ∉ seen)

theorem spend (g seen i) (fresh : i ∉ seen) :
    (remaining g (i :: seen)).length + (next g i).length = (remaining g seen).length := by
  induction g with
  | nil => rfl
  | cons e es ih =>
    rcases Decidable.em (e.1 = i) with eq | eq
    · simp [remaining,next,eq,fresh] at ih ⊢; exact congrArg Nat.succ ih
    · rcases Decidable.em (e.1 ∈ seen) with m | m <;>
        simp [remaining,next,m,eq] at ih ⊢ <;>
        first | exact ih | simpa [Nat.add_right_comm] using congrArg Nat.succ ih

structure Scan where
  seen : List Nat
  pops : Nat

def Scan.bump (s : Scan) : Scan := ⟨s.seen,s.pops+1⟩

def walk (g : Graph) (seen : List Nat) : List Nat → Scan
  | [] => ⟨seen,0⟩
  | i :: more =>
    if _m : i ∈ seen then (walk g seen more).bump
    else (walk g (i :: seen) (next g i ++ more)).bump
termination_by todo => todo.length + (remaining g seen).length
decreasing_by
  · simp
  · have := spend g seen i _m; simp only [List.length_append,List.length_cons]; omega

def reach (g seeds) := (walk g [] seeds).seen

theorem amortized (g seen todo) :
    (walk g seen todo).pops + (remaining g (walk g seen todo).seen).length ≤
      todo.length + (remaining g seen).length := by
  fun_induction walk with
  | case1 => simp
  | case2 => rename_i i more m ih; simp only [Scan.bump,List.length_cons]; omega
  | case3 =>
    rename_i i more m ih
    have := spend g _ i m
    simp only [List.length_append] at ih
    simp only [Scan.bump,List.length_cons]; omega

theorem work (g seen todo) :
    (walk g seen todo).pops ≤ todo.length + (remaining g seen).length :=
  Nat.le_trans (Nat.le_add_right ..) (amortized ..)

theorem linear (g : Graph) (seeds) :
    (walk g [] seeds).pops ≤ seeds.length + g.length := by
  exact Nat.le_trans (work g [] seeds) (Nat.add_le_add_left (List.length_filter_le ..) _)

theorem least {g : Graph} {p : Nat → Prop} (step : ∀ i j, (i,j) ∈ g → p i → p j)
    (seen todo : List Nat) (old : ∀ i ∈ seen, p i) (start : ∀ i ∈ todo, p i) :
    ∀ i ∈ (walk g seen todo).seen, p i := by
  fun_induction walk with
  | case1 => exact old
  | case2 =>
    rename_i i more m ih
    exact ih old (fun _ h => start _ (.tail _ h))
  | case3 =>
    rename_i i more m ih
    have h := start i (.head _)
    apply ih (List.forall_mem_cons.mpr ⟨h,old⟩)
    exact List.forall_mem_append.mpr ⟨fun j e => step i j ((mem_next ..).mp e) h,
      fun _ e => start _ (.tail _ e)⟩

def Closed (g : Graph) (s : List Nat) := ∀ i ∈ s, ∀ j, (i,j) ∈ g → j ∈ s

theorem finish (g seen todo) (pending : ∀ i ∈ seen, ∀ j, (i,j) ∈ g → j ∈ seen ∨ j ∈ todo) :
    let out := (walk g seen todo).seen
    seen ⊆ out ∧ todo ⊆ out ∧ Closed g out := by
  fun_induction walk with
  | case1 => exact ⟨List.Subset.refl _,List.nil_subset _,by simpa [Closed] using pending⟩
  | case2 =>
    rename_i i more m ih
    obtain ⟨keep,rest,cl⟩ := ih (by
      intro a ha b e
      rcases pending a ha b e with h | h
      · exact .inl h
      rcases List.mem_cons.mp h with rfl | h
      · exact .inl m
      · exact .inr h)
    exact ⟨keep,List.cons_subset.mpr ⟨keep m,rest⟩,cl⟩
  | case3 =>
    rename_i i more m ih
    obtain ⟨keep,rest,cl⟩ := ih (by
      intro a ha b e
      rcases List.mem_cons.mp ha with rfl | h
      · exact .inr (List.mem_append_left _ ((mem_next ..).mpr e))
      rcases pending a h b e with old | later
      · exact .inl (.tail _ old)
      rcases List.mem_cons.mp later with rfl | later
      · exact .inl (.head _)
      · exact .inr (List.mem_append_right _ later))
    exact ⟨fun _ h => keep (.tail _ h),List.cons_subset.mpr
      ⟨keep (.head _),fun _ h => rest (List.mem_append_right _ h)⟩,cl⟩

theorem path (g seeds i) : i ∈ reach g seeds ↔ ∃ j ∈ seeds, Path g j i := by
  constructor
  · exact least (p := fun x => ∃ j ∈ seeds, Path g j x)
      (fun _ _ e ⟨j,m,r⟩ => ⟨j,m,.next r e⟩) [] seeds (by simp)
      (fun j h => ⟨j,h,.refl⟩) i
  · rintro ⟨j,m,r⟩
    obtain ⟨_,base,h⟩ := finish g [] seeds (by simp)
    induction r with
    | refl => exact base m
    | next _ e ih => exact h _ ih _ e

end Fresh.Interval.UnionFlow
