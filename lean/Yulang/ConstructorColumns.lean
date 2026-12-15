import Fresh.ProductMatrix

/-!
§3b.2, §3b.4. One resolved finite enum at a product path. Compile
its discriminator as an integer column before its payload columns.
The owner and arity have already been resolved. None is a binding or
wildcard, distinct from a nullary constructor such as opt::nil.
-/
namespace Fresh.ProductCoverage.Matrix.ConstructorColumns

open IntegerCoverage (Span Within Above)

variable {n : Nat} {B : Type u}

def clamp (n : Nat) (z : Int) : Fin (n+1) :=
  ⟨min z.toNat n, by omega⟩

theorem onto (i : Fin (n+1)) : clamp n i.val = i := by
  apply Fin.ext
  simp [clamp]
  omega

def interval (i : Fin (n+1)) : Span :=
  ⟨if 0 < i.val then some i.val else none,
   if i.val < n then some i.val else none⟩

theorem interval_iff (i : Fin (n+1)) (z : Int) :
    Within (interval i) z ↔ clamp n z = i := by
  rw [Fin.ext_iff]
  change Within _ z ↔ min z.toNat n = i.val
  constructor
  · rintro ⟨lower,upper⟩
    have lo : 0 < i.val → (i.val : Int) ≤ z := by
      intro pos
      simpa [interval,Above,pos] using lower
    have hi : i.val < n → z ≤ (i.val : Int) := by
      intro small
      exact upper _ (by simp [interval,small])
    apply Nat.le_antisymm
    · by_cases lt : i.val < n
      · have := hi lt
        clear lo hi
        omega
      · exact Nat.le_trans (Nat.min_le_right _ _) (Nat.le_of_not_lt lt)
    · by_cases pos : 0 < i.val
      · have := lo pos
        clear lo hi
        omega
      · exact Nat.le_trans (Nat.le_of_not_lt pos) (Nat.zero_le _)
  · intro h
    constructor
    · by_cases pos : 0 < i.val
      · simp [interval,Above,pos]
        omega
      · simp [interval,Above,pos]
    · intro b hi
      by_cases small : i.val < n
      · simp [interval,small] at hi
        omega
      · simp [interval,small] at hi

variable (tag : B → Option (Fin (n+1)))

def discriminator : Axis B :=
  .ranges fun r => [(tag r).elim ⟨none, none⟩ interval]

def Fits (i : Fin (n+1)) (r : B) : Prop := tag r = none ∨ tag r = some i

theorem discriminator_iff (r : B) (z : Int) :
    (discriminator tag).accept r z = true ↔ Fits tag (clamp n z) r := by
  simp only [discriminator, Axis.accept, List.any_cons, List.any_nil, Bool.or_false,
    hit_iff, Fits]
  cases tag r with
  | none => simp [Within, Above]
  | some i => simp [interval_iff, eq_comm]

abbrev Column (n : Nat) (B : Type u) := Fin (n+1) × Axis B

/-- A payload test is present only on arms selecting its constructor. -/
def Scoped (cs : List (Column n B)) : Prop :=
  ∀ c ∈ cs, ∀ r, tag r ≠ some c.1 → ∀ x, c.2.accept r x = true

variable (tail : List (Axis B))

def allColumns (cs : List (Column n B)) : List (Axis B) := cs.map Prod.snd ++ tail

def selected (i : Fin (n+1)) : List (Column n B) → List (Axis B)
  | [] => tail
  | (j, a) :: cs => if j = i then a :: selected i cs else selected i cs

private def point : (a : Axis B) → a.Domain
  | .bits _ => false
  | .ranges _ => (0 : Int)
  | .pair a b => (point a, point b)
  | .optional _ _ => none

theorem project (i : Fin (n+1)) (cs : List (Column n B)) (valid : Scoped tag cs)
    (y : Input (allColumns tail cs)) :
    ∃ x, ∀ r, Fits tag i r →
      (Matches (allColumns tail cs) r y ↔ Matches (selected tail i cs) r x) := by
  induction cs with
  | nil => exact ⟨y, fun _ _ => Iff.rfl⟩
  | cons c cs ih =>
    rcases c with ⟨j,a⟩
    obtain ⟨x,eq⟩ := ih (fun c m => valid c (.tail _ m)) y.2
    by_cases same : j = i
    · rw [selected,ite_eq_left same]
      exact ⟨(y.1,x), fun r h => and_congr_right (fun _ => eq r h)⟩
    · rw [selected,ite_eq_right same]
      refine ⟨x, fun r h => ?_⟩
      have clear := valid (j,a) (.head _) r (by rcases h with h | h <;> simp [h, Ne.symm same]) y.1
      exact (and_iff_right clear).trans (eq r h)

theorem extend (i : Fin (n+1)) (cs : List (Column n B))
    (x : Input (selected tail i cs)) :
    ∃ y, ∀ r, Matches (allColumns tail cs) r y → Matches (selected tail i cs) r x := by
  induction cs with
  | nil => exact ⟨x, fun _ h => h⟩
  | cons c cs ih =>
    rcases c with ⟨j,a⟩
    revert x
    by_cases same : j = i
    · rw [selected,ite_eq_left same]
      intro x
      obtain ⟨y,eq⟩ := ih x.2
      exact ⟨(x.1,y), fun r h => ⟨h.1, eq r h.2⟩⟩
    · rw [selected,ite_eq_right same]
      intro x
      obtain ⟨y,eq⟩ := ih x
      exact ⟨(point a,y), fun r h => eq r h.2⟩

variable (front : List (Axis B)) (cs : List (Column n B))

def compile := front ++ discriminator tag :: allColumns tail cs

/-- Join the siblings preceding the discriminator with the rest of a
matrix input. They must be tested on the same arm. -/
private theorem join (as bs : List (Axis B)) (x : Input as) (y : Input bs) :
    ∃ z, ∀ r, Matches (as ++ bs) r z ↔ Matches as r x ∧ Matches bs r y := by
  induction as with
  | nil => exact ⟨y, fun _ => (and_iff_right trivial).symm⟩
  | cons a as ih =>
    obtain ⟨z,eq⟩ := ih x.2
    exact ⟨(x.1,z),fun r => (and_congr_right (fun _ => eq r)).trans and_assoc.symm⟩

private theorem separate (as bs : List (Axis B)) (z : Input (as ++ bs)) :
    ∃ x y, ∀ r, Matches (as ++ bs) r z ↔ Matches as r x ∧ Matches bs r y := by
  induction as with
  | nil => exact ⟨(), z, fun _ => (and_iff_right trivial).symm⟩
  | cons a as ih =>
    obtain ⟨x,y,eq⟩ := ih z.2
    exact ⟨(z.1,x),y,fun r => (and_congr_right (fun _ => eq r)).trans and_assoc.symm⟩

theorem encode (i : Fin (n+1)) (x : Input front) (y : Input (selected tail i cs)) :
    ∃ z, ∀ r, Matches (compile tag tail front cs) r z →
      Matches front r x ∧ Fits tag i r ∧ Matches (selected tail i cs) r y := by
  obtain ⟨v,hit⟩ := extend tail i cs y
  obtain ⟨z,eq⟩ := join front (discriminator tag :: allColumns tail cs) x ((i.val : Int),v)
  refine ⟨z,fun r h => ?_⟩
  obtain ⟨left,right⟩ := (eq r).mp h
  exact ⟨left, onto i ▸ (discriminator_iff tag r _).mp right.1, hit r right.2⟩

theorem decode (valid : Scoped tag cs) (z : Input (compile tag tail front cs)) :
    ∃ (i : Fin (n+1)) (x : Input front) (y : Input (selected tail i cs)),
      ∀ r, Matches (compile tag tail front cs) r z ↔
        Matches front r x ∧ Fits tag i r ∧ Matches (selected tail i cs) r y := by
  obtain ⟨x,u,eq⟩ := separate front (discriminator tag :: allColumns tail cs) z
  obtain ⟨y,hit⟩ := project tag tail (clamp n u.1) cs valid u.2
  refine ⟨clamp n u.1,x,y,fun r => (eq r).trans (and_congr_right fun _ => ?_)⟩
  refine (and_congr (discriminator_iff tag r u.1) Iff.rfl).trans ?_
  exact and_congr_right (hit r)

variable (rows : List B) (guarded : B → Bool)

theorem exact_coverage (valid : Scoped tag cs) :
    unguarded (compile tag tail front cs) rows guarded = true ↔
      ∀ (i : Fin (n+1)) (x : Input front) (y : Input (selected tail i cs)),
      ∃ r ∈ rows, guarded r = false ∧ Matches front r x ∧ Fits tag i r ∧
        Matches (selected tail i cs) r y := by
  rw [coverage]
  constructor
  · intro all i x y
    obtain ⟨z,toRow⟩ := encode tag tail front cs i x y
    obtain ⟨r,m,g,h⟩ := all z
    exact ⟨r,m,g,toRow r h⟩
  · intro all z
    obtain ⟨i,x,y,eq⟩ := decode tag tail front cs valid z
    obtain ⟨r,m,g,h⟩ := all i x y
    exact ⟨r,m,g,(eq r).mpr h⟩

/-- Dispatch has already filtered incompatible tags. Erase only the
discriminator and the payload columns for the other tags. -/
theorem specialized (valid : Scoped tag cs) :
    unguarded (compile tag tail front cs) rows guarded = true ↔
      ∀ i, unguarded (front ++ selected tail i cs)
        (rows.filter fun r => (tag r).all (fun j => decide (j = i))) guarded = true := by
  rw [exact_coverage tag tail front cs rows guarded valid]
  have kept (i : Fin (n+1)) (r : B) :
      r ∈ rows.filter (fun r => (tag r).all (fun j => decide (j = i))) ↔ r ∈ rows ∧ Fits tag i r := by
    refine List.mem_filter.trans (and_congr_right fun _ => ?_)
    unfold Fits
    cases tag r with
    | none => exact ⟨fun _ => .inl rfl,fun _ => rfl⟩
    | some j =>
      exact ⟨fun eq => .inr (congrArg some (of_decide_eq_true eq)),
        fun h => decide_eq_true (Option.some.inj (h.resolve_left (by intro e; cases e)))⟩
  simp only [coverage,kept]
  constructor
  · intro all i z
    obtain ⟨x,y,eq⟩ := separate front (selected tail i cs) z
    obtain ⟨r,m,g,l,d,h⟩ := all i x y
    exact ⟨r,⟨m,d⟩,g,(eq r).mpr ⟨l,h⟩⟩
  · intro all i x y
    obtain ⟨z,eq⟩ := join front (selected tail i cs) x y
    obtain ⟨r,⟨m,d⟩,g,h⟩ := all i z
    exact ⟨r,m,g,((eq r).mp h).1,d,((eq r).mp h).2⟩

/-- A failing group gives a real value of the axis. In particular the
first unbounded group is witnessed below every integer cut. -/
private theorem group_value (a : Axis B) (rs g : List B) (group : g ∈ a.groups rs) :
    ∃ x, ∀ r ∈ rs, a.accept r x = true → r ∈ g := by
  induction a generalizing rs g with
  | bits t =>
    simp only [Axis.groups,List.mem_cons,List.not_mem_nil,or_false] at group
    rcases group with rfl | rfl
    · exact ⟨false,fun _ m hit => List.mem_filter.mpr ⟨m,hit⟩⟩
    · exact ⟨true,fun _ m hit => List.mem_filter.mpr ⟨m,hit⟩⟩
  | ranges spans =>
    obtain ⟨probe,_,rfl⟩ := List.mem_map.mp group
    cases probe with
    | some x => exact ⟨x,fun _ m hit => List.mem_filter.mpr ⟨m,hit⟩⟩
    | none =>
      obtain ⟨x,small⟩ := below (cuts rs spans)
      refine ⟨x,fun r m hit => List.mem_filter.mpr ⟨m,?_⟩⟩
      have same : ∀ c ∈ cuts rs spans, reached none c = reached (some x) c :=
        fun c h => by simp [reached, Int.not_le.mpr (small c h)]
      exact (uses rs spans r m _ _ same).trans hit
  | pair a b ia ib =>
    obtain ⟨mid,h1,h2⟩ := List.mem_flatMap.mp group
    obtain ⟨x,first⟩ := ia rs mid h1
    obtain ⟨y,second⟩ := ib mid g h2
    refine ⟨(x,y),fun r m hit => ?_⟩
    obtain ⟨l,h⟩ := Bool.and_eq_true_iff.mp hit
    exact second r (first r m l) h
  | optional miss a ih =>
    rcases List.mem_cons.mp group with rfl | h
    · exact ⟨none,fun _ m hit => List.mem_filter.mpr ⟨m,hit⟩⟩
    obtain ⟨v,hit⟩ := ih rs g h
    exact ⟨some v,hit⟩

private theorem failed_group {as : List (Axis B)} (gs : List (List B))
    (bad : gs.all (check as) = false) : ∃ g ∈ gs, check as g = false := by
  induction gs with
  | nil => contradiction
  | cons g rest ih =>
    cases h : check as g with
    | false => exact ⟨g,.head _,h⟩
    | true =>
      rw [List.all_cons,h,Bool.true_and] at bad
      obtain ⟨v,m,k⟩ := ih bad
      exact ⟨v,.tail _ m,k⟩

theorem missed (as : List (Axis B)) (rs : List B) (bad : check as rs = false) :
    ∃ x, ∀ r ∈ rs, ¬ Matches as r x := by
  induction as generalizing rs with
  | nil =>
    cases rs with
    | nil => exact ⟨(),by simp⟩
    | cons => contradiction
  | cons a as ih =>
    obtain ⟨g,m,no⟩ := failed_group (as := as) (a.groups rs) bad
    obtain ⟨v,hit⟩ := group_value a rs g m
    obtain ⟨x,gap⟩ := ih g no
    exact ⟨(v,x),fun r mem h => gap r (hit r mem h.1) h.2⟩

/-- No witness uses a fictitious tag, or any data of the other tags. -/
theorem gap_iff (valid : Scoped tag cs) :
    unguarded (compile tag tail front cs) rows guarded = false ↔
      ∃ (i : Fin (n+1)) (x : Input front) (y : Input (selected tail i cs)),
      ∀ r ∈ rows, guarded r = false → Matches front r x → Fits tag i r →
        ¬ Matches (selected tail i cs) r y := by
  constructor
  · intro bad
    obtain ⟨z,gap⟩ := missed _ (rows.filter fun r => !guarded r) bad
    obtain ⟨i,x,y,eq⟩ := decode tag tail front cs valid z
    exact ⟨i,x,y,fun r m g l d h =>
      gap r (List.mem_filter.mpr ⟨m,by simp [g]⟩) ((eq r).mpr ⟨l,d,h⟩)⟩
  · rintro ⟨i,x,y,gap⟩
    apply Bool.eq_false_iff.mpr
    intro ok
    obtain ⟨r,m,g,l,d,h⟩ := (exact_coverage tag tail front cs rows guarded valid).mp ok i x y
    exact gap r m g l d h

/-- A binding or wildcard for this entire enum contributes no payload
restrictions, even when several constructors have different layouts. -/
theorem wildcard (valid : Scoped tag cs) (r : B) (any : tag r = none)
    (z : Input (compile tag [] [] cs)) : Matches (compile tag [] [] cs) r z := by
  refine ⟨(discriminator_iff tag r _).mpr (.inl any), ?_⟩
  suffices accepts : ∀ x, Matches (allColumns [] cs) r x from accepts z.2
  clear z
  induction cs with
  | nil => exact fun _ => trivial
  | cons c cs ih =>
    intro x
    exact ⟨valid c (.head _) r (by simp [any]) x.1,
      ih (fun d m => valid d (.tail _ m)) x.2⟩

theorem nullary (i : Fin (n+1)) (absent : ∀ c ∈ cs, c.1 ≠ i) :
    selected tail i cs = tail := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    rcases c with ⟨j,a⟩
    rw [selected,ite_eq_right (absent _ (.head _)),ih (fun c m => absent c (.tail _ m))]

private def pointOf : (as : List (Axis B)) → Input as
  | [] => ()
  | a :: as => (point a, pointOf as)

theorem absent_tag (i : Fin (n+1))
    (gap : ∀ r ∈ rows, guarded r = false → ¬ Fits tag i r) :
    unguarded (compile tag tail front cs) rows guarded = false := by
  obtain ⟨z,eq⟩ := encode tag tail front cs i (pointOf front) (pointOf (selected tail i cs))
  apply Bool.eq_false_iff.mpr
  intro ok
  obtain ⟨r,m,g,h⟩ := (coverage ..).mp ok z
  exact gap r m g (eq r h).2.1

-- Y2 log_stats.add_sample. The three integer fields and the payload
-- binding all admit every value. 0 is nil and 1 is just in the prelude.
private def samples (rs : List (Option (Fin 2))) (guarded : Option (Fin 2) → Bool) :=
  let int : Axis (Option (Fin 2)) := .ranges fun _ => [⟨none,none⟩]
  unguarded (compile id [] [int,int,int] [(1,int)]) rs guarded

#guard samples [some 1,some 0] (fun _ => false)
#guard !(samples [some 1] (fun _ => false))
#guard !(samples [some 1,some 0] (fun r => r == some 0))
#guard samples [none] (fun _ => false)

-- Split just's payload in two. Even with both tags present, forgetting
-- just false is an actual gap. Nil does not inspect the Boolean.
private def options (rs : List (Option (Option Bool))) :=
  let name : Option (Option Bool) → Option (Fin 2) := Option.map (fun p => if p.isSome then 1 else 0)
  let bit : Axis (Option (Option Bool)) := .bits fun p b => p.join.all (· == b)
  unguarded (compile name [] [] [(1,bit)]) rs (fun _ => false)

#guard options [some none,some (some true),some (some false)]
#guard !(options [some none,some (some true)])
#guard options [some (some true),none]

end Fresh.ProductCoverage.Matrix.ConstructorColumns
