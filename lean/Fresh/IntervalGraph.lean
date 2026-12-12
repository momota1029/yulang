import Fresh.IntervalRules

/-!
A worklist for the least closure. Each new inequality is decomposed
once, then composed in both directions with the already processed
edges. The square of the subterm set occurs only in the proof.
-/
namespace Fresh.Interval
open Refine

private def fire (g : Constraints) (x y : I) : Constraints :=
  children x y ++ g.flatMap fun (a,b) =>
    (if b = x then [(a,y)] else []) ++ (if a = y then [(x,b)] else [])

private theorem fire_exact (g x y a b) : (a,b) ∈ fire g x y ↔
    (a,b) ∈ children x y ∨ ((a,x) ∈ g ∧ b = y) ∨ (a = x ∧ (y,b) ∈ g) := by
  simp [fire,or_and_right,exists_or,and_assoc,and_comm]

private structure Inv (cs g q : Constraints) : Prop where
  source : cs ⊆ g ++ q
  refl : ∀ x ∈ nodes cs, (x,x) ∈ g ++ q
  valid : ∀ x y, (x,y) ∈ g ++ q → Derived cs x y
  down : ∀ {x y}, (x,y) ∈ g → children x y ⊆ g ++ q
  trans : ∀ {x y z}, (x,y) ∈ g → (y,z) ∈ g → (x,z) ∈ g ++ q

variable {cs g q : Constraints} {x y : I}

private theorem Inv.skip (v : Inv cs g ((x,y)::q)) (old : (x,y) ∈ g) : Inv cs g q := by
  have sub : g ++ (x,y)::q ⊆ g ++ q := by
    intro e m
    rcases List.mem_append.mp m with a | b
    · exact List.mem_append_left _ a
    rcases List.mem_cons.mp b with rfl | h
    · exact List.mem_append_left _ old
    · exact List.mem_append_right _ h
  exact ⟨fun _ m => sub (v.source m),fun _ m => sub (v.refl _ m),
    fun _ _ m => v.valid _ _ (List.mem_append.mpr ((List.mem_append.mp m).imp_right
      (List.mem_cons_of_mem _))),fun m _ e => sub (v.down m e),fun l r => sub (v.trans l r)⟩

private theorem Inv.add (v : Inv cs g ((x,y)::q)) :
    Inv cs ((x,y)::g) (fire g x y ++ q) := by
  have fresh := v.valid x y (List.mem_append_right _ List.mem_cons_self)
  have prev {a b} (m : (a,b) ∈ g) := v.valid a b (List.mem_append_left _ m)
  have sub : g ++ (x,y)::q ⊆ ((x,y)::g) ++ (fire g x y ++ q) := by
    intro e mem
    simp only [List.mem_append,List.mem_cons] at mem ⊢
    exact mem.elim (fun a => .inl (.inr a)) (fun z =>
      z.elim (fun a => .inl (.inl a)) (fun a => .inr (.inr a)))
  have emit {a b} (m : (a,b) ∈ fire g x y) :=
    List.mem_append_right ((x,y)::g) (List.mem_append_left q m)
  refine ⟨fun _ m => sub (v.source m),fun _ m => sub (v.refl _ m),?_,?_,?_⟩
  · intro a b mem
    simp only [List.mem_append,List.mem_cons] at mem
    rcases mem with ((eq|m)|m|m)
    · cases eq; exact fresh
    · exact prev m
    · rcases (fire_exact _ _ _ _ _).mp m with child | ⟨e,rfl⟩ | ⟨rfl,e⟩
      · exact fresh.down child
      · exact (prev e).trans fresh
      · exact fresh.trans (prev e)
    · exact v.valid _ _ (List.mem_append_right _ (List.mem_cons_of_mem _ m))
  · rintro a b h ⟨c,d⟩ e
    rcases List.mem_cons.mp h with eq | old
    · cases eq; exact emit ((fire_exact _ _ _ _ _).mpr (.inl e))
    · exact sub (v.down old e)
  · intro a b c l r
    rcases List.mem_cons.mp l with eq | left <;> rcases List.mem_cons.mp r with eq' | right
    · simp at eq eq'
      obtain ⟨rfl,rfl⟩ := eq
      exact List.mem_append_left _ (List.mem_cons.mpr (.inl (by simp [eq'.2])))
    · cases eq
      exact emit ((fire_exact _ _ _ _ _).mpr (.inr (.inr ⟨rfl,right⟩)))
    · cases eq'
      exact emit ((fire_exact _ _ _ _ _).mpr (.inr (.inl ⟨left,rfl⟩)))
    · exact sub (v.trans left right)

private def remaining (cs g : Constraints) :=
  ((nodes cs).flatMap fun a => (nodes cs).map (a,·)).filter (fun e => decide (e ∉ g))

private theorem Inv.decrease (v : Inv cs g ((x,y)::q)) (fresh : (x,y) ∉ g) :
    (remaining cs ((x,y)::g)).length < (remaining cs g).length := by
  have eq : remaining cs ((x,y)::g) = (remaining cs g).filter (fun e => decide (e ≠ (x,y))) := by
    rw [remaining,remaining,List.filter_filter]
    apply List.filter_congr
    intro e _
    simp
  rw [eq]
  obtain ⟨mx,my⟩ := (v.valid x y (List.mem_append_right _ List.mem_cons_self)).valid
  have mem : (x,y) ∈ remaining cs g :=
    List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨x,mx,List.mem_map.mpr ⟨y,my,rfl⟩⟩,
      decide_eq_true fresh⟩
  simp_wf
  exact mem

private def loop (cs g q : Constraints) (v : Inv cs g q) :
    {result : Constraints // Inv cs result []} :=
  match q with
  | [] => ⟨g,v⟩
  | (a,b) :: rest =>
    if h : (a,b) ∈ g then loop cs g rest (v.skip h)
    else loop cs ((a,b)::g) (fire g a b ++ rest) v.add
termination_by ((remaining cs g).length,q.length)
decreasing_by
  · exact Prod.Lex.right _ (Nat.lt_succ_self _)
  · exact Prod.Lex.left _ _ (v.decrease h)

private def initial (cs : Constraints) := cs ++ (nodes cs).map (fun x => (x,x))

private theorem start (cs) : Inv cs [] (initial cs) := by
  have first : cs ⊆ initial cs := fun _ m => List.mem_append_left _ m
  have refl (x : I) (m : x ∈ nodes cs) : (x,x) ∈ initial cs :=
    List.mem_append_right _ (List.mem_map.mpr ⟨x,m,rfl⟩)
  refine ⟨first,refl,?_,(fun m => nomatch m),(fun m => nomatch m)⟩
  intro x y mem
  rcases List.mem_append.mp (show (x,y) ∈ initial cs from mem) with m | m
  · exact .given m
  obtain ⟨z,mz,eq⟩ := List.mem_map.mp m
  cases eq; exact .refl mz

def saturate (cs : Constraints) := (loop cs [] (initial cs) (start cs)).val

private theorem finished (cs) : Inv cs (saturate cs) [] :=
  (loop cs [] (initial cs) (start cs)).property

theorem kept (cs) : cs ⊆ saturate cs := by simpa using (finished cs).source

theorem saturated (cs) : ClosedGraph (nodes cs) (saturate cs) := by
  have h := finished cs
  exact ⟨by simpa using h.refl,fun a b => by simpa using h.trans a b,
    fun m => by simpa using h.down m⟩

theorem saturate_iff (cs x y) : (x,y) ∈ saturate cs ↔ Derived cs x y :=
  ⟨fun m => (finished cs).valid _ _ (List.mem_append_left _ m),
    fun d => d.least (saturated cs) (kept cs)⟩

theorem saturate_exact (cs ρ) : Satisfies (saturate cs) ρ ↔ Satisfies cs ρ :=
  ⟨fun h _ _ mem => h _ _ (kept cs mem),fun h _ _ m => ((saturate_iff _ _ _).mp m).sound h⟩

/-- The child obligations are already in the closure. Discard their
    parents and tautologies but keep incompatible rigid heads. -/
def residual : I → I → Bool
  | _, .any => false
  | .field k _, .field l _ => k != l
  | .arr .., .arr .. => false
  | a,b => a != b

def decompose (g : Constraints) := g.filter fun e => residual e.1 e.2
def normalize (cs : Constraints) := decompose (saturate cs)

private theorem recover {ns} (cl : ClosedGraph ns g) {ρ} (h : Satisfies (decompose g) ρ)
    (a b : I) (m : (a,b) ∈ g) : Small.Sub (a.read ρ) (b.read ρ) := by
  have keep {a b} (m : (a,b) ∈ g) (yes : residual a b = true) : Small.Sub (a.read ρ) (b.read ρ) :=
    h a b (List.mem_filter.mpr ⟨m,yes⟩)
  induction a,b using splitEdge.induct with
  | case1 => exact Small.sub_any _
  | case2 x k y ih =>
    have down := cl.down m
    have childEdge := down (show (x,y) ∈ children (.field k x) (.field k y) by simp [children])
    exact (Small.sub_field _ _ _ _).mpr ⟨rfl,ih childEdge⟩
  | case3 k x l y ne => exact keep m (by simp [residual,ne])
  | case4 a b c d left right =>
    have down := cl.down m
    have dom := down (show (c,a) ∈ children (.arr a b) (.arr c d) by simp [children])
    have cod := down (show (b,d) ∈ children (.arr a b) (.arr c d) by simp [children])
    exact (Small.sub_arr _ _ _ _).mpr ⟨left dom,right cod⟩
  | case5 x y notTop notField notArr =>
    by_cases eq : x = y
    · subst y; exact .refl _
    · apply keep m
      rw [residual] <;> first | assumption | exact bne_iff_ne.mpr eq

theorem normalize_exact (cs ρ) : Satisfies (normalize cs) ρ ↔ Satisfies cs ρ := by
  rw [← saturate_exact cs ρ]
  exact ⟨recover (saturated cs),fun h _ _ m => h _ _ (List.mem_filter.mp m).1⟩

end Fresh.Interval
