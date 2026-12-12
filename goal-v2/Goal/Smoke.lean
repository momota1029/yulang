import Goal.Impl

/-! Declarative checks for applied types, built with `Goal.Impl`. -/

set_option warningAsError true
set_option autoImplicit false

namespace Yulang.Goal

private abbrev box {p : Polarity} (a : Ty Empty p) : Ty Empty p :=
  .tycon 0 (.cov a .nil)

private abbrev sink (a : Demand) : MonoTy := .tycon 1 (.contra a .nil)

private abbrev cell {p : Polarity} (lo : MonoTy) (hi : Demand) : Ty Empty p :=
  .tycon 2 (.inv lo hi .nil)

-- It suffices to transfer each observation in the same table.
private theorem transfer {s t : MonoTy} (hs : s.Valid) (ht : t.Valid)
    (h : ∀ c n q, Probe.holdsAt c n t q → Probe.holdsAt c n s q) : Subtype s t :=
  ⟨hs, ht, fun c _ accepts =>
    ⟨hs, accepts.2.1, fun n q required => h c n q (accepts.2.2 n q required)⟩⟩

-- A box can forget its payload's head.
example : Subtype (box .int) (box .any) := by
  apply transfer (by exact ⟨trivial, trivial⟩) (by exact ⟨trivial, trivial⟩)
  intro c n q h
  cases n <;> cases q <;> simp_all [Probe.holdsAt, Probe.step, TyArgs.modes]
  all_goals
    rename_i i t
    cases i <;> cases t <;> simp_all
    rename_i test
    cases test <;> simp_all [Probe.step]

-- A sink that accepts anything can be used as a sink for integers.
example : Subtype (sink .any) (sink .int) := by
  apply transfer (by exact ⟨trivial, trivial⟩) (by exact ⟨trivial, trivial⟩)
  intro c n q h
  cases n <;> cases q <;> simp_all [Probe.holdsAt, Probe.step, TyArgs.modes]
  all_goals rename_i i t; cases i <;> cases t <;> simp_all
  rename_i depth _ _
  intro test ht
  cases depth <;> cases test <;> simp_all [Probe.holdsAt, Probe.step]

-- Reversing this comparison would allow a boolean to reach an integer sink.
example : ¬ Accepts CastTable.empty (sink .int) (.tycon 1 (.contra .any .nil)) := by
  intro h
  have bad := h.2.2 1 (.slot 1 0 (.input .bool)) ⟨rfl, by
    intro test ht
    cases test <;> simp_all [Probe.holdsAt, Probe.step]⟩
  exact (bad.2 .int (Or.inl rfl)).elim (by intro e; cases e) id

/-! ## Interval comparison

Both directions of the characterization quantify over arbitrary endpoints,
including nested applications. Validity accounts for the two internal checks.
-/

private theorem cell_transfer {a c : MonoTy} {b d : Demand}
    (ad : ∀ t, Guarantees t a d) (cb : ∀ t, Guarantees t c b)
    (s t : CastTable) : ∀ n q,
    Probe.holdsAt t n (cell (p := .demand) c d) q →
    Probe.holdsAt s n (cell (p := .producer) a b) q := by
  intro n q h
  -- Only the two tests at index zero inspect the slot.
  cases q <;> try (cases n <;> exact h)
  rename_i f i test
  cases i <;> cases test <;> try (cases n <;> exact h)
  · rename_i t q
    have back := cb t n q
    cases n <;> exact ⟨h.1, fun hb => h.2 (back hb)⟩
  · rename_i t q
    have forward := ad t n q
    cases n <;> exact ⟨h.1, forward h.2⟩

private theorem cell_overlap {a c : MonoTy} {b d : Demand} {table : CastTable} :
    Accepts table (cell a b) (cell c d) ↔
      (cell (p := .producer) a b).Valid ∧ (cell (p := .demand) c d).Valid ∧
      (∀ t, Guarantees t a d) ∧ (∀ t, Guarantees t c b) := by
  constructor
  · rintro ⟨hs, ht, h⟩
    refine ⟨hs, ht, ?_, ?_⟩
    -- The upper test transfers a positive observation directly.
    · intro t n q hq
      have get := h n (.slot 2 0 (.upper t q))
      cases n <;> exact (get ⟨rfl, hq⟩).2
    -- Failure at the demand's lower endpoint would force failure at b.
    · intro t n q hq
      apply Classical.byContradiction
      intro miss
      have get := h n (.slot 2 0 (.lower t q))
      cases n <;> exact (get ⟨rfl, miss⟩).2 hq
  · rintro ⟨hs, ht, ad, cb⟩
    exact ⟨hs, ht, cell_transfer ad cb table CastTable.empty⟩

private theorem int_refl : ∀ t, Guarantees t (Ty.int : MonoTy) (Ty.int : Demand) := by
  intro t n q h
  cases n <;> cases q <;> exact h

private theorem to_any (a : MonoTy) : ∀ t, Guarantees t a (Ty.any : Demand) := by
  intro t n q h
  cases n <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

-- A point and a wider interval overlap in either direction.
example : Accepts CastTable.empty (cell .int .int) (cell .int .any) :=
  cell_overlap.mpr ⟨⟨trivial, trivial, int_refl, trivial⟩,
    ⟨trivial, trivial, to_any _, trivial⟩, to_any _, int_refl⟩

example : Accepts CastTable.empty (cell .int .any) (cell .int .int) :=
  cell_overlap.mpr ⟨⟨trivial, trivial, to_any _, trivial⟩,
    ⟨trivial, trivial, int_refl, trivial⟩, int_refl, to_any _⟩

-- The lower constraint int ≤ bool fails, even with an ambient cast.
example (c : CastTable) : ¬ Accepts c (cell .bool .bool) (cell .int .any) := by
  intro h
  have low := h.2.2 0 (.slot 2 0 (.lower CastTable.empty .bool))
    ⟨rfl, fun h => h.elim (by intro e; cases e) id⟩
  exact low.2 (Or.inl rfl)

-- The upper constraint bool ≤ int fails independently of the lower constraint.
example : ¬ Accepts CastTable.empty (cell .bool .bool) (cell .never .int) := by
  intro h
  have high := h.2.2 0 (.slot 2 0 (.upper CastTable.empty .int)) ⟨rfl, Or.inl rfl⟩
  exact high.2.elim (by intro e; cases e) id

-- Invalid demands fail even against bottom.
example : ¬ Accepts CastTable.empty .never (cell .int .bool) := by
  intro h
  have bad := h.2.1.2.2.1 CastTable.empty 0 .bool (Or.inl rfl)
  exact bad.elim (by intro e; cases e) id

-- Merging two different points for one shared slot fails even against top.
example : ¬ Accepts CastTable.empty
    (.tycon 2 (.mergeInv .int .bool .int .bool .nil)) .any := by
  intro h
  have bad := h.1.2.2.1 CastTable.empty 0 .bool (Or.inr (Or.inl rfl))
  exact bad.1.elim (by intro e; cases e) id

-- Even a table distinguishing the two lower endpoints cannot add a
-- lower-to-lower comparison. Both upper endpoints are top.
example (table : CastTable) :
    Accepts table (cell (.union .int .bool) .any) (cell .any .any) :=
  cell_overlap.mpr ⟨⟨⟨trivial, trivial⟩, trivial, to_any _, trivial⟩,
    ⟨trivial, trivial, to_any _, trivial⟩, to_any _, to_any _⟩

-- A nested mismatch cannot be repaired by casting the contents of a box.
example (c : CastTable) : ¬ Accepts c
    (cell (box .int) (box .int)) (cell (box .bool) (box .bool)) := by
  intro h
  have bad := h.2.2 0 (.slot 2 0 (.upper CastTable.empty (.slot 0 0 (.output .bool))))
    ⟨rfl, rfl, Or.inl rfl⟩
  exact bad.2.2.elim (by intro e; cases e) id

-- Matching variance and payload do not identify different declarations.
example : ¬ Accepts CastTable.empty (box .int) (.tycon 3 (.cov .int .nil)) := by
  intro h
  have wrong := h.2.2 0 (.applied 3 [.covariant]) ⟨rfl, rfl⟩
  cases wrong.1

-- Two separately consistent intervals cannot choose different witnesses for name 0.
private abbrev conflict : Scheme :=
  ⟨1, [.within 0 .int .any, .within 0 .never .bool], .unit⟩

private theorem shared_conflict (t : MonoTy) : ¬ conflict.Instance t := by
  rintro ⟨_, assign, coherent, bounds, _⟩
  have first : assign.Within (0 : Fin 1) .int .any :=
    bounds (.within (0 : Fin 1) .int .any) (List.Mem.head _)
  have second : assign.Within (0 : Fin 1) .never .bool :=
    bounds (.within (0 : Fin 1) .never .bool) (List.Mem.tail _ (List.Mem.head _))
  -- The second bound requires bool. Coherence passes it to the first lower bound.
  have pos := (second.2.2 CastTable.empty).2.2 0 .bool (Or.inl rfl)
  have neg := (coherent (0 : Fin 1)).2.2 CastTable.empty 0 .bool pos
  have bad := (first.2.2 CastTable.empty).1 0 .bool neg
  exact bad.elim (by intro e; cases e) id

-- With separate names the very same bounds have a joint solution.
private abbrev separate : Scheme :=
  ⟨2, [.within 0 .int .any, .within 1 .never .bool], .unit⟩

private def twoCenters : Assignment 2 := fun _ i => if i = 0 then .int else .bool

private theorem separate_ok : separate.Instance .unit := by
  refine ⟨trivial, twoCenters, ?_, ?_, rfl⟩
  · -- Each center has matching polar views.
    intro i
    by_cases eq : i = 0 <;> simp only [twoCenters, eq, ↓reduceIte] <;>
      refine ⟨trivial, trivial, ?_⟩ <;> intro t n q h <;>
      cases n <;> cases q <;> exact h
  · -- No constraint transfers a bool observation to the int center.
    intro bound mem
    rcases List.mem_cons.mp mem with rfl | mem
    · exact ⟨trivial, trivial, fun t => ⟨int_refl t, int_refl t, to_any _ t⟩⟩
    · obtain rfl := List.mem_singleton.mp mem
      change twoCenters.Within 1 .never .bool
      refine ⟨trivial, trivial, ?_⟩
      intro t
      refine ⟨?_, ?_, ?_⟩
      · intro n q _
        cases n <;> cases q <;> trivial
      all_goals intro n q h; cases n <;> cases q <;> exact h

-- The same cross comparison recurs at the inner invariant slot.
example : Accepts CastTable.empty
    (cell (cell .int .any) (cell .int .int))
    (cell (cell .int .int) (cell .int .int)) := by
  have broad : (cell (p := .producer) .int .any).Valid :=
    ⟨trivial, trivial, to_any _, trivial⟩
  have pos : (cell (p := .producer) .int .int).Valid :=
    ⟨trivial, trivial, int_refl, trivial⟩
  have neg : (cell (p := .demand) .int .int).Valid :=
    ⟨trivial, trivial, int_refl, trivial⟩
  have same := fun t => cell_transfer int_refl int_refl t t
  have cross := fun t => cell_transfer int_refl (to_any .int) t t
  exact cell_overlap.mpr ⟨⟨broad, neg, cross, trivial⟩,
    ⟨pos, neg, same, trivial⟩, cross, same⟩

private abbrev wrap : EnumDecl := ⟨[.covariant], [[.param (0 : Fin 1)]]⟩
private def ints : Assignment wrap.modes.length := fun _ _ => .int

private theorem ints_ok : Coherent ints := by
  intro i
  refine ⟨trivial, trivial, ?_⟩
  intro c n q h
  cases n <;> cases q <;> exact h

-- Construct wrap 7, then bind its only payload in an exhaustive case.
example : Typing ⟨[], [wrap]⟩
    (.caseE (.app (.ctor 0 0) (.lit (.int 7))) [(.ctor 0 0 1, .var 0)]) .int := by
  apply LocalTyping.caseE (input := box .int)
  · apply LocalTyping.app (input := .int)
    · apply LocalTyping.ctor (decl := wrap) (args := [.param (0 : Fin 1)]) rfl rfl
      refine ⟨⟨trivial, trivial, trivial⟩, ints, ints_ok, ?_, rfl⟩
      intro _ mem
      cases mem
    · apply LocalTyping.check (.lit (value := .int 7))
      refine ⟨trivial, trivial, ?_⟩
      intro n q h
      cases n <;> cases q <;> exact h
  · simp
  · refine Or.inr ⟨0, wrap, .cov .int .nil, rfl, rfl, rfl, ?_⟩
    intro tag lt
    have eq : tag = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst tag
    exact ⟨_, List.Mem.head _, rfl⟩
  · apply ArmsTyping.cons (locals := [.int])
    · refine ⟨wrap, rfl, [.param (0 : Fin 1)], rfl, rfl, ints, ints_ok,
        ⟨⟨trivial, trivial⟩, rfl, ?_⟩, rfl, ?_⟩
      · change TyArgs.Exposes (.cov .int .nil) (.cov .int .nil)
        simp [TyArgs.Exposes]
      intro t mem
      obtain rfl := List.mem_singleton.mp mem
      trivial
    · exact LocalTyping.var rfl .mono
    · exact .nil

/-! ## Opening a widened invariant argument

The two fields of `mk x f` refer to the same name, positively and negatively.
The proof works for every coherent solution of the bounds. -/

private abbrev payload : List (AnnotationTy (Fin 1)) :=
  [.param 0, .arrow (.param 0) .unit]

private abbrev holder : EnumDecl := ⟨[.invariant], [payload]⟩

private abbrev point (x : Assignment 1) : MonoTy :=
  .tycon 0 (.inv (x .producer 0) (x .demand 0) .nil)

private abbrev widened (x : Assignment 1) (lo : MonoTy) (hi : Demand) : MonoTy :=
  .tycon 0 (.mergeInv lo (x .producer 0) hi (x .demand 0) .nil)

-- Substituting the shared name keeps the two views used in the case proof.
example (x : Assignment 1) :
    (Ty.tycon (p := .producer) 0 (.centered 0 .never .any .nil)).subst x =
      widened x .never .any := rfl

private theorem union_test {a b : MonoTy} {t : CastTable} {n : Nat} {q : Probe} :
    Probe.holdsAt t n (.union a b) q ↔
      Probe.holdsAt t n a q ∧ Probe.holdsAt t n b q := by
  cases n <;> cases q <;> first | rfl | simp [Probe.holdsAt, Probe.step]

private theorem inter_test {a b : Demand} {t : CastTable} {n : Nat} {q : Probe} :
    Probe.holdsAt t n (.inter a b) q ↔
      Probe.holdsAt t n a q ∨ Probe.holdsAt t n b q := by
  cases n <;> cases q <;> first | rfl | simp [Probe.holdsAt, Probe.step]

-- The joined lower bound and the met upper bound generate exactly the
-- original two comparisons and the two cross comparisons, even when nested.
private theorem merge_checks {a c : MonoTy} {b d : Demand} {t : CastTable} :
    Guarantees t (.union a c) (.inter b d) ↔
      Guarantees t a b ∧ Guarantees t a d ∧ Guarantees t c b ∧ Guarantees t c d := by
  constructor
  · intro h
    -- Either demand can supply a test. Both producers must pass it.
    exact ⟨fun n q eq => (union_test.mp (h n q (inter_test.mpr (.inl eq)))).1,
      fun n q eq => (union_test.mp (h n q (inter_test.mpr (.inr eq)))).1,
      fun n q eq => (union_test.mp (h n q (inter_test.mpr (.inl eq)))).2,
      fun n q eq => (union_test.mp (h n q (inter_test.mpr (.inr eq)))).2⟩
  · rintro ⟨ab, ad, cb, cd⟩ n q h
    apply union_test.mpr
    rcases inter_test.mp h with hb | hd
    · exact ⟨ab n q hb, cb n q hb⟩
    · exact ⟨ad n q hd, cd n q hd⟩

-- Storing the center inside the interval enforces the same constraint as
-- a separate Bound.within on that name.
private theorem centered_valid {x : Assignment 1} {lo : MonoTy} {hi : Demand}
    (hx : Coherent x) : (widened x lo hi).Valid ↔ x.Within 0 lo hi := by
  obtain ⟨hn, hp, back⟩ := hx 0
  constructor
  · rintro ⟨⟨hl, _⟩, ⟨hu, _⟩, checks, _⟩
    refine ⟨hl, hu, fun t => ?_⟩
    obtain ⟨_, lower, upper, agree⟩ := merge_checks.mp (checks t)
    exact ⟨lower, agree, upper⟩
  · rintro ⟨hl, hu, bounds⟩
    refine ⟨⟨hl, hp⟩, ⟨hu, hn⟩, fun t => merge_checks.mpr ?_, trivial⟩
    -- Coherence supplies the path from the lower bound through both views.
    obtain ⟨lower, agree, upper⟩ := bounds t
    exact ⟨fun n q h => lower n q (back t n q (upper n q h)), lower, upper, agree⟩

private theorem widen_center {x : Assignment 1} {lo : MonoTy} {hi : Demand}
    (hx : Coherent x) (inside : x.Within 0 lo hi) :
    Subtype (point x) (widened x lo hi) := by
  refine transfer ?_ ((centered_valid hx).mpr inside) ?_
  · exact ⟨(hx 0).2.1, (hx 0).1, fun t => (inside.2.2 t).2.1, trivial⟩
  · -- Both observations of the widened slot still mention the same name.
    intro c n q h
    cases q <;> try (cases n <;> exact h)
    rename_i f i test
    cases i <;> cases test <;> try (cases n <;> exact h)
    · rename_i t q
      have add : Probe.holdsAt t n (x .demand 0) q →
          Probe.holdsAt t n (.inter hi (x .demand 0)) q := fun hq => inter_test.mpr (.inr hq)
      cases n <;> exact ⟨h.1, fun hq => h.2 (add hq)⟩
    · rename_i t q
      have get : Probe.holdsAt t n (.union lo (x .producer 0)) q →
          Probe.holdsAt t n (x .producer 0) q := fun hq => (union_test.mp hq).2
      cases n <;> exact ⟨h.1, get h.2⟩

private theorem open_center (x : Assignment 1) (lo : MonoTy) (hi : Demand)
    (hx : Coherent x) (inside : x.Within 0 lo hi) :
    LocalTyping [holder] [.mono (point x)]
      (.caseE (.var 0) [(.ctor 0 0 2, .app (.var 1) (.var 0))]) (.unit : MonoTy) := by
  -- Widen before destructuring.
  have sub := widen_center hx inside
  apply LocalTyping.caseE (input := widened x lo hi)
  · exact .subsume (.var rfl .mono) sub
  · simp
  · refine Or.inr ⟨0, holder, _, rfl, rfl, rfl, ?_⟩
    intro tag lt
    have eq : tag = 0 := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ lt)
    subst tag
    exact ⟨_, List.Mem.head _, rfl⟩
  -- The same assignment types the value and the function's domain.
  apply ArmsTyping.cons (locals := [x .producer 0, .arrow (x .demand 0) .unit])
  · refine ⟨holder, rfl, payload, rfl, rfl, x, hx, ⟨sub.2.1, rfl, ?_⟩, rfl, ?_⟩
    · change TyArgs.Exposes (.mergeInv lo (x .producer 0) hi (x .demand 0) .nil)
        (.inv (x .producer 0) (x .demand 0) .nil)
      simp [TyArgs.mergeInv, TyArgs.Exposes]
    · intro t mem
      rcases List.mem_cons.mp mem with rfl | mem
      · exact (hx 0).2.1
      · obtain rfl := List.mem_singleton.mp mem
        exact ⟨(hx 0).1, trivial⟩
  · apply LocalTyping.app (input := x .demand 0)
    · exact .var rfl .mono
    · exact .check (.var rfl .mono)
        ⟨(hx 0).2.1, (hx 0).1, (inside.2.2 CastTable.empty).2.1⟩
  · exact .nil

/-! ## Deferred case constraints

Each arm may widen to top independently. A consumer asking for one invariant
argument must be able to use the same assignment for both lower bounds. -/

private theorem forget {t : MonoTy} (valid : t.Valid) : Subtype t .any := by
  apply transfer (t := .any) valid trivial
  intro c n q h
  cases n <;> cases q <;> simp_all [Probe.holdsAt, Probe.step]

private abbrev choice : EnumDecl := ⟨[], [[], []]⟩

private theorem arms_any : ArmsTyping [choice] [.mono (cell .int .int), .mono (cell .bool .bool)] (.nominal 0)
    [(.ctor 0 0 0, .var 0), (.ctor 0 1 0, .var 1)] .any := by
  have empty : Coherent (n := 0) (fun _ i => Fin.elim0 i) := fun i => Fin.elim0 i
  apply ArmsTyping.cons (locals := [])
  · refine ⟨choice, rfl, [], rfl, rfl, _, empty, ⟨trivial, rfl, ?_⟩, rfl, by simp⟩
    change TyArgs.Exposes .nil .nil
    simp [TyArgs.Exposes]
  · apply LocalTyping.subsume (type := cell .int .int) (.var rfl .mono)
    refine forget ⟨trivial, trivial, ?_, trivial⟩
    intro c n q h
    cases n <;> cases q <;> exact h
  apply ArmsTyping.cons (locals := [])
  · refine ⟨choice, rfl, [], rfl, rfl, _, empty, ⟨trivial, rfl, ?_⟩, rfl, by simp⟩
    change TyArgs.Exposes .nil .nil
    simp [TyArgs.Exposes]
  · apply LocalTyping.subsume (type := cell .bool .bool) (.var rfl .mono)
    refine forget ⟨trivial, trivial, ?_, trivial⟩
    intro c n q h
    cases n <;> cases q <;> exact h
  · exact .nil

private def passes (source : MonoTy) (d : Demand) : {p : Polarity} → Ty Empty p → Prop
  | .producer, t => Accepts CastTable.empty t d → Accepts CastTable.empty source d
  | .demand, _ => True

-- Every later demand on a monomorphic variable reaches its original type,
-- even through an arbitrary number of producer weakenings.
private theorem mono_accepts {enums : List EnumDecl} {ctx : List Binding}
    {i : Nat} {source output : MonoTy} {d : Demand}
    (lookup : ctx[i]? = some (.mono source))
    (typed : LocalTyping enums ctx (.var i) output)
    (use : Accepts CastTable.empty output d) : Accepts CastTable.empty source d := by
  -- Generalize the indices for induction over the mutual typing judgment.
  suffices ∀ {Γ e p} {t : Ty Empty p}, LocalTyping enums Γ e t →
      e = .var i → Γ[i]? = some (.mono source) → passes source d t by
    exact this typed rfl lookup use
  intro Γ e p t deriv
  induction deriv using LocalTyping.rec
      (motive_2 := fun _ _ _ _ => True)
      (motive_3 := fun _ _ _ _ => True)
      (motive_4 := fun _ _ _ _ _ => True)
      with
  | var found binding =>
    intro eq atIndex
    cases eq
    rw [atIndex] at found
    cases found
    cases binding
    exact fun h => h
  | subsume _ sub ih =>
    intro eq atIndex
    exact fun h => ih eq atIndex (sub.2.2 _ _ h)
  | check => exact fun _ _ => trivial
  | _ => intros <;> first | exact True.intro | contradiction

-- No common output of these very arms can satisfy list 'x for any single
-- coherent assignment, even when the arms have already widened their results.
private theorem reject_shared (out : MonoTy) (x : Assignment 1) (hx : Coherent x)
    (arms : ArmsTyping [choice] [.mono (cell .int .int), .mono (cell .bool .bool)]
      (.nominal 0) [(.ctor 0 0 0, .var 0), (.ctor 0 1 0, .var 1)] out) :
    ¬ Accepts CastTable.empty out (cell (x .producer 0) (x .demand 0)) := by
  intro use
  -- Both tags have arity zero, so the two variables still name the two lists.
  cases arms with
  | cons p left rest =>
    cases rest with
    | cons q right _ =>
      obtain ⟨decl, h, args, tag, _, _, _, _, rfl, _⟩ := p
      cases h
      cases tag
      obtain ⟨decl, h, args, tag, _, _, _, _, rfl, _⟩ := q
      cases h
      cases tag
      -- Trace the bool observation through x⁺ and x⁻ to the int arm.
      have a := mono_accepts (source := cell .int .int) rfl left use
      have b := mono_accepts (source := cell .bool .bool) rfl right use
      have pos := (cell_overlap.mp b).2.2.2 CastTable.empty 0 .bool (Or.inl rfl)
      have neg := (hx 0).2.2 CastTable.empty 0 .bool pos
      have bad := (cell_overlap.mp a).2.2.1 CastTable.empty 0 .bool neg
      exact bad.elim (by intro e; cases e) id

end Yulang.Goal
