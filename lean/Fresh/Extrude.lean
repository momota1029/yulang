import Fresh.Components
import Fresh.Inference

/-!
One let boundary after structural decomposition. A local edge i → j means i ≤ j.
A positive port requires local ≤ outer, a negative port requires outer ≤ local.
The reference semantics checks ports at the definition and again at each use.
The two experimental plans share proxies across this entire batch.
-/
namespace Fresh.Extrude
open Components Horn

structure Key where
  slot : Nat
  pos : Bool
  deriving DecidableEq, Repr

structure Port where
  key : Key
  outer : Nat
  deriving DecidableEq, Repr

structure Problem where
  bounds : Graph
  ports : List Port

/-- For i ≤ j, follow j's lower bounds in positive position and i's
    upper bounds in negative position. Both copies still point from i to j. -/
structure Copy where
  pos : Bool
  edge : Nat × Nat
  deriving DecidableEq, Repr

def Copy.start (c : Copy) : Key := ⟨if c.pos then c.edge.2 else c.edge.1, c.pos⟩
def Copy.next (c : Copy) : Key := ⟨if c.pos then c.edge.1 else c.edge.2, c.pos⟩

structure Plan where
  keys : List Key
  copies : List Copy

def Problem.roots (b : Problem) := b.ports.map Port.key

private def choices (b : Problem) : List Copy :=
  b.bounds.flatMap fun e => [⟨true, e⟩, ⟨false, e⟩]

private def rule (c : Copy) : Clause Key := ⟨c.next, [c.start]⟩

/-- One cache per boundary, including when the bounds are cyclic. -/
def extrude (b : Problem) : Plan :=
  let cs := choices b
  let ks := (close (cs.map rule) b.roots).eraseDups
  ⟨ks, cs.filter fun c => decide (c.start ∈ ks)⟩

/-- Keep all original local inequalities. Only bridge the slots at the ports. -/
def boundaryOnly (b : Problem) : Plan := ⟨b.roots.eraseDups, []⟩

inductive Needed (b : Problem) : Key → Prop where
  | port (p) : p ∈ b.ports → Needed b p.key
  | step (c : Copy) : c.edge ∈ b.bounds → Needed b c.start → Needed b c.next

private theorem choice_iff (b : Problem) (c : Copy) :
    c ∈ choices b ↔ c.edge ∈ b.bounds := by
  rcases c with ⟨_ | _, e⟩ <;> simp [choices]

theorem keys_exact (b k) : k ∈ (extrude b).keys ↔ Needed b k := by
  simp only [extrude, List.mem_eraseDups]
  constructor
  · apply least (P := Needed b) _ _ k
    · intro r hr pre
      obtain ⟨c, hc, rfl⟩ := List.mem_map.mp hr
      exact .step c ((choice_iff b c).mp hc) (pre c.start (by simp [rule]))
    · intro x hx
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
      exact .port p hp
  · intro h
    induction h with
    | port p hp => exact keep _ _ (List.mem_map.mpr ⟨p, hp, rfl⟩)
    | step c hc _ ih =>
      apply closed _ _ (rule c) (List.mem_map.mpr ⟨c, (choice_iff b c).mpr hc, rfl⟩)
      simpa [rule] using ih

theorem copies_exact (b c) :
    c ∈ (extrude b).copies ↔ c.edge ∈ b.bounds ∧ Needed b c.start := by
  change c ∈ (choices b).filter (fun t => decide (t.start ∈ (extrude b).keys)) ↔ _
  simp only [List.mem_filter, decide_eq_true_eq, choice_iff, keys_exact]

theorem copies_scoped (b c) (h : c ∈ (extrude b).copies) :
    c.start ∈ (extrude b).keys ∧ c.next ∈ (extrude b).keys := by
  obtain ⟨e, pre⟩ := (copies_exact b c).mp h
  exact ⟨(keys_exact _ _).mpr pre, (keys_exact _ _).mpr (.step c e pre)⟩

abbrev Assignment := Nat → Ty
abbrev Proxies := Key → Ty

def Signed (pos : Bool) (a b : Ty) := if pos then Below a b else Below b a

def LocalBounds (b : Problem) (s : Assignment) :=
  ∀ e ∈ b.bounds, Below (s e.1) (s e.2)

def Direct (b : Problem) (env : Assignment) (ss : List Assignment) :=
  ∀ s ∈ ss, LocalBounds b s ∧
    ∀ p ∈ b.ports, Signed p.key.pos (s p.key.slot) (env p.outer)

def Shared (b : Problem) (plan : Plan) (env : Assignment) (ss : List Assignment) (q : Proxies) :=
  (∀ s ∈ ss, LocalBounds b s ∧
    ∀ k ∈ plan.keys, Signed k.pos (s k.slot) (q k)) ∧
  (∀ p ∈ b.ports, Signed p.key.pos (q p.key) (env p.outer)) ∧
  (∀ c ∈ plan.copies, Below (q ⟨c.edge.1, c.pos⟩) (q ⟨c.edge.2, c.pos⟩))

private theorem trans {x y z} (h : Below x y) (g : Below y z) : Below x z :=
  fun d hd => h d (g d hd)

private theorem signed_trans {pol x y z} (h : Signed pol x y) (g : Signed pol y z) :
    Signed pol x z := by
  cases pol
  · exact trans g h
  · exact trans h g

private def sup (xs : List Ty) := xs.foldr Ty.join Ty.never

private theorem sup_le (xs : List Ty) (t) :
    Below (sup xs) t ↔ ∀ x ∈ xs, Below x t := by
  induction xs with
  | nil => simp [sup, Below, accepts]
  | cons a xs ih =>
    rw [List.forall_mem_cons, ← ih]
    change Below (.join a (sup xs)) t ↔ _
    simp only [Below, accepts, Bool.and_eq_true, forall_and]

private theorem le_sup {x xs} (h : x ∈ xs) : Below x (sup xs) :=
  (sup_le xs _).mp (.refl _) x h

/-- Negative proxies need a common lower bound. Joining the outer demands
    that reach i builds one in Ty without requiring intersection types. -/
private def lowers (b : Problem) (i : Nat) :=
  b.ports.filter fun p => !p.key.pos && decide (i ∈ reachable b.bounds p.key.slot)

private theorem lower_iff (b : Problem) (i p) :
    p ∈ lowers b i ↔ p ∈ b.ports ∧ p.key.pos = false ∧ Path b.bounds p.key.slot i := by
  simp [lowers, reach_exact]

def witness (b : Problem) (env : Assignment) (ss : List Assignment) : Proxies :=
  fun k => if k.pos then sup (ss.map fun s => s k.slot)
           else sup ((lowers b k.slot).map fun p => env p.outer)

private theorem along {b s i j} (h : LocalBounds b s) (path : Path b.bounds i j) :
    Below (s i) (s j) := by
  induction path with
  | refl => exact .refl _
  | next _ e ih => exact trans ih (h _ e)

private theorem bridge {b env ss} (ok : Direct b env ss) (s) (hs : s ∈ ss) (k) :
    Signed k.pos (s k.slot) (witness b env ss k) := by
  rcases k with ⟨i, _ | _⟩
  · apply (sup_le ((lowers b i).map fun p => env p.outer) _).mpr
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨mem, neg, path⟩ := (lower_iff _ _ _).mp hp
    have le := (ok s hs).2 p mem
    rw [neg] at le
    exact trans le (along (ok s hs).1 path)
  · exact le_sup (List.mem_map.mpr ⟨s, hs, rfl⟩)

private theorem outer {b env ss} (ok : Direct b env ss) (p) (hp : p ∈ b.ports) :
    Signed p.key.pos (witness b env ss p.key) (env p.outer) := by
  rcases p with ⟨⟨i, _ | _⟩, o⟩
  · exact le_sup (List.mem_map.mpr ⟨_, (lower_iff _ _ _).mpr ⟨hp, rfl, .refl⟩, rfl⟩)
  · apply (sup_le (ss.map fun s => s i) _).mpr
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (ok s hs).2 _ hp

private theorem copied {b env ss i j} (ok : Direct b env ss) (e : (i,j) ∈ b.bounds) (pol) :
    Below (witness b env ss ⟨i,pol⟩) (witness b env ss ⟨j,pol⟩) := by
  cases pol
  · apply (sup_le ((lowers b i).map fun p => env p.outer) _).mpr
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨mem, neg, path⟩ := (lower_iff _ _ _).mp hp
    exact le_sup (List.mem_map.mpr ⟨p, (lower_iff _ _ _).mpr ⟨mem, neg, .next path e⟩, rfl⟩)
  · apply (sup_le (ss.map fun s => s i) _).mpr
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact trans ((ok s hs).1 _ e) (bridge ok s hs ⟨j,true⟩)

private theorem extend {b : Problem} {plan : Plan} {env ss}
    (valid : ∀ c ∈ plan.copies, c.edge ∈ b.bounds) (h : Direct b env ss) :
    Shared b plan env ss (witness b env ss) :=
  ⟨fun s hs => ⟨(h s hs).1, fun k _ => bridge h s hs k⟩,
    outer h, fun c hc => copied h (valid c hc) c.pos⟩

/-- Fix the entire original assignment, including all instantiations. Only
    the auxiliary outer variables are existentially quantified. -/
private theorem project {b : Problem} {plan : Plan}
    (cover : ∀ p ∈ b.ports, p.key ∈ plan.keys)
    (valid : ∀ c ∈ plan.copies, c.edge ∈ b.bounds) (env ss) :
    Direct b env ss ↔ ∃ q, Shared b plan env ss q := by
  constructor
  · exact fun h => ⟨witness b env ss, extend valid h⟩
  · rintro ⟨q, localOk, ports, _⟩ s hs
    exact ⟨(localOk s hs).1, fun p hp =>
      signed_trans ((localOk s hs).2 p.key (cover p hp)) (ports p hp)⟩

theorem extrude_exact (b env ss) :
    Direct b env ss ↔ ∃ q, Shared b (extrude b) env ss q :=
  project (fun p hp => (keys_exact _ _).mpr (.port p hp))
    (fun _ hc => ((copies_exact _ _).mp hc).1) env ss

theorem boundary_exact (b env ss) :
    Direct b env ss ↔ ∃ q, Shared b (boundaryOnly b) env ss q :=
  project (fun p hp => List.mem_eraseDups.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩))
    (by simp [boundaryOnly]) env ss

private theorem lower_bound {b env ss q} (ok : Shared b (extrude b) env ss q)
    {p i} (mem : p ∈ b.ports) (neg : p.key.pos = false) (path : Path b.bounds p.key.slot i) :
    Needed b ⟨i,false⟩ ∧ Below (env p.outer) (q ⟨i,false⟩) := by
  induction path with
  | refl =>
    rcases p with ⟨⟨j, pol⟩, o⟩
    change pol = false at neg
    subst pol
    exact ⟨.port _ mem, ok.2.1 _ mem⟩
  | @next j k _ e ih =>
    let c : Copy := ⟨false,(j,k)⟩
    have m := (copies_exact b c).mpr ⟨e, ih.1⟩
    exact ⟨.step c e ih.1, trans ih.2 (ok.2.2 c m)⟩

/-- With all recursive copies present, the constructed proxies are least
    for the fixed original assignment. Only allocated keys are observable. -/
theorem witness_least {b env ss} (h : Direct b env ss) :
    Shared b (extrude b) env ss (witness b env ss) ∧
    ∀ q, Shared b (extrude b) env ss q →
      ∀ k ∈ (extrude b).keys, Below (witness b env ss k) (q k) := by
  constructor
  · exact extend (fun _ hc => ((copies_exact _ _).mp hc).1) h
  intro q ok k hk
  rcases k with ⟨i, _ | _⟩
  · apply (sup_le ((lowers b i).map fun p => env p.outer) _).mpr
    intro t ht
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp ht
    obtain ⟨mem, neg, path⟩ := (lower_iff _ _ _).mp hp
    exact (lower_bound ok mem neg path).2
  · apply (sup_le (ss.map fun s => s i) _).mpr
    intro t ht
    obtain ⟨s, hs, rfl⟩ := List.mem_map.mp ht
    exact (ok.1 s hs).2 _ hk

/-- A copied negative bound forces int ≤ q₁ even though the only outer
    demand on slot 1 is never. Projecting away q hides this difference. -/
theorem different_proxies :
    let b : Problem := ⟨[(0,1)], [⟨⟨0,false⟩,0⟩, ⟨⟨1,false⟩,1⟩]⟩
    let env : Assignment := fun i => if i = 0 then .atom .int else .never
    let ss : List Assignment := [fun _ => .atom .int]
    let q : Proxies := fun k => env k.slot
    Shared b (boundaryOnly b) env ss q ∧ ¬ Shared b (extrude b) env ss q := by
  intro b env ss q
  constructor
  · have le : Below .never (.atom .int) := by simp [Below, accepts]
    simp [Shared, LocalBounds, boundaryOnly, Problem.roots, b, ss, q, env, Signed,
      Below.refl, le]
  · intro h
    have m : Copy.mk false (0,1) ∈ (extrude b).copies :=
      (copies_exact _ _).mpr ⟨by simp [b], .port ⟨⟨0,false⟩,0⟩ (by simp [b])⟩
    have bad : Below (.atom .int) .never := h.2.2 _ m
    have impossible := bad (.atom .str) (by simp [accepts])
    simp [accepts] at impossible

end Fresh.Extrude
