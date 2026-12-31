import Yulang.UpperExtension

/-!
# One value pass for an open cut and its continuation

An edge points from a demand to a supplier. Mark all suppliers of lower
observations (`read`) and, independently, all suppliers that can receive
an extra demand (`dirty`). Neither set needs to be minimal or acyclic.
The two sets may overlap. A lower observation cares about ordered lists,
an upper observation about a particular closed mask. The final acceptance
test ranges over *every* port, including ports in neither set.
-/
namespace Yulang.UnifiedInference.SccProjection.Upper.CutObservers

open Region (Lower)
open History (Normal)
open Delta (Growth)

structure Support (f g : Graph) (read : Nat → Prop) extends Growth f g where
  inputs : ∀ i, read i → next f i = next g i
  lower : ∀ i j, read i → j ∈ next f i → read j

structure Separation (f g : Graph) (read dirty : Nat → Prop) extends Support f g read where
  upper : ∀ i j, dirty i → j ∈ next f i → dirty j
  added : ∀ i j, j ∈ next g i → j ∉ next f i → dirty j

variable {f g : Graph} {read dirty : Nat → Prop} {i j : Nat}

theorem Support.cone (s : Support f g read) (start : read i)
    (p : Path g i j) : Path f i j ∧ read j ∧ next f j = next g j := by
  induction p with
  | start => exact ⟨.start, start, s.inputs i start⟩
  | step _ edge ih =>
    rw [← ih.2.2] at edge
    have kept := s.lower _ _ ih.2.1 edge
    exact ⟨.step ih.1 edge, kept, s.inputs _ kept⟩

theorem Separation.ancestors (s : Separation f g read dirty) (p : Path g i j)
    (clean : ¬dirty j) : Path f i j := by
  induction p with
  | start => exact .start
  | step _ edge ih =>
    have old := Classical.byContradiction fun no => clean (s.added _ _ edge no)
    exact .step (ih fun h => clean (s.upper _ _ h old)) old

/-- Both runs append the same ordered operator links. The ends may
include any number of old ports, including already connected ones. -/
theorem Support.append (s : Support f g read)
    {f' g' : Graph} (extra : Nat → List Nat)
    (sf : f'.size = f.size) (sg : g'.size = g.size)
    (left : ∀ i, next f' i = next f i ++ extra i)
    (right : ∀ i, next g' i = next g i ++ extra i)
    (inside : ∀ i j, j ∈ extra i → read j)
    : Support f' g' read := by
  refine ⟨⟨sf.trans (s.size.trans sg.symm), ?_⟩, ?_, ?_⟩
  · intro a b h
    rw [left, List.mem_append] at h
    rw [right, List.mem_append]
    exact h.imp_left (s.kept a b)
  · intro a h
    rw [left, right, s.inputs a h]
  · intro a b h edge
    rw [left, List.mem_append] at edge
    exact edge.elim (s.lower a b h) (inside a b)

theorem Separation.append (s : Separation f g read dirty)
    {f' g' : Graph} (extra : Nat → List Nat)
    (sf : f'.size = f.size) (sg : g'.size = g.size)
    (left : ∀ i, next f' i = next f i ++ extra i)
    (right : ∀ i, next g' i = next g i ++ extra i)
    (inside : ∀ i j, j ∈ extra i → read j)
    (outside : ∀ i j, j ∈ extra i → ¬dirty i) : Separation f' g' read dirty := by
  refine ⟨s.toSupport.append extra sf sg left right inside, ?_, ?_⟩
  · intro a b h edge
    rw [left, List.mem_append] at edge
    exact edge.elim (s.upper a b h) fun e => (outside a b e h).elim
  · intro a b edge no
    rw [left, List.mem_append] at no
    rw [right, List.mem_append] at edge
    exact s.added a b (edge.resolve_right fun e => no (.inr e)) fun e => no (.inl e)

/-- Sending an upper bound can only wake up an actual supplier. -/
private theorem scanned {u : Cap} {q : State} {row : List Nat}
    (live : ∀ k ∈ q.work, read k) (inside : ∀ k ∈ row, read k) :
    ∀ k ∈ (scan u q row).work, read k := by
  induction row generalizing q with
  | nil => exact live
  | cons i rest ih =>
    apply ih (q := send u q i) _ (fun k h => inside k (List.mem_cons_of_mem _ h))
    unfold send
    dsimp only
    split
    · exact live
    · intro k h
      rcases List.mem_cons.mp h with rfl|mem
      · exact inside _ List.mem_cons_self
      · exact live k mem

theorem Support.execute_eq (s : Support f g read) (n : Nat) (q : State)
    (live : ∀ k ∈ q.work, read k) : execute f n q = execute g n q := by
  induction n generalizing q with
  | zero => rfl
  | succ n ih =>
    rcases q with ⟨a, _ | ⟨k, xs⟩⟩
    · rfl
    have atHead := live k List.mem_cons_self
    rw [execute,execute,pop,pop,← s.inputs k atHead]
    apply ih
    apply scanned
    · exact fun j h => live j (List.mem_cons_of_mem k h)
    · exact fun j => s.lower k j atHead

def Supported (read : Nat → Prop) (seed : Nat → Cap) :=
  ∀ k, seed k ≠ none → read k

theorem Supported.require {u d : Nat → Cap}
    (a : Supported read u) (b : Supported read d) :
    Supported read fun i => meet (u i) (d i) := by
  intro k h
  by_cases old : u k = none
  · exact b k fun e => h (by dsimp only; rw [old,e]; rfl)
  · exact a k old

/-- Equality of the actual states even with raw masks. The support
is preserved for the next wave. -/
theorem Support.solve_eq (s : Support f g read) (ok : Bounded g)
    {u : Nat → Cap} (h : Supported read u) :
    solve f u = solve g u ∧ Supported read (solve g u).read := by
  constructor
  · have first : initial f u = initial g u := by
      exact congrArg (fun n => State.mk (Array.ofFn (n := n) fun i => u i)
        ((List.range n).filter fun i => (u i).isSome).reverse) s.size
    unfold solve
    rw [first, s.size]
    apply s.execute_eq
    intro k mem
    exact h k fun no => by simpa [no] using (queued.mp mem).2
  · intro k someCap
    apply Classical.byContradiction
    intro no
    have empty : Allows ((solve g u).read k) none := by
      apply (solve_iff ok u k none).mpr
      intro j _ p
      have eq : u j = none := Classical.byContradiction fun hu => no (s.cone (h j hu) p).2.1
      rw [eq]
      trivial
    cases eq : (solve g u).read k with
    | none => exact someCap eq
    | some _ => rw [eq] at empty; exact empty

/-- The last link of any path from a dirty vertex stays dirty.
This lets us compare a later wave even when earlier waves already
installed different closed tables. -/
theorem Separation.spread (s : Separation f g read dirty) (p : Path g i j)
    (h : dirty i) : dirty j := by
  induction p with
  | start => exact h
  | @step a b _ edge ih =>
    by_cases old : b ∈ next f a
    · exact s.upper _ _ ih old
    · exact s.added _ _ edge old

/-- `u` and `v` are the current cap tables on the smaller and larger
graph. Dirty locations may already differ. -/
structure Related (dirty : Nat → Prop) (u v : Nat → Cap) : Prop where
  relax : ∀ i t, Allows (v i) t → Allows (u i) t
  mask : ∀ i, ¬dirty i → u i = v i

variable {u v : Nat → Cap}

theorem initial (dirty : Nat → Prop) (seed : Nat → Cap) : Related dirty seed seed :=
  ⟨fun _ _ => id, fun _ _ => rfl⟩

theorem Related.require (rel : Related dirty u v) (d : Nat → Cap) :
    Related dirty (fun k => meet (u k) (d k)) (fun k => meet (v k) (d k)) := by
  constructor
  · intro k t
    rw [allows_meet, allows_meet]
    exact And.imp_left (rel.relax k t)
  · intro k clean
    rw [rel.mask k clean]

theorem relax (ok : Bounded g) (h : Growth f g) (rel : Related dirty u v)
    (i : Nat) (t : Option Lower.Tag) :
    Allows ((solve g v).read i) t → Allows ((solve f u).read i) t := by
  rw [solve_iff ok, solve_iff (h.bounded ok)]
  exact fun yes k hk p => rel.relax k t (yes k (h.size ▸ hk) (h.path p))

theorem Separation.wave (s : Separation f g read dirty) (ok : Bounded g)
    (rel : Related dirty u v) (nu : ∀ k, k < f.size → Normal (u k))
    (nv : ∀ k, k < g.size → Normal (v k)) :
    Related dirty (solve f u).read (solve g v).read := by
  have small := Delta.solved (s.bounded ok) nu
  have big := Delta.solved ok nv
  refine ⟨relax ok s.toGrowth rel, ?_⟩
  intro k clean
  apply History.same_cap (small.normal k) (big.normal k)
  intro t
  refine ⟨?_, relax ok s.toGrowth rel k t⟩
  rw [solve_iff (s.bounded ok), solve_iff ok]
  intro yes a ha p
  rw [← rel.mask a fun h => clean (s.spread p h)]
  exact yes a (s.size.symm ▸ ha) (s.ancestors p clean)

/-- `Port::accepts_lower` uses representation equality. A successful
comparison with an explicit bound already implies normality of the
producer. A missing bound accepts even a noncanonical producer. -/
def Accepts (u : Cap) (x : Lower) := ∀ y, u = some y → meetLower x y = x

theorem accepts {u v : Cap} {x : Lower} (sub : ∀ t, Allows v t → Allows u t)
    (yes : Accepts v x) : Accepts u x := by
  intro y eq
  subst u
  cases v with
  | none => exact (sub none trivial).elim
  | some z =>
    have same := yes z rfl
    have norm : x.Normal := same ▸ normal_meet x z
    apply (fits norm y).mpr
    exact fun k hk => sub (some k) ((fits norm z).mp same k hk)

theorem all_ports (ok : Bounded g) (h : Growth f g) (rel : Related dirty u v)
    (lo : Nat → Lower)
    (yes : ∀ k, k < g.size → Accepts ((solve g v).read k) (lo k)) :
    ∀ k, k < f.size → Accepts ((solve f u).read k) (lo k) :=
  fun k hk => accepts (relax ok h rel k) (yes k (h.size ▸ hk))

end Yulang.UnifiedInference.SccProjection.Upper.CutObservers
