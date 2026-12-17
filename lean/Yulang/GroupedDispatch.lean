import Yulang.InstantiatedDispatch

/-!
# One scalar dictionary across all requests in a group (§6.3)

Each request has its own receiver expression and still evaluates its own
payload. The shared role imposes the union of their inputs. No single site
need already denote this union. Read the two *independent* bits at every
site: at least one guaranteed hit and no possible excess in the entire group.

The group is supplied by role sharing. These statements quantify over all
groups in the original graph, all substitutions, and all scalar bindings.
The mapping from syntax to those vertices and all argument conversions
remain separate implementation obligations.
-/
namespace Yulang.UnifiedInference.GroupedDispatch

open SccProjection (Bounded Path)
open SccProjection.Components (transpose)
open SccProjection.Broadcast (fromTranspose marks marked)
open AssociatedBounds DispatchRepresentation
open InstantiatedDispatch (Bindings Accepts bound bound_iff hit over Valid seeds seeds_eq
  prepare incoming)
open Fresh (Base)

variable {ι : Type} {q : Query ι} {xs : Bindings} {group : List Nat}

def Meaning (q : Query ι) (xs : Bindings) (group : List Nat)
    (ξ : ι → Base) (t : Tag) :=
  ∃ i ∈ group, Accepts q xs i ξ t

def FixedAt (q : Query ι) (xs : Bindings) (group : List Nat) (b : Base) :=
  ∀ ξ, Admissible q.cap ξ → ∀ t, Meaning q xs group ξ t ↔ (atom b).Has t

def Hit (q : Query ι) (xs : Bindings) (b : Base) (i : Nat) :=
  Reached (root q i) (minHit q.cap q.terms b) ∨ Reached (root q i) (hit xs b)

def Excluded (q : Query ι) (xs : Bindings) (b : Base) (i : Nat) :=
  Reached (root q i) (mayExceed q.cap q.terms b) ∨ Reached (root q i) (over xs b)

/-- A witness can come from either the definition or an actual. Every
other site must still be bounded by the same key. -/
theorem criterion (q : Query ι) (xs : Bindings) (group : List Nat) (b : Base) :
    FixedAt q xs group b ↔
    (∃ i ∈ group, Hit q xs b i) ∧ ¬ ∃ i ∈ group, Excluded q xs b i := by
  constructor
  · intro h
    obtain ⟨i, mem, p, path, contributes⟩ :=
      (h _ (floor_admissible _) (.scalar (bit b))).mpr
        ((atom_contains _ _).mpr (Base.refl b))
    constructor
    · refine ⟨i, mem, ?_⟩
      rcases contributes with e | e
      · exact .inl ⟨p, path, e⟩
      · exact .inr ⟨p, path, (bound_iff ..).mpr e⟩
    · rintro ⟨j, m, bad | ⟨k, step, bad⟩⟩
      · exact (upper_iff (root q j) b).mpr (fun ξ adm t ⟨k, step, e⟩ =>
          (h ξ adm t).mp ⟨j, m, k, step, .inl e⟩) bad
      · have no : over xs b k = false := fits.mpr fun t ht =>
          (h _ (cap_admissible _) t).mp ⟨j, m, k, step, .inr ((bound_iff ..).mp ht)⟩
        simp [no] at bad
  · rintro ⟨⟨i, mem, witness⟩, safe⟩ ξ adm t
    constructor
    · rintro ⟨j, m, p, path, e | e⟩
      · exact (upper_iff ..).mp (fun bad => safe ⟨j, m, .inl bad⟩) ξ adm t ⟨p, path, e⟩
      · have no : over xs b p = false :=
          Bool.eq_false_iff.mpr fun h => safe ⟨j, m, .inr ⟨p, path, h⟩⟩
        exact fits.mp no t ((bound_iff ..).mpr e)
    · intro ht
      refine ⟨i, mem, ?_⟩
      rcases witness with ⟨p, path, e⟩ | ⟨p, path, e⟩
      · have low : Denotes (root q i) (floor ∘ q.cap) t := ⟨p, path, covers_atom e t ht⟩
        obtain ⟨k, step, h⟩ := (extremes (q := root q i) adm t).1 low
        exact ⟨k, step, .inl h⟩
      · exact ⟨p, path, .inr ((bound_iff ..).mp (covers_atom e t ht))⟩

def test (s d : Marks) (group : List Nat) : Bool :=
  (group.any fun i => s.hit[i]?.getD false || d.hit[i]?.getD false) &&
  !(group.any fun i => s.excluded[i]?.getD false || d.excluded[i]?.getD false)

def Inside (q : Query ι) (group : List Nat) := ∀ i ∈ group, i < q.graph.size

theorem test_iff (ok : Bounded q.graph) (inside : Inside q group)
    (valid : Valid q.graph.size xs) (b : Base) :
    test (collect (transpose q.graph) q b)
      (incoming (transpose q.graph) (seeds (transpose q.graph).size xs) b) group ↔
      FixedAt q xs group b := by
  have size : (transpose q.graph).size = q.graph.size :=
    SccProjection.Components.size_scatter ..
  rw [size, seeds_eq valid, criterion]
  simp only [test, collect, incoming, Bool.and_eq_true, Bool.not_eq_true',
    ← Bool.not_eq_true, List.any_eq_true, Bool.or_eq_true]
  have bits (f : Nat → Bool) (i : Nat) (m : i ∈ group) := marked f ok (inside i m)
  unfold marks at bits
  refine and_congr ?_ (not_congr ?_)
  · exact exists_congr fun i => and_congr_right fun m => by
      simp only [bits _ i m]; rfl
  · exact exists_congr fun i => and_congr_right fun m => by
      simp only [bits _ i m]; rfl

def read (s d : Table) (group : List Nat) : Option Base :=
  if test s.float d.float group then some .float
  else if test s.rat d.rat group then some .rat
  else none

def specialize (q : Query ι) (xs : Bindings) : List Nat → Option Base :=
  read (prepare q).base (InstantiatedDispatch.apply (prepare q) xs)

theorem exact_key {ξ : ι → Base} {a b : Base}
    (ok : Admissible q.cap ξ) (h : FixedAt q xs group b)
    (useTy : ∀ t, Meaning q xs group ξ t ↔ (atom a).Has t) : a = b := by
  have eq := SccProjection.Region.Lower.equal (normal_atom a) (normal_atom b)
    fun t => (useTy t).symm.trans (h ξ ok t)
  cases a <;> cases b <;> first | rfl | contradiction

theorem read_iff (ok : Bounded q.graph) (inside : Inside q group)
    (valid : Valid q.graph.size xs) (b : Base) :
    specialize q xs group = some b ↔ Wider b ∧ FixedAt q xs group b := by
  simp only [specialize, read, prepare, InstantiatedDispatch.apply]
  have same {u v : Base} (x : FixedAt q xs group u) (y : FixedAt q xs group v) : u = v :=
    exact_key (cap_admissible _) y (x _ (cap_admissible _))
  by_cases f : FixedAt q xs group .float
  · simp only [(test_iff ok inside valid _).mpr f, ↓reduceIte]
    exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .float ∧ FixedAt q xs group .float
      from ⟨.inl rfl, f⟩), fun h => congrArg some (same f h.2)⟩
  · simp only [mt (test_iff ok inside valid _).mp f]
    by_cases r : FixedAt q xs group .rat
    · simp only [(test_iff ok inside valid _).mpr r, ↓reduceIte]
      exact ⟨fun eq => Option.some.inj eq ▸ (show Wider .rat ∧ FixedAt q xs group .rat
        from ⟨.inr rfl, r⟩), fun h => congrArg some (same r h.2)⟩
    · simp only [mt (test_iff ok inside valid _).mp r]
      refine iff_of_false (by simp) ?_
      rintro ⟨rfl | rfl, h⟩
      · exact f h
      · exact r h

/-- Every site selects the same dictionary, even if its own payload
comes from a strictly smaller numeric type than another receiver. -/
theorem faithful {ξ : ι → Base} {b result : Base} {α β γ} {i : Nat}
    (ok : Bounded q.graph) (inside : Inside q group) (valid : Valid q.graph.size xs)
    (found : specialize q xs group = some b) (legal : Admissible q.cap ξ)
    (ty : ∀ t, Meaning q xs group ξ t ↔ (atom result).Has t)
    (mem : i ∈ group) {x : Item α} (actual : Accepts q xs i ξ (.scalar (bit x.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) :
    Safe (attach b x) ∧
    use convert dispatch (attach b x) = dispatch result (convert result x) := by
  have key := ((read_iff ok inside valid b).mp found).2
  rw [exact_key legal key ty]
  exact ⟨(atom_contains _ _).mp ((key _ legal _).mp ⟨i, mem, actual⟩), rfl⟩

/-- Two scans per candidate (hit and exclusion), two candidate keys.
Short-circuiting can only reduce these source visits. No search of the
predecessor graph is repeated for an individual method occurrence. -/
def scans (groups : List (List Nat)) : Nat := (groups.map (fun g => 4 * g.length)).sum

theorem work (ok : Bounded q.graph) (xs : Bindings) (groups : List (List Nat)) :
    InstantiatedDispatch.visits q.graph xs .float +
    InstantiatedDispatch.visits q.graph xs .rat + scans groups ≤
      4 * (q.graph.size + SccProjection.Local.arcCount q.graph + 1 + groups.flatten.length) := by
  have sum : scans groups = 4 * groups.flatten.length := by
    induction groups with
    | nil => simp [scans]
    | cons g gs ih =>
      simp only [scans, List.map_cons, List.sum_cons, List.flatten_cons, List.length_append,
        Nat.mul_add] at ih ⊢
      rw [ih]
  rw [sum]
  have calls := InstantiatedDispatch.work ok xs
  omega


/-! An application transports a *dictionary slot*, independently of the
value argument. For example, the x in tag x = (x.f, x) need not be
converted to the representation selected for the use x.f. -/

abbrev Slots := Nat → Option Base
abbrev Routes := List (Nat × Nat)

private def put (keys table : Slots) (r : Nat × Nat) : Slots :=
  match keys r.2 with
  | some b => fun i => if i = r.1 then some b else table i
  | none => table

/-- Pairs are (callee slot, caller slot). Only a known widening travels. -/
def send (keys : Slots) (routes : Routes) : Slots :=
  routes.foldl (put keys) (fun _ => none)

def receive (sent defaults : Slots) : Slots := fun i => (sent i).or (defaults i)

private theorem untouched (keys : Slots) (routes : Routes) (acc : Slots) (i : Nat)
    (absent : i ∉ routes.map Prod.fst) :
    (routes.foldl (put keys) acc) i = acc i := by
  induction routes generalizing acc with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨dst, src⟩ := r
    simp only [List.map_cons, List.mem_cons, not_or] at absent
    rw [List.foldl_cons, ih _ absent.2]
    cases e : keys src <;> simp [put, e, absent.1]

theorem unrelated (keys defaults : Slots) (routes : Routes) (i : Nat)
    (absent : i ∉ routes.map Prod.fst) :
    receive (send keys routes) defaults i = defaults i := by
  rw [receive, send, untouched keys routes _ i absent]
  rfl

theorem delivered {keys : Slots} {routes : Routes} {src dst : Nat} {b : Base}
    (unique : (routes.map Prod.fst).Nodup) (route : (dst,src) ∈ routes)
    (selected : keys src = some b) (defaults : Slots) :
    receive (send keys routes) defaults dst = some b := by
  have step (acc : Slots) :
      (routes.foldl (put keys) acc) dst = some b := by
    induction routes generalizing acc with
    | nil => cases route
    | cons r rs ih =>
      obtain ⟨away, rest⟩ := List.nodup_cons.mp unique
      rcases List.mem_cons.mp route with eq | later
      · subst r
        rw [List.foldl_cons, untouched keys rs _ _ away]
        simp [put, selected]
      · rw [List.foldl_cons]
        exact ih rest later _
  rw [receive, send, step]
  rfl

inductive Route : Slots → Nat → Slots → Nat → Prop
  | localUse (keys i) : Route keys i keys i
  | call {start src keys i j} (path : Route start src keys i)
      (routes : Routes) (unique : (routes.map Prod.fst).Nodup) (edge : (j,i) ∈ routes)
      (defaults : Slots) : Route start src (receive (send keys routes) defaults) j

theorem Route.preserves {start keys : Slots} {src dst : Nat} {b : Base}
    (path : Route start src keys dst) (selected : start src = some b) :
    keys dst = some b := by
  induction path with
  | localUse => exact selected
  | call _ _ unique edge defaults ih => exact delivered unique edge ih defaults

/-! The application where a function eventually runs need not occur in
the scope which resolved its dictionary. Attach the sparse bundle to
the function value on lookup. Only an empty bundle permits a fallback at
the application. An alias must provide the same destination slot as the
original definition. Allocation and resolution of sites are external. -/
def capture (keys : Slots) (routes : Routes) : Option Slots :=
  if routes.any (fun edge => (keys edge.2).isSome)
    then some (send keys routes)
    else none

def invoke (saved : Option Slots) (fallback defaults : Slots) : Slots :=
  receive (saved.getD fallback) defaults

theorem empty_capture (keys : Slots) (routes : Routes)
    (absent : ∀ edge ∈ routes, keys edge.2 = none) (fallback defaults : Slots) :
    invoke (capture keys routes) fallback defaults = receive fallback defaults := by
  have h : routes.any (fun edge => (keys edge.2).isSome) ≠ true := by
    intro hit
    obtain ⟨e, mem, present⟩ := List.any_eq_true.mp hit
    simp [absent e mem] at present
  simp [invoke, capture, h]

theorem Route.capture_at {start keys : Slots} {src i dst : Nat} {b : Base}
    (path : Route start src keys i) (selected : start src = some b)
    {routes : Routes} (unique : (routes.map Prod.fst).Nodup) (edge : (dst,i) ∈ routes)
    (fallback defaults : Slots) :
    Route start src (invoke (capture keys routes) fallback defaults) dst := by
  have hit : routes.any (fun edge => (keys edge.2).isSome) = true := by
    exact List.any_eq_true.mpr ⟨_, edge, by simp [path.preserves selected]⟩
  simp only [invoke, capture, hit, ↓reduceIte, Option.getD_some]
  exact path.call routes unique edge defaults

/-- A forwarded key fixes the method but is never substituted for the
unrelated payload returned by the callee. The slot map must describe
the actual calls and the endpoint must be a member of the group. -/
theorem forwarded {keys start : Slots} {src dst i : Nat} {ξ : ι → Base}
    {b result : Base} {α β γ δ} (ok : Bounded q.graph) (inside : Inside q group)
    (valid : Valid q.graph.size xs)
    (selected : specialize q xs group = some b) (origin : start src = specialize q xs group)
    (route : Route start src keys dst) (legal : Admissible q.cap ξ)
    (ty : ∀ t, Meaning q xs group ξ t ↔ (atom result).Has t)
    (mem : i ∈ group) {x : Item α} (actual : Accepts q xs i ξ (.scalar (bit x.kind)))
    (convert : Base → Item α → β) (dispatch : Base → β → γ) (payload : δ) :
    keys dst = some b ∧ Safe (attach b x) ∧
    (use convert dispatch (attach b x), payload) =
      (dispatch result (convert result x), payload) := by
  have result := faithful ok inside valid selected legal ty mem actual convert dispatch
  exact ⟨route.preserves (origin.trans selected), result.1, congrArg (·, payload) result.2⟩

end Yulang.UnifiedInference.GroupedDispatch
