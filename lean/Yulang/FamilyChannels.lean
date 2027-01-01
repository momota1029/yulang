import Std

/-!
# Value channels of operation families

The operation key includes its parent. A request sends a payload to
an arm and gets a reply in the opposite direction. Callbacks can change
which pairs meet. They do not change the endpoints under consideration.
-/
namespace Yulang.UnifiedInference.FamilyChannels

variable {K V S R : Type} [DecidableEq K]

structure Site (K V : Type) where
  key : K
  payload : Option V
  reply : Option V

structure Request (K V : Type) where
  site : Site K V
  consumed : Bool

/-- The two bits in each entry describe payload and reply, respectively. -/
def Site.atBit (s : Site K V) (b : Bool) := if b then s.reply else s.payload

def index (arms : List (Site K V)) : K → Bool → Bool :=
  arms.foldr (fun a rest k b =>
    (decide (a.key = k) && (a.atBit b).isSome) || rest k b) (fun _ _ => false)

theorem index_iff (arms : List (Site K V)) (k : K) (b : Bool) :
    index arms k b = true ↔ ∃ a ∈ arms, a.key = k ∧ ∃ y, a.atBit b = some y := by
  induction arms with
  | nil => simp [index]
  | cons a arms ih =>
    rw [index, List.foldr_cons, ← index]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, Option.isSome_iff_exists,
      ih, List.mem_cons, or_and_right, exists_or, exists_eq_left]

variable (qs : List (Request K V)) (arms : List (Site K V))

def possible : Bool :=
  let table := index arms
  qs.any fun q => !q.consumed && [false, true].any fun b =>
    (q.site.atBit b).isSome && table q.site.key b

/-- The route predicate can vary at every iteration of callback closure. -/
def Link (route : Request K V → Site K V → Prop) (edge : V × V) : Prop :=
  ∃ q ∈ qs, ∃ a ∈ arms, q.consumed = false ∧ a.key = q.site.key ∧ route q a ∧
    ∃ b x y, q.site.atBit b = some x ∧ a.atBit b = some y ∧
      edge = if b then (y, x) else (x, y)

/-- Exact when row reachability is unconstrained. A positive answer need
not imply any link for the actual solved rows. -/
theorem possible_iff :
    possible qs arms = true ↔ ∃ e, Link qs arms (fun _ _ => True) e := by
  simp only [possible, List.any_eq_true, Bool.and_eq_true, Bool.not_eq_true',
    Option.isSome_iff_exists, index_iff]
  constructor
  · rintro ⟨q, hq, live, b, _, ⟨x, hx⟩, a, ha, key, y, hy⟩
    exact ⟨_, q, hq, a, ha, live, key, trivial, b, x, y, hx, hy, rfl⟩
  · rintro ⟨_, q, hq, a, ha, live, key, _, b, x, y, hx, hy, _⟩
    exact ⟨q, hq, live, b, by cases b <;> simp, ⟨x, hx⟩, a, ha, key, y, hy⟩

variable {qs arms} {route : Request K V → Site K V → Prop} {edges : List (V × V)}

theorem no_links (miss : possible qs arms = false)
    (sound : ∀ e ∈ edges, Link qs arms route e) : edges = [] := by
  cases edges with
  | nil => rfl
  | cons e es =>
    obtain ⟨q, hq, a, ha, live, key, _, proof⟩ := sound e (by simp)
    have hit := (possible_iff qs arms).mpr ⟨e, q, hq, a, ha, live, key, trivial, proof⟩
    simp [miss] at hit

/-- A saved state is consulted only if some link needs structural replay.
The result on the ordinary path includes all row and callback updates. -/
theorem snapshot_exact (sound : ∀ e ∈ edges, Link qs arms route e)
    (snapshot : Option S) (needs : V × V → Bool) (ordinary : R) (restore : Option S → R) :
    (if edges.any needs then restore (if possible qs arms then snapshot else none) else ordinary) =
      (if edges.any needs then restore snapshot else ordinary) := by
  cases test : possible qs arms with
  | true => rfl
  | false => simp [no_links test sound]

end Yulang.UnifiedInference.FamilyChannels
