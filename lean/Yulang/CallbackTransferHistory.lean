import Yulang.CallbackMove
import Yulang.CallbackDenial

/-!
For a recursive Select, the checked routing table determines whether
the callback changes tags. A change allocates a new closure pointing at
the old value. Equal tags reuse the old allocation, even when the edge
denies a parent which had already been lost.

The initial permission test corresponds to the construction of
Send.installations. Allocation identities and optional tail stamps are
observations, independent of the tag used for dispatch.
-/
namespace Yulang.CallbackTransferHistory

open Fresh.Effect Fresh.Effect.ScriptRows.CallbackState.Routing
open Fresh.ScriptPermission Fresh.ScriptHandler
open CallbackDenial

def grant : Permission → Grant
  | .glob => none
  | .hidden => some []
  | .only keys => some keys

theorem grant_allows (p : Permission) (k : Key) :
    allows k.parent (grant p) = p.allows k := by
  cases p <;> simp [allows, grant, Permission.allows]

/-- A newly created link gives the previous allocation, grant and tail
stamp. On reuse the observation is none, regardless of older links. -/
abbrev Link := Nat × Grant × Option Nat

def checkLink (p : Permission) (fromTag toTag fromRc toRc : Nat)
    (tail : Option Nat) (link : Option Link) : Bool :=
  if fromTag == toTag then fromRc == toRc && link == none
  else fromRc != toRc && link == some (fromRc, grant p, tail)

/-- Check one selection using only its edge, source and destination
entries. The full table can be certified once for arbitrary paths. -/
def checkStep (table : Table) (edgeIdx fromTag toTag fromRc toRc : Nat)
    (tail : Option Nat) (link : Option Link) : Bool :=
  match table.edges[edgeIdx]? with
  | none => false
  | some e =>
    decide (fromTag ∈ table.tags e.src) && table.checkTag e fromTag &&
    e.choices.lookup fromTag == some toTag &&
    checkLink e.grant fromTag toTag fromRc toRc tail link

def Linked (e : Edge) (src dst old fresh : Nat)
    (tail : Option Nat) (link : Option Link) : Prop :=
  (src = dst ∧ old = fresh ∧ link = none) ∨
  (src ≠ dst ∧ old ≠ fresh ∧ link = some (old, grant e.grant, tail))

theorem link_iff (e : Edge) (src dst old fresh : Nat)
    (tail : Option Nat) (link : Option Link) :
    checkLink e.grant src dst old fresh tail link = true ↔
      Linked e src dst old fresh tail link := by
  by_cases eq : src = dst
  · rw [checkLink, ite_eq_left (beq_iff_eq.mpr eq), Bool.and_eq_true, beq_iff_eq, beq_iff_eq]
    simp [Linked, eq]
  · rw [checkLink, ite_eq_right (mt beq_iff_eq.mp eq), Bool.and_eq_true, bne_iff_ne, beq_iff_eq]
    simp [Linked, eq]

theorem checkStep_exact {table : Table} {idx src dst old fresh : Nat}
    {tail : Option Nat} {link : Option Link}
    (h : checkStep table idx src dst old fresh tail link = true) :
    ∃ e a b, table.edges[idx]? = some e ∧ src ∈ table.tags e.src ∧
      table.entry src = some a ∧ e.choices.lookup src = some dst ∧
      dst ∈ table.tags e.dst ∧ table.entry dst = some b ∧
      b.origin = a.origin ∧ b.mask = meet a.mask e.grant ∧
      Linked e src dst old fresh tail link := by
  cases edge : table.edges[idx]? with
  | none => simp [checkStep, edge] at h
  | some e =>
    simp only [checkStep, edge, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq, link_iff] at h
    obtain ⟨⟨⟨mem, ok⟩, pick⟩, moved⟩ := h
    cases before : table.entry src with
    | none => simp [Table.checkTag, before] at ok
    | some a =>
      cases after : table.entry dst with
      | none => simp [Table.checkTag, before, pick, after] at ok
      | some b =>
        simp [Table.checkTag, before, pick, after] at ok
        exact ⟨e, a, b, rfl, mem, rfl, pick, ok.1.1, rfl, ok.1.2.symm, same_eq ok.2, moved⟩

/-- A denial of a still available parent must change the tag. Lookup
in one table yields a single entry for each tag. -/
theorem loss_changes_tag {table : Table} {src dst : Nat} {a b : Entry}
    {p : Permission} {k : Key}
    (before : table.entry src = some a) (after : table.entry dst = some b)
    (mask : b.mask = meet a.mask p) (live : a.mask.allows k = true)
    (denied : p.allows k = false) : src ≠ dst := by
  intro eq
  rw [← eq, before] at after
  cases after
  have ok := live
  rw [mask, meet_allows] at ok
  exact Bool.false_ne_true (denied.symm.trans ok.2)

theorem checked_loss {table : Table} {idx src dst old fresh : Nat}
    {tail : Option Nat} {link : Option Link} {e : Edge} {a : Entry} {k : Key}
    (h : checkStep table idx src dst old fresh tail link = true)
    (edge : table.edges[idx]? = some e) (before : table.entry src = some a)
    (live : a.mask.allows k = true) (denied : e.grant.allows k = false) :
    src ≠ dst ∧ old ≠ fresh ∧ link = some (old, grant e.grant, tail) := by
  obtain ⟨e', a', b, he, _, ha, _, _, hb, _, mask, moved⟩ := checkStep_exact h
  rw [before] at ha
  rw [edge] at he
  cases ha
  cases he
  exact moved.resolve_left (fun same => loss_changes_tag before hb mask live denied same.1)

/-- In chronological order, each edge carries the resulting closure
identity and optional tail stamp. The counter advances on every edge,
even when it creates no link. -/
abbrev Observations := Nat → Token

def record (e : Edge) (v : Token) : GrantStep := (v.1, grant e.grant, v.2)

def full (vs : Observations) : Nat → List Edge → List GrantStep
  | _, [] => []
  | n, e :: es => record e (vs n) :: full vs (n + 1) es

def compressed (vs : Observations) : Nat → Nat → List Edge → List GrantStep
  | _, _, [] => []
  | n, tag, e :: es =>
    let next := (e.choices.lookup tag).getD 0
    let rest := compressed vs (n + 1) next es
    if tag = next then rest else record e (vs n) :: rest

/-- The measured link contributes exactly the head retained by compressed,
using the new closure ID even though the link itself stores the old one. -/
theorem checked_record {table : Table} {idx src dst old fresh : Nat}
    {tail : Option Nat} {link : Option Link} {e : Edge}
    (h : checkStep table idx src dst old fresh tail link = true)
    (edge : table.edges[idx]? = some e) (vs : Observations) (n : Nat)
    (stamp : vs n = (fresh, tail)) (rest : List Edge) :
    compressed vs n src (e :: rest) =
      (link.toList.map fun x => (fresh, x.2)) ++ compressed vs (n + 1) dst rest := by
  obtain ⟨e', _, _, he, _, _, pick, _, _, _, _, moved⟩ := checkStep_exact h
  rw [edge] at he
  cases he
  rcases moved with ⟨rfl, _, rfl⟩ | ⟨ne, _, rfl⟩
  · simp [compressed, pick]
  · simp [compressed, pick, ne, record, stamp]

def rejects (k : Key) (s : GrantStep) : Bool := !allows k.parent s.2.1

theorem rejects_record (k : Key) (e : Edge) (v : Token) :
    rejects k (record e v) = !e.grant.allows k := by
  simp [rejects, record, grant_allows]

variable {t : Table} {i j : Nat} {path : List Edge} {rounds : List (List Edge)}

/-- Only the initially permitted case enters Send.installations.
No condition is required on grants after a denial. -/
theorem first_preserved (ok : t.check = true) (p : t.Path i path j)
    {tag : Nat} {a : Entry} (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) (n : Nat) :
    (compressed vs n tag path).find? (rejects k) = (full vs n path).find? (rejects k) := by
  induction p generalizing tag a n with
  | nil => rfl
  | @cons e es j used _ ih =>
    obtain ⟨u, b, pick, mem, new, _, mask⟩ := t.step ok e used tag a member old
    simp only [compressed, pick, Option.getD_some, full]
    cases h : e.grant.allows k with
    | false =>
      have ne := loss_changes_tag old new mask live h
      simp [ne, rejects_record, h]
    | true =>
      have live' : b.mask.allows k = true := by rw [mask, meet_allows]; exact ⟨live, h⟩
      have eq := ih mem new live' (n + 1)
      split <;> simp [rejects_record, h, eq]

theorem full_none (vs : Observations) (n : Nat) (es : List Edge) (k : Key) :
    (full vs n es).find? (rejects k) = none ↔ ∀ e ∈ es, e.grant.allows k = true := by
  induction es generalizing n with
  | nil => simp [full]
  | cons e es ih =>
    cases h : e.grant.allows k <;> simp [full, rejects_record, h, ih]

def history (vs : Observations) (tag : Nat) (es : List Edge) :=
  (compressed vs 0 tag es).reverse

theorem denial_exact (ok : t.check = true) (p : t.Path i path j)
    {tag : Nat} {a : Entry} (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) :
    firstGrantDenial k.parent (history vs tag path) =
      (full vs 0 path).find? (rejects k) := by
  rw [history, firstGrantDenial, List.reverse_reverse]
  exact first_preserved ok p member old k live vs 0

/-- Through arbitrary rounds of simultaneous copies, the stored history
has a denial precisely for parents removed from the initial permission.
The denial includes the same allocation and tail stamp as in the full
uncompressed chronological sequence. -/
theorem tracked (ok : t.check = true) (r : Cells Nat)
    (track : t.Track i rounds path j) {a : Entry}
    (member : r i ∈ t.tags i) (old : t.entry (r i) = some a) :
    ∃ b, Table.execute r rounds j ∈ t.tags j ∧
      t.entry (Table.execute r rounds j) = some b ∧ b.origin = a.origin ∧
      ∀ (k : Key), a.mask.allows k = true → ∀ vs,
        firstGrantDenial k.parent (history vs (r i) path) =
          (full vs 0 path).find? (rejects k) ∧
        (firstGrantDenial k.parent (history vs (r i) path) = none ↔
          b.mask.allows k = true) := by
  obtain ⟨p, _⟩ := track.replay ok r a member old
  obtain ⟨b, mem, new, origin, grants⟩ := track.dispatch ok r a member old
  refine ⟨b, mem, new, origin, fun k live vs => ?_⟩
  rw [denial_exact ok p member old k live vs, full_none, grants, live]
  simp

/-- Existence of the source and path for every output. The initial
permission is recoverable from the table at that source slot. -/
theorem all_slots (ok : t.check = true) (r : Cells Nat)
    (initial : ∀ s ∈ t.ports.map Prod.fst, r s ∈ t.tags s ∧ ∃ a, t.entry (r s) = some a)
    (valid : t.ValidRounds rounds) (output : j ∈ t.ports.map Prod.fst) :
    ∃ i path a b, t.Track i rounds path j ∧ t.entry (r i) = some a ∧
      Table.execute r rounds j ∈ t.tags j ∧
      t.entry (Table.execute r rounds j) = some b ∧ b.origin = a.origin ∧
      ∀ (k : Key), a.mask.allows k = true → ∀ vs,
        firstGrantDenial k.parent (history vs (r i) path) =
          (full vs 0 path).find? (rejects k) ∧
        (firstGrantDenial k.parent (history vs (r i) path) = none ↔
          b.mask.allows k = true) := by
  obtain ⟨i, path, src, track⟩ := Table.history valid output
  obtain ⟨member, a, old⟩ := initial i src
  obtain ⟨b, mem, new, origin, exact⟩ := tracked ok r track member old
  exact ⟨i, path, a, b, track, old, mem, new, origin, exact⟩

/-- The selection fallback is the actual current closure. Without a
denial, a same-tag edge does not install a new tail stamp. -/
def expected (vs : Observations) (root tag : Nat) (es : List Edge) (k : Key) : Token :=
  (((full vs 0 es).find? (rejects k)).map grantToken).getD
    (((history vs tag es).head?.map grantToken).getD (root, none))

theorem selection_exact (ok : t.check = true) (p : t.Path i path j)
    {tag : Nat} {a : Entry} (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) (root : Nat) :
    grantSelection k.parent root (history vs tag path) = expected vs root tag path k := by
  rw [grantSelection, denial_exact ok p member old k live vs, expected]

theorem checked_selection (ok : t.check = true) (p : t.Path i path j)
    {tag : Nat} {a : Entry} (member : tag ∈ t.tags i) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) (vs : Observations) {root chosen : Nat}
    (checked : checkGrant root (history vs tag path) k.parent chosen = true) :
    chosen = (expected vs root tag path k).1 := by
  rw [checkGrant_exact checked, selection_exact ok p member old k live]

/-! A path of observations can also be checked without certifying any
unvisited part of the routing table. Each observation reads the preceding
result. Walks are chronological, while the VM stores links newest first. -/

structure Hop where
  edgeIdx : Nat
  toTag : Nat
  toRc : Nat
  tail : Option Nat
  link : Option Link

def walk (t : Table) : Nat → Nat → Nat → List Hop → Bool
  | _, _, _, [] => true
  | i, tag, rc, h :: hs =>
    match t.edges[h.edgeIdx]? with
    | none => false
    | some e =>
      i == e.src && checkStep t h.edgeIdx tag h.toTag rc h.toRc h.tail h.link &&
      walk t e.dst h.toTag h.toRc hs

def observed (hs : List Hop) : List GrantStep :=
  hs.filterMap fun h => h.link.map fun l => (h.toRc, l.2)

def expanded (t : Table) (hs : List Hop) : List GrantStep :=
  hs.filterMap fun h => t.edges[h.edgeIdx]?.map fun e => record e (h.toRc, h.tail)

def checkPath (t : Table) (i tag root parent : Nat) (hs : List Hop)
    (reported : List GrantStep) : Bool :=
  decide (tag ∈ t.tags i) &&
  (t.entry tag).any (fun a => a.mask.allows ⟨parent, 0⟩) &&
  walk t i tag root hs && (observed hs).reverse == reported

theorem walk_exact {tag root : Nat} {hs : List Hop} {a : Entry}
    (ok : walk t i tag root hs = true) (old : t.entry tag = some a)
    (k : Key) (live : a.mask.allows k = true) :
    (observed hs).find? (rejects k) = (expanded t hs).find? (rejects k) := by
  induction hs generalizing i tag root a with
  | nil => rfl
  | cons h hs ih =>
    cases edge : t.edges[h.edgeIdx]? with
    | none => simp [walk, edge] at ok
    | some e =>
      simp only [walk, edge, Bool.and_eq_true] at ok
      obtain ⟨⟨_, checked⟩, rest⟩ := ok
      obtain ⟨e', a', b, he, _, ha, _, _, hb, _, mask, moved⟩ := checkStep_exact checked
      rw [edge] at he
      rw [old] at ha
      cases he
      cases ha
      have more : expanded t (h :: hs) = record e (h.toRc, h.tail) :: expanded t hs := by
        simp [expanded, edge]
      rw [more]
      rcases moved with ⟨same, _, reuse⟩ | ⟨_, _, change⟩
      · rw [← same, old] at hb
        cases hb
        have kept := live
        rw [mask, meet_allows] at kept
        have short : observed (h :: hs) = observed hs := by simp [observed, reuse]
        rw [short, ih rest (by rwa [← same]) live]
        simp [rejects_record, kept.2]
      · have long : observed (h :: hs) = record e (h.toRc, h.tail) :: observed hs := by
          simp [observed, change, record]
        rw [long]
        cases deny : e.grant.allows k with
        | false => simp [rejects_record, deny]
        | true =>
          have active : b.mask.allows k = true := by rw [mask, meet_allows]; exact ⟨live, deny⟩
          simp [rejects_record, deny, ih rest hb active]

theorem checkPath_exact {tag root parent : Nat} {hs : List Hop} {reported : List GrantStep}
    (ok : checkPath t i tag root parent hs reported = true) :
    firstGrantDenial parent reported = (expanded t hs).find? (rejects ⟨parent, 0⟩) := by
  cases old : t.entry tag with
  | none => simp [checkPath, old] at ok
  | some a =>
    simp only [checkPath, old, Option.any, Bool.and_eq_true, beq_iff_eq] at ok
    obtain ⟨⟨⟨_, live⟩, passed⟩, rfl⟩ := ok
    rw [firstGrantDenial, List.reverse_reverse]
    exact walk_exact passed old ⟨parent, 0⟩ live

def expectedAt (t : Table) (hs : List Hop) (parent root : Nat)
    (reported : List GrantStep) : Token :=
  (((expanded t hs).find? (rejects ⟨parent, 0⟩)).map grantToken).getD
    ((reported.head?.map grantToken).getD (root, none))

theorem measured {tag root parent : Nat} {hs : List Hop} {reported : List GrantStep}
    (ok : checkPath t i tag root parent hs reported = true) :
    grantSelection parent root reported = expectedAt t hs parent root reported := by
  rw [grantSelection, checkPath_exact ok, expectedAt]

theorem measured_selection {tag root parent chosen : Nat} {hs : List Hop}
    {reported : List GrantStep} (ok : checkPath t i tag root parent hs reported = true)
    (checked : checkGrant root reported parent chosen = true) :
    chosen = (expectedAt t hs parent root reported).1 := by
  rw [checkGrant_exact checked, measured ok]

structure Route where
  table : Table
  start : Nat
  tag : Nat
  hops : List Hop

/-- Distinct request entries can belong to distinct routing tables.
Each entry carries its own observations, even for duplicated owners.
As in grant_visible_iff, prior lists only the hidden Invoke crossings. -/
theorem measured_visibility {parent owner : Nat} {sources : List (GrantSource × Route)}
    {actual after : List Installation} {visible : Bool} {w : Window}
    (start : checkGrantRequest parent (sources.map Prod.fst) actual = true)
    (paths : ∀ s r, (s, r) ∈ sources →
      checkPath r.table r.start r.tag s.2.1 parent r.hops s.2.2 = true)
    (prior : List Crossing)
    (ok : checkCross (replay actual prior) owner (some w) visible after = true) :
    visible = true ↔
      ∃ root reported u r, ((owner, root, reported), r) ∈ sources ∧
        (owner, some u) ∈ (owner, some w) :: prior ∧
        Matches (expectedAt r.table r.hops parent root reported) u := by
  rw [grant_visible_iff start prior ok]
  constructor
  · rintro ⟨root, reported, u, mem, call, hit⟩
    obtain ⟨⟨s, r⟩, pair, eq⟩ := List.mem_map.mp mem
    change s = (owner, root, reported) at eq
    subst s
    exact ⟨root, reported, u, r, pair, call, by rwa [← measured (paths _ _ pair)]⟩
  · rintro ⟨root, reported, u, r, mem, call, hit⟩
    refine ⟨root, reported, u, List.mem_map.mpr ⟨_, mem, rfl⟩, call, ?_⟩
    rw [← measured (paths _ _ mem)] at hit
    exact hit

end Yulang.CallbackTransferHistory
