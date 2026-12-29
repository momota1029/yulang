import Yulang.RealmLocks

/-! §2.7. The syntax layer has already checked the host and path segments
before the first "::". A library name has at least one segment. Its last
segment is distinct from the band exposed to other realms. -/
namespace Yulang.RemoteRealms

structure Library where
  host : String
  parents : List String
  name : String
  deriving DecidableEq

structure Route where
  library : Library
  band : String
  deriving DecidableEq

def Route.path (r : Route) : List String :=
  r.library.parents ++ [r.library.name, r.band]

def parse (host : String) (path : List String) : Option Route :=
  match path.reverse with
  | band :: name :: revParents => some ⟨⟨host, revParents.reverse, name⟩, band⟩
  | _ => none

theorem roundTrip (r : Route) : parse r.library.host r.path = some r := by
  simp [parse, Route.path]

theorem parse_iff (host : String) (path : List String) (r : Route) :
    parse host path = some r ↔ host = r.library.host ∧ path = r.path := by
  constructor
  · unfold parse
    split
    · rename_i band name revParents eq
      intro h
      cases h
      change host = host ∧ path = revParents.reverse ++ [name, band]
      exact ⟨rfl, by simpa using congrArg List.reverse eq⟩
    · simp
  · rintro ⟨rfl, rfl⟩
    exact roundTrip r

theorem unique (a b : Route) (host : String) (path : List String)
    (ha : parse host path = some a) (hb : parse host path = some b) : a = b :=
  Option.some.inj (ha.symm.trans hb)

theorem distinctHosts (a b : Route) (h k : String) (p q : List String)
    (ha : parse h p = some a) (hb : parse k q = some b) (different : h ≠ k) :
    a.library ≠ b.library := by
  intro same
  apply different
  rw [((parse_iff ..).mp ha).1, ((parse_iff ..).mp hb).1, same]

/-- A usable local candidate already satisfies the request and the lock, if any.
    Refresh is for explicit fetch and lock --update. Checking and cache probes
    can only read the local store. -/
inductive Access where
  | offline | missing | refresh
  deriving DecidableEq

def contact : Access → Bool → Bool
  | .offline, _ => false
  | .missing, cached => !cached
  | .refresh, _ => true

theorem contact_iff (a : Access) (cached : Bool) :
    contact a cached = true ↔ a = .refresh ∨ (a = .missing ∧ cached = false) := by
  cases a <;> cases cached <;> simp [contact]

inductive Method where
  | site | git
  deriving DecidableEq

inductive IndexReply where
  | valid | notFound | failed
  deriving DecidableEq

/-- Select the transport only when making a request. A known method, or
    GitHub, bypasses discovery. Only a 404 opens the alternative. -/
def discover : Option Method → Bool → IndexReply → Option Method
  | some pinned, _, _ => some pinned
  | none, true, _ => some .git
  | none, false, .valid => some .site
  | none, false, .notFound => some .git
  | none, false, .failed => none

theorem pinnedMethod (m : Method) (github : Bool) (reply : IndexReply) :
    discover (some m) github reply = some m := rfl

theorem fallback_iff (reply : IndexReply) :
    discover none false reply = some .git ↔ reply = .notFound := by
  cases reply <;> simp [discover]

/-- A checked snapshot has a canonical source digest as well as the
    immutable identity of the archive or commit used to acquire it. -/
inductive Artifact where
  | site (fileDigest : String)
  | git (commit : String)
  deriving DecidableEq

structure Pin where
  library : Library
  version : String
  source : Artifact
  digest : String
  deriving DecidableEq

/-- Candidate selection and validation are distinct steps. A wrong local
    image is an error. It is never repaired by silently using another image. -/
def restore (a : Access) (pin : Pin) (cached downloaded : Option Pin) : Option Pin :=
  let source := if contact a cached.isSome then downloaded else cached
  source.bind fun found => if found = pin then some found else none

theorem restoreExact (a : Access) (pin p : Pin) (cached downloaded : Option Pin)
    (h : restore a pin cached downloaded = some p) : p = pin := by
  simp only [restore] at h
  cases c : (if contact a cached.isSome then downloaded else cached) with
  | none => rw [c] at h; contradiction
  | some x =>
    rw [c] at h
    change (if x = pin then some x else none) = some p at h
    split at h
    · rename_i equal
      exact (Option.some.inj h).symm.trans equal
    · contradiction

theorem rejectChangedCache (pin cached : Pin) (downloaded : Option Pin)
    (changed : cached ≠ pin) :
    restore .missing pin (some cached) downloaded = none := by
  simp [restore, contact, changed]

theorem offlineIndependent (pin : Pin) (cached x y : Option Pin) :
    restore .offline pin cached x = restore .offline pin cached y := by
  simp [restore, contact]

/-- With a cold store, use the recorded repository and object id directly.
    Tags are inputs to release selection, never to this lookup. A server
    that no longer offers the object returns none. -/
def restoreGit (pin : Pin) (byCommit : Library → String → Option Pin) : Option Pin :=
  match pin.source with
  | .git id => restore .missing pin none (byCommit pin.library id)
  | .site _ => none

theorem restoreGit_iff (pin actual : Pin) (id : String) (h : pin.source = .git id)
    (byCommit : Library → String → Option Pin) :
    restoreGit pin byCommit = some actual ↔
      byCommit pin.library id = some pin ∧ actual = pin := by
  unfold restoreGit
  rw [h]
  cases reply : byCommit pin.library id with
  | none => simp [restore, contact, reply]
  | some found =>
    by_cases ok : found = pin
    · subst found
      simp [restore, contact, reply, eq_comm]
    · simp [restore, contact, reply, ok]

/-- Acquiring candidates is separate from publishing a new lock. -/
inductive Operation where
  | fetch | run | lock
  deriving DecidableEq

def finish {α : Type} (op : Operation) (publish : Bool) (old proposed : α) : α :=
  if op = .fetch ∨ publish = false then old else proposed

theorem fetchPreserves {α : Type} (publish : Bool) (old proposed : α) :
    finish .fetch publish old proposed = old := by simp [finish]

end Yulang.RemoteRealms
